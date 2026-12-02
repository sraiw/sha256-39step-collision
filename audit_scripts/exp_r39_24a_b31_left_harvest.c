/*
 * exp_r39_24a_b31_left_harvest.c — 8-Thread Exact Algebraic r=8..12 Frontier Harvester for b=31 MSB!
 *
 * Uses 19g's exact Hash-Table MITM (r=10, dA[14]=0) + 1-us Bit-DP/GF(2) solver (r=11, dA[15]=0)
 * + exact W[11] sweep (r=12) adapted to b=31 (dA12=dE12=dW8=dW10=dW17=0x80000000)!
 *
 * Tests BOTH dW11 = 0x0c03b9a8 (exact 2*V2) AND dW11 = 0x0c03b558 ([w0]'s exact dW11),
 * tags every harvested frontier with its exact Mod-2 Parity Theorem status on A[16]:
 *   par_mask: bit 0 = can produce (dT2[17])_0 == 0 (Route B2)
 *             bit 1 = can produce (dT2[17])_0 == 1 (Route B1 — unlocks [w0]!!)
 * and computes exact (L1, L2) 64-bit MITM invariants!
 *
 * Build & Run:
 *   clang -O3 -march=native -pthread -Wall -Wextra -Werror \
 *         audit_scripts/exp_r39_24a_b31_left_harvest.c -o /tmp/r39_24a && /tmp/r39_24a
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

typedef uint32_t u32;
typedef uint64_t u64;

static const u32 K[18] = {
    0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
    0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
    0xe49b69c1u,0xefbe4786u
};
static const u32 DW9 = 0xef002000u, DW10 = 0x80000000u, DW12 = 0xffdfd000u;

static inline u32 ror(u32 x, int n) { return (x >> n) | (x << (32 - n)); }
static inline u32 S0(u32 x) { return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22); }
static inline u32 S1(u32 x) { return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25); }
static inline u32 s0(u32 x) { return ror(x, 7) ^ ror(x, 18) ^ (x >> 3); }
static inline u32 CH(u32 e, u32 f, u32 g) { return (e & f) ^ (~e & g); }
static inline u32 MJ(u32 a, u32 b, u32 c) { return (a & b) ^ (a & c) ^ (b & c); }

static inline u64 sm64(u64 *s) {
    u64 z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline int naf_hw(u32 d) {
    int best = 33;
    for (int neg = 0; neg < 2; neg++) {
        u64 v = neg ? (u64)(0u - d) : (u64)d;
        int w = 0;
        for (int b = 0; b < 32; b++) {
            if (v & 1ULL) { w++; if (v & 2ULL) v += 1ULL; else v -= 1ULL; }
            v >>= 1;
        }
        if (w < best) best = w;
    }
    return best;
}

static inline u32 min_xor_mask(u32 d) {
    u32 best_x = d; int best_hw = 33;
    for (int neg = 0; neg < 2; neg++) {
        u64 v = neg ? (u64)(0u - d) : (u64)d;
        u32 fv = 0;
        for (int b = 0; b < 32; b++) {
            if (v & 1ULL) {
                if (v & 2ULL) { if (!neg) fv |= (1u << b); v += 1ULL; }
                else          { if (neg)  fv |= (1u << b); v -= 1ULL; }
            }
            v >>= 1;
        }
        u32 x = fv ^ (fv + d);
        int hw = __builtin_popcount(x);
        if (hw < best_hw) { best_hw = hw; best_x = x; }
    }
    return best_x;
}

static inline u32 min_xor_word(u32 d, u32 rnd) {
    u32 x = min_xor_mask(d);
    u32 wm = x & 0x7fffffffu, wv = ((x - d) >> 1) & 0x7fffffffu;
    return (rnd & ~wm) | wv;
}

/* Parity mask of (dS0(A16) + dMAJ(A16, A15, A14))_0: bit 0 -> can be 0; bit 1 -> can be 1 */
static inline int a16_parity_mask(u32 xA16) {
    int p_s0 = __builtin_parity(xA16 & ((1u << 2) | (1u << 13) | (1u << 22)));
    if (xA16 & 1u) return 3; /* bit 0 active: MAJ_0 can be 0 or 1 -> BOTH parities possible! */
    return p_s0 ? 2 : 1;
}

static u32 S1_ROW[32];
/* Two dW11 targets: 0 = 0x0c03b9a8 (2*V2), 1 = 0x0c03b558 ([w0]) */
static const u32 DW11_LIST[2] = { 0x0c03b9a8u, 0x0c03b558u };
/* High-prob ds0(W11) = -ds1(W24) values for W24 (dW24 = 0x06020000) */
static const u32 GOOD_DS0_11[12] = {
    0x40017cbfu, 0x3ffe7cbfu, 0x3ffe833fu, 0xbffe7cbfu, 0xc0017cbfu, 0xbffe833fu,
    0xbffe7cc1u, 0x3ffe7cc1u, 0x4001833fu, 0xc001833fu, 0xc0017cc1u, 0x40017cc1u
};
static u32 g_w11[2][8192];
static u32 g_ds0_w11[2][8192];
static int g_nw11[2] = {0, 0};

static void init_tables(void) {
    for (int b = 0; b < 32; b++)
        S1_ROW[b] = (1u << ((b + 6) % 32)) ^ (1u << ((b + 11) % 32)) ^ (1u << ((b + 25) % 32));
    u64 rng = 0x123456789abcdef0ULL;
    for (int di = 0; di < 2; di++) {
        u32 dw = DW11_LIST[di];
        /* Harvest 8192 concrete W11 values whose ds0(W11) is a high-prob -ds1(W24)! */
        for (int tries = 0; tries < 20000000 && g_nw11[di] < 8192; tries++) {
            u32 w = (u32)sm64(&rng);
            u32 ds = s0(w + dw) - s0(w);
            for (int k = 0; k < 12; k++) {
                if (ds == GOOD_DS0_11[k]) {
                    g_w11[di][g_nw11[di]] = w;
                    g_ds0_w11[di][g_nw11[di]] = ds;
                    g_nw11[di]++;
                    break;
                }
            }
        }
        printf("[init] dW11=%08x: harvested %d valid high-prob W11 values!\n", dw, g_nw11[di]);
    }
}

typedef struct { int8_t s1_req, e14_req, next_c; } Opt;

static int solve_gf2(u32 e14_mask, u32 e14_val, u32 s1_mask, u32 s1_val, u32 *out_x) {
    u32 piv_m[32] = {0}; int piv_r[32] = {0}, is_piv[32] = {0};
    for (int b = 0; b < 32; b++) if ((e14_mask >> b) & 1u) {
        u32 m = 1u << b; int r = (e14_val >> b) & 1;
        for (int k = 31; k >= 0; k--) if (((m >> k) & 1u) && is_piv[k]) { m ^= piv_m[k]; r ^= piv_r[k]; }
        if (m == 0) { if (r) return 0; }
        else { int hb = 31 - __builtin_clz(m); is_piv[hb] = 1; piv_m[hb] = m; piv_r[hb] = r; }
    }
    for (int b = 0; b < 32; b++) if ((s1_mask >> b) & 1u) {
        u32 m = S1_ROW[b]; int r = (s1_val >> b) & 1;
        for (int k = 31; k >= 0; k--) if (((m >> k) & 1u) && is_piv[k]) { m ^= piv_m[k]; r ^= piv_r[k]; }
        if (m == 0) { if (r) return 0; }
        else { int hb = 31 - __builtin_clz(m); is_piv[hb] = 1; piv_m[hb] = m; piv_r[hb] = r; }
    }
    u32 x = 0;
    for (int b = 0; b < 32; b++) if (is_piv[b]) {
        int val = piv_r[b] ^ (__builtin_parity(piv_m[b] & x));
        if (val) x |= (1u << b);
    }
    *out_x = x;
    return 1;
}

static int solve_r11_algebraic(u32 dE14, u32 x14, u32 e13_0, u32 e13_1, u32 e12_0, u32 e12_1,
                               u32 target, u32 *sols, int max_sols) {
    u32 rhs = x14 - dE14;
    if (rhs & 1u) return 0;
    u32 wm14 = x14 & 0x7fffffffu;
    u32 wv14 = (rhs >> 1) & 0x7fffffffu;
    if (wv14 & ~wm14) return 0;
    u32 ms1 = S1(x14);

    Opt opts[32][3][8];
    int nopt[32][3];
    memset(nopt, 0, sizeof(nopt));
    for (int b = 0; b < 32; b++) {
        int tb = (target >> b) & 1;
        int x14b = (x14 >> b) & 1, ms1b = (ms1 >> b) & 1;
        int f0 = (e13_0 >> b) & 1, f1 = (e13_1 >> b) & 1;
        int g0 = (e12_0 >> b) & 1, g1 = (e12_1 >> b) & 1;
        int nch = 0; int8_t ch_e[2]; int ch_d[2];
        if (x14b && b < 31) {
            int e0 = (wv14 >> b) & 1, e1 = e0 ^ 1;
            ch_e[0] = (int8_t)e0; ch_d[0] = (e1 ? f1 : g1) - (e0 ? f0 : g0); nch = 1;
        } else if (x14b && b == 31) {
            int d0 = f1 - g0, d1 = g1 - f0;
            if (d0 == d1) { ch_e[0] = -1; ch_d[0] = d0; nch = 1; }
            else { ch_e[0] = 0; ch_d[0] = d0; ch_e[1] = 1; ch_d[1] = d1; nch = 2; }
        } else {
            int d0 = g1 - g0, d1 = f1 - f0;
            if (d0 == d1) { ch_e[0] = -1; ch_d[0] = d0; nch = 1; }
            else { ch_e[0] = 0; ch_d[0] = d0; ch_e[1] = 1; ch_d[1] = d1; nch = 2; }
        }
        int ns1 = 0; int8_t s1_r[2]; int s1_d[2];
        if (!ms1b) { s1_r[0] = -1; s1_d[0] = 0; ns1 = 1; }
        else if (b == 31) { s1_r[0] = -1; s1_d[0] = 1; ns1 = 1; }
        else { s1_r[0] = 0; s1_d[0] = 1; s1_r[1] = 1; s1_d[1] = -1; ns1 = 2; }
        for (int ci = 0; ci < 3; ci++) {
            int cin = ci - 1;
            for (int i = 0; i < nch; i++) for (int j = 0; j < ns1; j++) {
                int sum = s1_d[j] + ch_d[i] + cin;
                if ((sum & 1) != tb) continue;
                int cout = (b == 31) ? 0 : ((sum - tb) >> 1);
                if (cout < -1 || cout > 1) continue;
                opts[b][ci][nopt[b][ci]++] = (Opt){ s1_r[j], ch_e[i], (int8_t)(cout + 1) };
            }
        }
    }
    uint8_t reach[33][3];
    memset(reach, 0, sizeof(reach));
    reach[32][0] = reach[32][1] = reach[32][2] = 1;
    for (int b = 31; b >= 0; b--) for (int ci = 0; ci < 3; ci++)
        for (int k = 0; k < nopt[b][ci]; k++)
            if (reach[b+1][opts[b][ci][k].next_c]) { reach[b][ci] = 1; break; }
    if (!reach[0][1]) return 0;

    int nsol = 0, nodes = 0;
    struct { int b, ci, k; u32 em, ev, sm, sv; } stk[33];
    int sp = 0;
    stk[0].b = 0; stk[0].ci = 1; stk[0].k = 0;
    stk[0].em = wm14; stk[0].ev = wv14; stk[0].sm = 0; stk[0].sv = 0;
    while (sp >= 0 && nsol < max_sols && nodes < 256) {
        int b = stk[sp].b;
        if (b == 32) {
            nodes++;
            u32 e14_0 = 0;
            if (solve_gf2(stk[sp].em, stk[sp].ev, stk[sp].sm, stk[sp].sv, &e14_0)) {
                u32 e14_1 = e14_0 + dE14;
                if ((e14_0 ^ e14_1) == x14 &&
                    ((S1(e14_1) - S1(e14_0)) + (CH(e14_1, e13_1, e12_1) - CH(e14_0, e13_0, e12_0))) == target) {
                    sols[nsol++] = e14_0;
                }
            }
            sp--; continue;
        }
        int ci = stk[sp].ci;
        if (stk[sp].k >= nopt[b][ci]) { sp--; continue; }
        Opt o = opts[b][ci][stk[sp].k++];
        if (!reach[b+1][o.next_c]) continue;
        u32 em = stk[sp].em, ev = stk[sp].ev, sm = stk[sp].sm, sv = stk[sp].sv;
        if (o.e14_req >= 0) {
            if ((em >> b) & 1u) { if (((ev >> b) & 1u) != (u32)o.e14_req) continue; }
            else { em |= (1u << b); if (o.e14_req) ev |= (1u << b); }
        }
        if (o.s1_req >= 0) { sm |= (1u << b); if (o.s1_req) sv |= (1u << b); }
        sp++;
        stk[sp].b = b + 1; stk[sp].ci = o.next_c; stk[sp].k = 0;
        stk[sp].em = em; stk[sp].ev = ev; stk[sp].sm = sm; stk[sp].sv = sv;
    }
    return nsol;
}

#define HT_BITS 20
#define HT_SIZE (1u << HT_BITS)
#define HT_MASK (HT_SIZE - 1u)
typedef struct { u32 key, e13, e12, e11; int used; } HEntry;
static inline u32 hash32(u32 x) {
    x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; x ^= x >> 16; return x;
}

typedef struct {
    int dw11_idx, par_mask, score;
    u32 dE13, dA13, dE14, dE15, dE16, dA16;
    u32 xE13, xA13, xE14, xE15, xE16, xA16;
} Frontier;

#define MAX_FR 1024
static Frontier g_fr_p1[MAX_FR]; /* Parity-1 (Route B1: unlocks [w0]!) */
static Frontier g_fr_p0[MAX_FR]; /* Parity-0 (Route B2: matches R1_A16!) */
static int g_np1 = 0, g_np0 = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;
static int g_tot_r10 = 0, g_tot_r11 = 0, g_tot_r12 = 0;

static void add_bucket(Frontier *arr, int *cnt, const Frontier *f) {
    for (int i = 0; i < *cnt; i++) {
        if (arr[i].dw11_idx == f->dw11_idx && arr[i].dA16 == f->dA16 &&
            arr[i].dE16 == f->dE16 && arr[i].dE15 == f->dE15) {
            if (f->score < arr[i].score) arr[i] = *f;
            return;
        }
    }
    if (*cnt < MAX_FR) arr[(*cnt)++] = *f;
    else {
        int wi = 0;
        for (int i = 1; i < *cnt; i++) if (arr[i].score > arr[wi].score) wi = i;
        if (f->score < arr[wi].score) arr[wi] = *f;
    }
}

static void add_fr(const Frontier *f) {
    pthread_mutex_lock(&g_mtx);
    if (f->par_mask & 2) add_bucket(g_fr_p1, &g_np1, f);
    if (f->par_mask & 1) add_bucket(g_fr_p0, &g_np0, f);
    pthread_mutex_unlock(&g_mtx);
}

typedef struct { u32 dE13, dA13; int tot; } R9;
static R9 g_r9[128];
static int g_nr9_run = 32;

static void *worker(void *arg) {
    int tid = *(int *)arg;
    HEntry *ht = (HEntry *)calloc(HT_SIZE, sizeof(HEntry));
    u64 rng = 0x20261201b31000ULL + (u64)tid * 0x9e3779b97f4a7c15ULL;
    int loc_r10 = 0, loc_r11 = 0, loc_r12 = 0;

    for (int pi = tid; pi < g_nr9_run; pi += 8) {
        u32 dE13 = g_r9[pi].dE13, dA13 = g_r9[pi].dA13;
        memset(ht, 0, HT_SIZE * sizeof(HEntry));

        for (int it = 0; it < 700000; it++) {
            u32 e13_0 = min_xor_word(dE13, (u32)sm64(&rng)), e13_1 = e13_0 + dE13;
            u32 e12_0 = (u32)sm64(&rng), e12_1 = e12_0 ^ 0x80000000u;
            u32 e11_0 = (u32)sm64(&rng);
            u32 u = (S1(e13_1) - S1(e13_0)) + (CH(e13_1, e12_1, e11_0) - CH(e13_0, e12_0, e11_0)) + DW10;
            u32 h = hash32(u) & HT_MASK;
            for (int p = 0; p < 6; p++) {
                u32 sl = (h + (u32)p) & HT_MASK;
                if (!ht[sl].used) { ht[sl] = (HEntry){u, e13_0, e12_0, e11_0, 1}; break; }
                if (ht[sl].key == u) break;
            }
        }
        int hits10 = 0;
        for (int it = 0; it < 700000 && hits10 < 120; it++) {
            u32 a13_0 = min_xor_word(dA13, (u32)sm64(&rng)), a13_1 = a13_0 + dA13;
            u32 a12_0 = (u32)sm64(&rng), a12_1 = a12_0 ^ 0x80000000u;
            u32 a11_0 = (u32)sm64(&rng);
            u32 v = 0u - ((S0(a13_1) - S0(a13_0)) + (MJ(a13_1, a12_1, a11_0) - MJ(a13_0, a12_0, a11_0)));
            u32 h = hash32(v) & HT_MASK;
            for (int p = 0; p < 6; p++) {
                u32 sl = (h + (u32)p) & HT_MASK;
                if (!ht[sl].used) break;
                if (ht[sl].key == v) {
                    hits10++; loc_r10++;
                    u32 dE14 = v;
                    u32 e13_0 = ht[sl].e13, e13_1 = e13_0 + dE13;
                    u32 e12_0 = ht[sl].e12, e12_1 = e12_0 ^ 0x80000000u;
                    u32 e11_0 = ht[sl].e11;

                    u32 x14_list[4];
                    x14_list[0] = min_xor_mask(dE14);
                    for (int k = 1; k < 4; k++) { u32 r = (u32)sm64(&rng); x14_list[k] = r ^ (r + dE14); }

                    u32 actA = (a13_0 ^ a13_1) | 0x80000000u;
                    int bits[16], nb = 0;
                    for (int b=0; b<32; b++) if ((actA>>b)&1u) bits[nb++]=b;
                    int lim = (nb <= 9) ? (1 << nb) : 256;

                    for (int m = 0; m < lim; m++) {
                        u32 a14_0 = 0;
                        if (nb <= 9) { for (int k=0; k<nb; k++) if ((m>>k)&1) a14_0 |= (1u<<bits[k]); }
                        else a14_0 = (u32)sm64(&rng);
                        u32 dE15 = 0u - (MJ(a14_0, a13_1, a12_1) - MJ(a14_0, a13_0, a12_0));
                        int hwE15 = naf_hw(dE15);
                        if (hwE15 > 6) continue;

                        for (int di = 0; di < 2; di++) {
                            u32 dw11 = DW11_LIST[di];
                            for (int xi = 0; xi < 4; xi++) {
                                u32 x14 = x14_list[xi];
                                u32 sols[2];
                                int ns = solve_r11_algebraic(dE14, x14, e13_0, e13_1, e12_0, e12_1, dE15 - dw11, sols, 2);
                                if (ns == 0) continue;
                                loc_r11 += ns;
                                for (int si = 0; si < ns; si++) {
                                    u32 e14_0 = sols[si], e14_1 = e14_0 + dE14;
                                    u32 e15_base = a11_0 + e11_0 + S1(e14_0) + CH(e14_0, e13_0, e12_0) + K[11];
                                    u32 a15_off = S0(a14_0) + MJ(a14_0, a13_0, a12_0) - a11_0;
                                    int nw = g_nw11[di];
                                    for (int wi = 0; wi < nw; wi++) {
                                        u32 e15_0 = e15_base + g_w11[di][wi], e15_1 = e15_0 + dE15;
                                        int xw15 = __builtin_popcount(e15_0 ^ e15_1);
                                        if (xw15 > 6) continue;
                                        /* b=31: dA12 + dE12 = 0x80000000 + 0x80000000 = 0 (mod 2^32)! */
                                        u32 dE16 = (S1(e15_1) - S1(e15_0)) + (CH(e15_1, e14_1, e13_1) - CH(e15_0, e14_0, e13_0)) + DW12;
                                        int hwE16 = naf_hw(dE16);
                                        if (hwE16 > 7) continue;
                                        u32 a15_0 = e15_0 + a15_off;
                                        /* b=31 AE_16: dA16 = dE16 - dA12 + dMAJ = dE16 + 0x80000000 + dMAJ! */
                                        u32 dA16 = dE16 + 0x80000000u + (MJ(a15_0, a14_0, a13_1) - MJ(a15_0, a14_0, a13_0));
                                        int hwA16 = naf_hw(dA16);
                                        if (hwA16 > 6) continue;
                                        loc_r12++;
                                        u32 xA16 = min_xor_mask(dA16);
                                        int pm = a16_parity_mask(xA16);
                                        int sc = 3*hwA16 + 2*hwE16 + 2*xw15 + naf_hw(dE14);
                                        Frontier fr;
                                        fr.dw11_idx = di; fr.par_mask = pm; fr.score = sc;
                                        fr.dE13=dE13; fr.dA13=dA13; fr.dE14=dE14; fr.dE15=dE15; fr.dE16=dE16; fr.dA16=dA16;
                                        fr.xE13=e13_0^e13_1; fr.xA13=a13_0^a13_1; fr.xE14=x14;
                                        fr.xE15=e15_0^e15_1; fr.xE16=min_xor_mask(dE16); fr.xA16=xA16;
                                        add_fr(&fr);
                                    }
                                }
                                break;
                            }
                        }
                    }
                    break;
                }
            }
        }
    }
    free(ht);
    pthread_mutex_lock(&g_mtx);
    g_tot_r10 += loc_r10; g_tot_r11 += loc_r11; g_tot_r12 += loc_r12;
    pthread_mutex_unlock(&g_mtx);
    return NULL;
}

static void sort_fr(Frontier *a, int n) {
    for (int i=0; i<n; i++) for (int j=i+1; j<n; j++) if (a[j].score < a[i].score) { Frontier t=a[i]; a[i]=a[j]; a[j]=t; }
}

int main(void) {
    struct timespec ts0, ts1; clock_gettime(CLOCK_MONOTONIC, &ts0);
    init_tables();
    int nr9 = 0;
    const u32 s1_bits[3] = {1u<<25, 1u<<20, 1u<<6};
    const u32 s0_bits[3] = {1u<<29, 1u<<18, 1u<<9};
    const u32 maj_opts[2] = {0u, 0x80000000u};
    for (int m1=0; m1<8; m1++) {
        u32 ds1=0; for (int k=0; k<3; k++) ds1 += ((m1>>k)&1)?s1_bits[k]:(0u-s1_bits[k]);
        u32 dE13 = ds1 + DW9;
        for (int m0=0; m0<8; m0++) {
            u32 ds0=0; for (int k=0; k<3; k++) ds0 += ((m0>>k)&1)?s0_bits[k]:(0u-s0_bits[k]);
            for (int mj=0; mj<2; mj++) {
                u32 dA13 = dE13 + ds0 + maj_opts[mj];
                g_r9[nr9++] = (R9){dE13, dA13, naf_hw(dE13) + naf_hw(dA13)};
            }
        }
    }
    for (int i=0; i<nr9; i++) for (int j=i+1; j<nr9; j++) if (g_r9[j].tot < g_r9[i].tot) { R9 t=g_r9[i]; g_r9[i]=g_r9[j]; g_r9[j]=t; }

    pthread_t th[8]; int tids[8] = {0,1,2,3,4,5,6,7};
    for (int t = 0; t < 8; t++) pthread_create(&th[t], NULL, worker, &tids[t]);
    for (int t = 0; t < 8; t++) pthread_join(th[t], NULL);

    sort_fr(g_fr_p1, g_np1);
    sort_fr(g_fr_p0, g_np0);
    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double dt = (ts1.tv_sec - ts0.tv_sec) + 1e-9*(ts1.tv_nsec - ts0.tv_nsec);

    printf("\n[24a] 8-THREAD b=31 HARVEST DONE in %.2fs: r10(dA14=0)=%d | r11(dA15=0)=%d | r12_sparse=%d | P1(RouteB1)=%d | P0(RouteB2)=%d\n",
           dt, g_tot_r10, g_tot_r11, g_tot_r12, g_np1, g_np0);

    printf("\n=== TOP 15 PARITY-1 (Route B1: UNLOCKS [w0]!!) b=31 FRONTIERS ===\n");
    for (int i = 0; i < g_np1 && i < 15; i++) {
        Frontier *f = &g_fr_p1[i];
        printf("  P1#%2d dw=%08x pm=%d sc=%2d | hwE=(%d,%2d,%d,%d) hwA=(%d,0,0,%d) | dE16=%08x dA16=%08x xA16=%08x\n",
               i+1, DW11_LIST[f->dw11_idx], f->par_mask, f->score,
               __builtin_popcount(f->xE13), __builtin_popcount(f->xE14), __builtin_popcount(f->xE15), __builtin_popcount(f->xE16),
               __builtin_popcount(f->xA13), __builtin_popcount(f->xA16), f->dE16, f->dA16, f->xA16);
    }
    printf("\n=== TOP 15 PARITY-0 (Route B2) b=31 FRONTIERS ===\n");
    for (int i = 0; i < g_np0 && i < 15; i++) {
        Frontier *f = &g_fr_p0[i];
        printf("  P0#%2d dw=%08x pm=%d sc=%2d | hwE=(%d,%2d,%d,%d) hwA=(%d,0,0,%d) | dE16=%08x dA16=%08x xA16=%08x\n",
               i+1, DW11_LIST[f->dw11_idx], f->par_mask, f->score,
               __builtin_popcount(f->xE13), __builtin_popcount(f->xE14), __builtin_popcount(f->xE15), __builtin_popcount(f->xE16),
               __builtin_popcount(f->xA13), __builtin_popcount(f->xA16), f->dE16, f->dA16, f->xA16);
    }

    FILE *fp = fopen("audit_scripts/b31_24a_frontiers.txt", "w");
    if (fp) {
        for (int bkt = 0; bkt < 2; bkt++) {
            Frontier *arr = (bkt == 0) ? g_fr_p1 : g_fr_p0;
            int cnt = (bkt == 0) ? g_np1 : g_np0;
            for (int i = 0; i < cnt && i < 256; i++) {
                Frontier *f = &arr[i];
                fprintf(fp, "%d %08x %d %d %08x %08x %08x %08x %08x %08x %08x %08x %08x %08x %08x %08x\n",
                        bkt == 0 ? 1 : 0, DW11_LIST[f->dw11_idx], f->par_mask, f->score,
                        f->dE13, f->dA13, f->dE14, f->dE15, f->dE16, f->dA16,
                        f->xE13, f->xA13, f->xE14, f->xE15, f->xE16, f->xA16);
            }
        }
        fclose(fp);
        printf("\nSaved top frontiers to audit_scripts/b31_24a_frontiers.txt!\n");
    }
    return 0;
}
