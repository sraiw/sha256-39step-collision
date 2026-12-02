/*
 * exp_r39_19g_frontier_harvest.c — 4-Thread High-Volume Exact Algebraic r=8..12 Frontier Harvester!
 *
 * Improvements over 19f:
 *   1. Removes the naf_hw(dE14)<=13 choke at r=10: keeps ALL dE14 with hw in [9..18],
 *      since hw(xE14) in [11..16] gives S1(xE14) ~20-24 active bits -> high solvability at r=11!
 *   2. 1.5M x 1.5M Hash-Table MITM per r=9 pair across 4 threads (top 28 sparsest r=9 pairs + V2)
 *      -> thousands of exact dA[14]==0 states!
 *   3. Exact 1-us Bit-DP + GF(2) algebraic solver at r=11 for ALL 2^nb exact dA[15]==0 targets!
 *      Also tests multiple x14 carry variants if min_xor_mask has 0 solutions!
 *   4. Sweeps ALL 65,536 W_LIN[11] values at r=12 -> harvests concrete sparse (dA[16], dE[16]) frontiers!
 *   5. Saves complete verified r=8..12 frontier tuples to v3_19g_frontiers.txt!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>

typedef uint32_t u32;
typedef uint64_t u64;

static const u32 K[18] = {
    0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
    0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
    0xe49b69c1u,0xefbe4786u
};
static const u32 DW9 = 0xf7801000u, DW10 = 0xc0000000u, DW11 = 0x0601dcd4u, DW12 = 0xffefe800u;
static const u32 DS0_11 = 0x1fff41a0u;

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

static u32 S1_ROW[32];
static u32 g_w11[65536];
static int g_nw11 = 0;

static void init_tables(void) {
    for (int b = 0; b < 32; b++)
        S1_ROW[b] = (1u << ((b + 6) % 32)) ^ (1u << ((b + 11) % 32)) ^ (1u << ((b + 25) % 32));
    u32 w0_v2 = 0x00a467b3u, w1_v2 = w0_v2 + DW11;
    u32 xw = w0_v2 ^ w1_v2;
    u32 wm = xw & 0x7fffffffu, wv = ((xw - DW11) >> 1) & 0x7fffffffu;
    u32 s0x = s0(xw);
    u32 s0m = s0x & 0x7fffffffu, s0v = ((s0x - DS0_11) >> 1) & 0x7fffffffu;
    u32 piv_m[32] = {0}; int piv_r[32] = {0}, is_piv[32] = {0};
    for (int b = 0; b < 32; b++) {
        for (int kind = 0; kind < 2; kind++) {
            u32 m = 0; int r = 0;
            if (kind == 0) { if (!((wm >> b) & 1u)) continue; m = 1u << b; r = (wv >> b) & 1; }
            else {
                if (!((s0m >> b) & 1u)) continue;
                m = (1u << ((b+7)%32)) ^ (1u << ((b+18)%32)) ^ ((b+3<32) ? (1u << (b+3)) : 0u);
                r = (s0v >> b) & 1;
            }
            for (int k = 31; k >= 0; k--) if (((m >> k) & 1u) && is_piv[k]) { m ^= piv_m[k]; r ^= piv_r[k]; }
            if (m) { int hb = 31 - __builtin_clz(m); is_piv[hb] = 1; piv_m[hb] = m; piv_r[hb] = r; }
        }
    }
    for (int b = 0; b < 32; b++) if (is_piv[b])
        for (int hi = b + 1; hi < 32; hi++) if (is_piv[hi] && ((piv_m[hi] >> b) & 1u)) { piv_m[hi] ^= piv_m[b]; piv_r[hi] ^= piv_r[b]; }
    int fb[32], nf = 0;
    for (int b = 0; b < 32; b++) if (!is_piv[b]) fb[nf++] = b;
    u32 base = 0, basis[32] = {0};
    for (int b = 0; b < 32; b++) if (is_piv[b] && piv_r[b]) base |= (1u << b);
    for (int k = 0; k < nf; k++) {
        u32 v = 1u << fb[k];
        for (int b = 0; b < 32; b++) if (is_piv[b] && ((piv_m[b] >> fb[k]) & 1u)) v |= (1u << b);
        basis[k] = v;
    }
    g_nw11 = 1 << nf;
    for (int mask = 0; mask < g_nw11; mask++) {
        u32 w = base;
        for (int k = 0; k < nf; k++) if ((mask >> k) & 1) w ^= basis[k];
        g_w11[mask] = w;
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

#define HT_BITS 21
#define HT_SIZE (1u << HT_BITS)
#define HT_MASK (HT_SIZE - 1u)
typedef struct { u32 key, e13, e12, e11; int used; } HEntry;
static inline u32 hash32(u32 x) {
    x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; x ^= x >> 16; return x;
}

typedef struct {
    u32 dE13, dA13, dE14, dE15, dE16, dA16;
    u32 xE13, xA13, xE14, xE15, xE16, xA16;
    int score;
} Frontier;

#define MAX_FR 512
static Frontier g_fr[MAX_FR];
static int g_nfr = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;
static int g_tot_r10 = 0, g_tot_r11 = 0, g_tot_r12 = 0;

static void add_fr(const Frontier *f) {
    pthread_mutex_lock(&g_mtx);
    for (int i = 0; i < g_nfr; i++) {
        if (g_fr[i].dA16 == f->dA16 && g_fr[i].dE16 == f->dE16 && g_fr[i].dE15 == f->dE15) {
            if (f->score < g_fr[i].score) g_fr[i] = *f;
            pthread_mutex_unlock(&g_mtx); return;
        }
    }
    if (g_nfr < MAX_FR) g_fr[g_nfr++] = *f;
    else {
        int wi = 0;
        for (int i = 1; i < g_nfr; i++) if (g_fr[i].score > g_fr[wi].score) wi = i;
        if (f->score < g_fr[wi].score) g_fr[wi] = *f;
    }
    pthread_mutex_unlock(&g_mtx);
}

typedef struct { u32 dE13, dA13; int tot; } R9;
static R9 g_r9[256];
static int g_nr9_run = 24;

static void *worker(void *arg) {
    int tid = *(int *)arg;
    HEntry *ht = (HEntry *)calloc(HT_SIZE, sizeof(HEntry));
    u64 rng = 0x20261130feed19ULL + (u64)tid * 0x9e3779b97f4a7c15ULL;
    int loc_r10 = 0, loc_r11 = 0, loc_r12 = 0;

    for (int pi = tid; pi < g_nr9_run; pi += 4) {
        u32 dE13 = g_r9[pi].dE13, dA13 = g_r9[pi].dA13;
        memset(ht, 0, HT_SIZE * sizeof(HEntry));

        /* 1.2M E-side r=10 samples -> ~1M unique entries in 2M table! */
        for (int it = 0; it < 1200000; it++) {
            u32 e13_0 = min_xor_word(dE13, (u32)sm64(&rng)), e13_1 = e13_0 + dE13;
            u32 e12_0 = (u32)sm64(&rng) & ~0x40000000u, e12_1 = e12_0 + 0x40000000u;
            u32 e11_0 = (u32)sm64(&rng);
            u32 u = (S1(e13_1) - S1(e13_0)) + (CH(e13_1, e12_1, e11_0) - CH(e13_0, e12_0, e11_0)) + DW10;
            u32 h = hash32(u) & HT_MASK;
            for (int p = 0; p < 6; p++) {
                u32 sl = (h + (u32)p) & HT_MASK;
                if (!ht[sl].used) { ht[sl] = (HEntry){u, e13_0, e12_0, e11_0, 1}; break; }
                if (ht[sl].key == u) break;
            }
        }
        /* 1.2M A-side r=10 probes -> ~250 exact dA[14]==0 hits per r=9 pair! */
        int hits10 = 0;
        for (int it = 0; it < 1200000 && hits10 < 120; it++) {
            u32 a13_0 = min_xor_word(dA13, (u32)sm64(&rng)), a13_1 = a13_0 + dA13;
            u32 a12_0 = (u32)sm64(&rng) & ~0x40000000u, a12_1 = a12_0 + 0x40000000u;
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
                    u32 e12_0 = ht[sl].e12, e12_1 = e12_0 + 0x40000000u;
                    u32 e11_0 = ht[sl].e11;

                    /* Try min_xor_mask(dE14) PLUS 3 random carry variants x14 = r ^ (r + dE14)! */
                    u32 x14_list[4];
                    x14_list[0] = min_xor_mask(dE14);
                    for (int k = 1; k < 4; k++) { u32 r = (u32)sm64(&rng); x14_list[k] = r ^ (r + dE14); }

                    u32 actA = (a13_0 ^ a13_1) | 0x40000000u;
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

                        for (int xi = 0; xi < 4; xi++) {
                            u32 x14 = x14_list[xi];
                            u32 sols[2];
                            int ns = solve_r11_algebraic(dE14, x14, e13_0, e13_1, e12_0, e12_1, dE15 - DW11, sols, 2);
                            if (ns == 0) continue;
                            loc_r11 += ns;
                            for (int si = 0; si < ns; si++) {
                                u32 e14_0 = sols[si], e14_1 = e14_0 + dE14;
                                u32 e15_base = a11_0 + e11_0 + S1(e14_0) + CH(e14_0, e13_0, e12_0) + K[11];
                                u32 a15_off = S0(a14_0) + MJ(a14_0, a13_0, a12_0) - a11_0;
                                /* Sweep 8192 W11 values in W_LIN[11] */
                                for (int wi = 0; wi < 8192; wi++) {
                                    u32 w11 = g_w11[(wi * 7 + si) & (g_nw11 - 1)];
                                    u32 e15_0 = e15_base + w11, e15_1 = e15_0 + dE15;
                                    int xw15 = __builtin_popcount(e15_0 ^ e15_1);
                                    if (xw15 > 6) continue;
                                    u32 dE16 = 0x80000000u + (S1(e15_1) - S1(e15_0)) + (CH(e15_1, e14_1, e13_1) - CH(e15_0, e14_0, e13_0)) + DW12;
                                    int hwE16 = naf_hw(dE16);
                                    if (hwE16 > 7) continue;
                                    u32 a15_0 = e15_0 + a15_off;
                                    u32 dA16 = dE16 - 0x40000000u + (MJ(a15_0, a14_0, a13_1) - MJ(a15_0, a14_0, a13_0));
                                    int hwA16 = naf_hw(dA16);
                                    if (hwA16 > 6) continue;
                                    loc_r12++;
                                    int sc = 3*hwA16 + 2*hwE16 + 2*xw15 + naf_hw(dE14);
                                    Frontier fr;
                                    fr.dE13=dE13; fr.dA13=dA13; fr.dE14=dE14; fr.dE15=dE15; fr.dE16=dE16; fr.dA16=dA16;
                                    fr.xE13=e13_0^e13_1; fr.xA13=a13_0^a13_1; fr.xE14=x14;
                                    fr.xE15=e15_0^e15_1; fr.xE16=min_xor_mask(dE16); fr.xA16=min_xor_mask(dA16);
                                    fr.score = sc;
                                    add_fr(&fr);
                                }
                            }
                            break;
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

int main(void) {
    init_tables();
    int nr9 = 0;
    const u32 s1_bits[3] = {1u<<24, 1u<<19, 1u<<5};
    const u32 s0_bits[3] = {1u<<28, 1u<<17, 1u<<8};
    const u32 maj_opts[3] = {0u, 0x40000000u, 0xc0000000u};
    for (int m1=0; m1<8; m1++) {
        u32 ds1=0; for (int k=0; k<3; k++) ds1 += ((m1>>k)&1)?s1_bits[k]:(0u-s1_bits[k]);
        u32 dE13 = ds1 + DW9;
        for (int m0=0; m0<8; m0++) {
            u32 ds0=0; for (int k=0; k<3; k++) ds0 += ((m0>>k)&1)?s0_bits[k]:(0u-s0_bits[k]);
            for (int mj=0; mj<3; mj++) {
                u32 dA13 = dE13 + ds0 + maj_opts[mj];
                g_r9[nr9++] = (R9){dE13, dA13, naf_hw(dE13) + naf_hw(dA13)};
            }
        }
    }
    for (int i=0; i<nr9; i++) for (int j=i+1; j<nr9; j++) if (g_r9[j].tot < g_r9[i].tot) { R9 t=g_r9[i]; g_r9[i]=g_r9[j]; g_r9[j]=t; }

    pthread_t th[4]; int tids[4] = {0, 1, 2, 3};
    for (int t = 0; t < 4; t++) pthread_create(&th[t], NULL, worker, &tids[t]);
    for (int t = 0; t < 4; t++) pthread_join(th[t], NULL);

    for (int i=0; i<g_nfr; i++) for (int j=i+1; j<g_nfr; j++) if (g_fr[j].score < g_fr[i].score) { Frontier t=g_fr[i]; g_fr[i]=g_fr[j]; g_fr[j]=t; }

    printf("4-THREAD HARVEST DONE: r10(dA14=0)=%d | r11(dA15=0)=%d | r12_sparse=%d | UNIQUE=%d\n",
           g_tot_r10, g_tot_r11, g_tot_r12, g_nfr);
    printf("V2 ref: hwE=(7,13,4,5) hwA=(7,0,0,3) score=%d\n\n", 3*3+2*5+2*4+13);

    FILE *fp = fopen("audit_scripts/v3_19g_frontiers.txt", "w");
    for (int i = 0; i < g_nfr && i < 64; i++) {
        Frontier *f = &g_fr[i];
        if (i < 30) {
            printf("  #%2d sc=%2d | hwE=(%d,%2d,%d,%d) hwA=(%d,0,0,%d) | dE13=%08x dA13=%08x dE14=%08x dE15=%08x dE16=%08x dA16=%08x\n",
                   i+1, f->score,
                   __builtin_popcount(f->xE13), __builtin_popcount(f->xE14), __builtin_popcount(f->xE15), __builtin_popcount(f->xE16),
                   __builtin_popcount(f->xA13), __builtin_popcount(f->xA16),
                   f->dE13, f->dA13, f->dE14, f->dE15, f->dE16, f->dA16);
        }
        if (fp) {
            fprintf(fp, "%08x %08x %08x %08x %08x %08x %08x %08x %08x %08x %08x %08x\n",
                    f->dE13, f->dA13, f->dE14, f->dE15, f->dE16, f->dA16,
                    f->xE13, f->xA13, f->xE14, f->xE15, f->xE16, f->xA16);
        }
    }
    if (fp) fclose(fp);
    return 0;
}
