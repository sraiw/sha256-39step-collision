/*
 * exp_r39_24e_mega_harvest_m1max.c — 10-Core Mega-Harvester on m1max (64 GiB RAM) for:
 *   (A) b=31 Left Frontiers (r=8..12, ALL 6 top linear dW11 specs, 4M hash table -> 500+ frontiers!)
 *   (B) b=31 Right Tails (hw17=6,7,8, EXACT dE[18]==0, BOTH p_rhs=0 & p_rhs=1 -> 200+ SMC-verified!)
 *   (C) V3 (b=30) Right Tails (hw17=6,7, 80M iterations hunting EXACT dE[18]==0 AND hw14<=1!)
 *
 * Build & Run on m1max:
 *   clang -O3 -march=native -pthread -Wall -Wextra -Werror exp_r39_24e_mega_harvest_m1max.c -lm -o r39_24e && ./r39_24e
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <time.h>

typedef uint32_t u32;
typedef uint64_t u64;

static const u32 K[39] = {
 0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
 0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
 0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
 0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
 0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu
};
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
static inline u32 hash32(u32 x) {
    x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; x ^= x >> 16; return x;
}
static inline int naf_hw(u32 d) {
    int best = 33;
    for (int neg = 0; neg < 2; neg++) {
        u64 v = neg ? (u64)(0u - d) : (u64)d; int w = 0;
        for (int b = 0; b < 32; b++) { if (v & 1ULL) { w++; if (v & 2ULL) v += 1ULL; else v -= 1ULL; } v >>= 1; }
        if (w < best) best = w;
    }
    return best;
}
static inline u32 min_xor_mask(u32 d) {
    u32 best_x = d; int best_hw = 33;
    for (int neg = 0; neg < 2; neg++) {
        u64 v = neg ? (u64)(0u - d) : (u64)d; u32 fv = 0;
        for (int b = 0; b < 32; b++) {
            if (v & 1ULL) { if (v & 2ULL) { if (!neg) fv |= (1u<<b); v += 1ULL; } else { if (neg) fv |= (1u<<b); v -= 1ULL; } }
            v >>= 1;
        }
        u32 x = fv ^ (fv + d); int hw = __builtin_popcount(x);
        if (hw < best_hw) { best_hw = hw; best_x = x; }
    }
    return best_x;
}
static inline u32 min_xor_word(u32 d, u32 rnd) {
    u32 x = min_xor_mask(d);
    u32 wm = x & 0x7fffffffu, wv = ((x - d) >> 1) & 0x7fffffffu;
    return (rnd & ~wm) | wv;
}
static inline int a16_parity_mask(u32 xA16) {
    int p_s0 = __builtin_parity(xA16 & ((1u<<2)|(1u<<13)|(1u<<22)));
    if (xA16 & 1u) return 3;
    return p_s0 ? 2 : 1;
}

static u32 S1_ROW[32];

static int solve_gf2(u32 e_mask, u32 e_val, u32 s1_mask, u32 s1_val, u32 rnd, u32 *out_x) {
    u32 piv_m[32] = {0}; int piv_r[32] = {0}, is_piv[32] = {0};
    for (int b = 0; b < 32; b++) if ((e_mask >> b) & 1u) {
        u32 m = 1u << b; int r = (e_val >> b) & 1;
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
    for (int b = 0; b < 32; b++) {
        if (!is_piv[b]) { if ((rnd >> b) & 1u) x |= (1u << b); }
        else { int val = piv_r[b] ^ (__builtin_parity(piv_m[b] & x)); if (val) x |= (1u << b); }
    }
    *out_x = x;
    return 1;
}

/* ==================== PART A: MEGA b=31 LEFT FRONTIERS (6 linear dW11 specs) ==================== */
#define N_DW11 6
static const u32 DW11_LIST[N_DW11] = {0x0c03b9a8u, 0x0c03b558u, 0x0bfbba98u, 0xec03b998u, 0xec03b668u, 0x13fc4698u};
static const u32 GOOD_DS0_11[12] = {
    0x40017cbfu, 0x3ffe7cbfu, 0x3ffe833fu, 0xbffe7cbfu, 0xc0017cbfu, 0xbffe833fu,
    0xbffe7cc1u, 0x3ffe7cc1u, 0x4001833fu, 0xc001833fu, 0xc0017cc1u, 0x40017cc1u
};
static u32 g_w11[N_DW11][8192];
static int g_nw11[N_DW11];

typedef struct { int8_t s1_req, e14_req, next_c; } Opt11;
static int solve_r11_algebraic(u32 dE14, u32 x14, u32 e13_0, u32 e13_1, u32 e12_0, u32 e12_1, u32 target, u32 *sols, int max_sols) {
    u32 rhs = x14 - dE14; if (rhs & 1u) return 0;
    u32 wm14 = x14 & 0x7fffffffu, wv14 = (rhs >> 1) & 0x7fffffffu;
    if (wv14 & ~wm14) return 0;
    u32 ms1 = S1(x14);
    Opt11 opts[32][3][8]; int nopt[32][3]; memset(nopt, 0, sizeof(nopt));
    for (int b = 0; b < 32; b++) {
        int tb = (target >> b) & 1, x14b = (x14 >> b) & 1, ms1b = (ms1 >> b) & 1;
        int f0 = (e13_0 >> b) & 1, f1 = (e13_1 >> b) & 1, g0 = (e12_0 >> b) & 1, g1 = (e12_1 >> b) & 1;
        int nch = 0; int8_t ch_e[2]; int ch_d[2];
        if (x14b && b < 31) { int e0 = (wv14 >> b) & 1; ch_e[0]=(int8_t)e0; ch_d[0]=((e0^1)?f1:g1)-(e0?f0:g0); nch=1; }
        else if (x14b) { int d0=f1-g0, d1=g1-f0; if (d0==d1){ch_e[0]=-1;ch_d[0]=d0;nch=1;} else {ch_e[0]=0;ch_d[0]=d0;ch_e[1]=1;ch_d[1]=d1;nch=2;} }
        else { int d0=g1-g0, d1=f1-f0; if (d0==d1){ch_e[0]=-1;ch_d[0]=d0;nch=1;} else {ch_e[0]=0;ch_d[0]=d0;ch_e[1]=1;ch_d[1]=d1;nch=2;} }
        int ns1 = 0; int8_t s1_r[2]; int s1_d[2];
        if (!ms1b) { s1_r[0]=-1; s1_d[0]=0; ns1=1; }
        else if (b==31) { s1_r[0]=-1; s1_d[0]=1; ns1=1; }
        else { s1_r[0]=0; s1_d[0]=1; s1_r[1]=1; s1_d[1]=-1; ns1=2; }
        for (int ci = 0; ci < 3; ci++) {
            int cin = ci - 1;
            for (int i = 0; i < nch; i++) for (int j = 0; j < ns1; j++) {
                int sum = s1_d[j] + ch_d[i] + cin; if ((sum & 1) != tb) continue;
                int cout = (b == 31) ? 0 : ((sum - tb) >> 1); if (cout < -1 || cout > 1) continue;
                opts[b][ci][nopt[b][ci]++] = (Opt11){ s1_r[j], ch_e[i], (int8_t)(cout + 1) };
            }
        }
    }
    uint8_t reach[33][3]; memset(reach, 0, sizeof(reach)); reach[32][0]=reach[32][1]=reach[32][2]=1;
    for (int b=31; b>=0; b--) for (int ci=0; ci<3; ci++)
        for (int k=0; k<nopt[b][ci]; k++) if (reach[b+1][opts[b][ci][k].next_c]) { reach[b][ci]=1; break; }
    if (!reach[0][1]) return 0;
    int nsol=0, nodes=0;
    struct { int b, ci, k; u32 em, ev, sm, sv; } stk[33];
    int sp=0; stk[0]=(typeof(stk[0])){0,1,0,wm14,wv14,0,0};
    while (sp >= 0 && nsol < max_sols && nodes < 192) {
        int b = stk[sp].b;
        if (b == 32) {
            nodes++; u32 e14_0 = 0;
            if (solve_gf2(stk[sp].em, stk[sp].ev, stk[sp].sm, stk[sp].sv, 0u, &e14_0)) {
                u32 e14_1 = e14_0 + dE14;
                if ((e14_0^e14_1)==x14 && ((S1(e14_1)-S1(e14_0))+(CH(e14_1,e13_1,e12_1)-CH(e14_0,e13_0,e12_0)))==target)
                    sols[nsol++] = e14_0;
            }
            sp--; continue;
        }
        int ci = stk[sp].ci; if (stk[sp].k >= nopt[b][ci]) { sp--; continue; }
        Opt11 o = opts[b][ci][stk[sp].k++]; if (!reach[b+1][o.next_c]) continue;
        u32 em=stk[sp].em, ev=stk[sp].ev, sm=stk[sp].sm, sv=stk[sp].sv;
        if (o.e14_req >= 0) { if ((em>>b)&1u) { if (((ev>>b)&1u)!=(u32)o.e14_req) continue; } else { em|=(1u<<b); if (o.e14_req) ev|=(1u<<b); } }
        if (o.s1_req >= 0) { sm|=(1u<<b); if (o.s1_req) sv|=(1u<<b); }
        sp++; stk[sp]=(typeof(stk[0])){b+1, o.next_c, 0, em, ev, sm, sv};
    }
    return nsol;
}

#define HT_BITS 22
#define HT_SIZE (1u << HT_BITS)
#define HT_MASK (HT_SIZE - 1u)
typedef struct { u32 key, e13, e12, e11; int used; } HEntry;
typedef struct {
    int dw11_idx, par_mask, score;
    u32 dE13, dA13, dE14, dE15, dE16, dA16;
    u32 xE13, xA13, xE14, xE15, xE16, xA16;
} Frontier;

#define MAX_FR 1024
static Frontier g_fr_p1[MAX_FR], g_fr_p0[MAX_FR];
static int g_np1 = 0, g_np0 = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;
typedef struct { u32 dE13, dA13; int tot; } R9;
static R9 g_r9[128];

static void add_bkt(Frontier *arr, int *cnt, const Frontier *f) {
    for (int i = 0; i < *cnt; i++) {
        if (arr[i].dw11_idx == f->dw11_idx && arr[i].dA16 == f->dA16 && arr[i].dE16 == f->dE16 && arr[i].dE15 == f->dE15) {
            if (f->score < arr[i].score) arr[i] = *f;
            return;
        }
    }
    if (*cnt < MAX_FR) arr[(*cnt)++] = *f;
    else { int wi=0; for (int i=1;i<*cnt;i++) if (arr[i].score > arr[wi].score) wi=i; if (f->score < arr[wi].score) arr[wi]=*f; }
}

static void *left_worker(void *arg) {
    int tid = *(int *)arg;
    HEntry *ht = (HEntry *)calloc(HT_SIZE, sizeof(HEntry));
    u64 rng = 0x20261201ee0000ULL + (u64)tid * 0x9e3779b97f4a7c15ULL;
    for (int pi = tid; pi < 50; pi += 10) {
        u32 dE13 = g_r9[pi].dE13, dA13 = g_r9[pi].dA13;
        memset(ht, 0, HT_SIZE * sizeof(HEntry));
        for (int it = 0; it < 2000000; it++) {
            u32 e13_0 = min_xor_word(dE13, (u32)sm64(&rng)), e13_1 = e13_0 + dE13;
            u32 e12_0 = (u32)sm64(&rng), e12_1 = e12_0 ^ 0x80000000u;
            u32 e11_0 = (u32)sm64(&rng);
            u32 u = (S1(e13_1)-S1(e13_0)) + (CH(e13_1,e12_1,e11_0)-CH(e13_0,e12_0,e11_0)) + 0x80000000u;
            u32 h = hash32(u) & HT_MASK;
            for (int p=0;p<6;p++) { u32 s=(h+(u32)p)&HT_MASK; if (!ht[s].used){ht[s]=(HEntry){u,e13_0,e12_0,e11_0,1};break;} if (ht[s].key==u) break; }
        }
        int hits10 = 0;
        for (int it = 0; it < 2000000 && hits10 < 240; it++) {
            u32 a13_0 = min_xor_word(dA13, (u32)sm64(&rng)), a13_1 = a13_0 + dA13;
            u32 a12_0 = (u32)sm64(&rng), a12_1 = a12_0 ^ 0x80000000u;
            u32 a11_0 = (u32)sm64(&rng);
            u32 v = 0u - ((S0(a13_1)-S0(a13_0)) + (MJ(a13_1,a12_1,a11_0)-MJ(a13_0,a12_0,a11_0)));
            u32 h = hash32(v) & HT_MASK;
            for (int p=0;p<6;p++) {
                u32 s=(h+(u32)p)&HT_MASK; if (!ht[s].used) break;
                if (ht[s].key == v) {
                    hits10++;
                    u32 dE14 = v, e13_0 = ht[s].e13, e13_1 = e13_0 + dE13, e12_0 = ht[s].e12, e12_1 = e12_0 ^ 0x80000000u, e11_0 = ht[s].e11;
                    u32 x14_list[4]; x14_list[0] = min_xor_mask(dE14);
                    for (int k=1;k<4;k++) { u32 r=(u32)sm64(&rng); x14_list[k]=r^(r+dE14); }
                    u32 actA = (a13_0^a13_1) | 0x80000000u;
                    int bits[16], nb = 0; for (int b=0;b<32;b++) if ((actA>>b)&1u) bits[nb++]=b;
                    int lim = (nb <= 8) ? (1 << nb) : 160;
                    for (int m=0; m<lim; m++) {
                        u32 a14_0 = 0;
                        if (nb <= 8) { for (int k=0;k<nb;k++) if ((m>>k)&1) a14_0 |= (1u<<bits[k]); }
                        else a14_0 = (u32)sm64(&rng);
                        u32 dE15 = 0u - (MJ(a14_0,a13_1,a12_1)-MJ(a14_0,a13_0,a12_0));
                        if (naf_hw(dE15) > 7) continue;
                        for (int di = 0; di < N_DW11; di++) {
                            u32 dw11 = DW11_LIST[di];
                            for (int xi = 0; xi < 4; xi++) {
                                u32 x14 = x14_list[xi], sols[2];
                                int ns = solve_r11_algebraic(dE14, x14, e13_0, e13_1, e12_0, e12_1, dE15 - dw11, sols, 2);
                                if (!ns) continue;
                                for (int si = 0; si < ns; si++) {
                                    u32 e14_0 = sols[si], e14_1 = e14_0 + dE14;
                                    u32 e15_base = a11_0 + e11_0 + S1(e14_0) + CH(e14_0,e13_0,e12_0) + K[11];
                                    u32 a15_off = S0(a14_0) + MJ(a14_0,a13_0,a12_0) - a11_0;
                                    int nw = g_nw11[di];
                                    for (int wi = 0; wi < nw; wi++) {
                                        u32 e15_0 = e15_base + g_w11[di][wi], e15_1 = e15_0 + dE15;
                                        int xw15 = __builtin_popcount(e15_0 ^ e15_1);
                                        if (xw15 > 7) continue;
                                        u32 dE16 = (S1(e15_1)-S1(e15_0)) + (CH(e15_1,e14_1,e13_1)-CH(e15_0,e14_0,e13_0)) + 0xffdfd000u;
                                        int hwE16 = naf_hw(dE16); if (hwE16 > 8) continue;
                                        u32 a15_0 = e15_0 + a15_off;
                                        u32 dA16 = dE16 + 0x80000000u + (MJ(a15_0,a14_0,a13_1)-MJ(a15_0,a14_0,a13_0));
                                        int hwA16 = naf_hw(dA16); if (hwA16 > 7) continue;
                                        u32 xA16 = min_xor_mask(dA16);
                                        int pm = a16_parity_mask(xA16);
                                        Frontier fr = {di, pm, 3*hwA16+2*hwE16+2*xw15+naf_hw(dE14),
                                            dE13, dA13, dE14, dE15, dE16, dA16,
                                            e13_0^e13_1, a13_0^a13_1, x14, e15_0^e15_1, min_xor_mask(dE16), xA16};
                                        pthread_mutex_lock(&g_mtx);
                                        if (pm & 2) add_bkt(g_fr_p1, &g_np1, &fr);
                                        if (pm & 1) add_bkt(g_fr_p0, &g_np0, &fr);
                                        pthread_mutex_unlock(&g_mtx);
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
    return NULL;
}

/* ==================== PART B: MEGA b=31 (hw<=8) + V3 (hw<=7) EXACT dE[18]==0 TAILS ==================== */
typedef struct { int8_t s1_req, e_req, ch_opt, next_c; } Opt18;
static int solve_r18_de14_zero(u32 dE17, u32 x17, u32 e16_0, u32 e16_1, u32 x16,
                               u32 e15_0, u32 e15_1, u32 x15, u32 pin_m, u32 pin_v, u32 target, u32 rnd,
                               u32 *out_e17, u32 *out_e16, u32 *out_e15) {
    u32 rhs = x17 - dE17; if (rhs & 1u) return 0;
    u32 wm17 = x17 & 0x7fffffffu, wv17 = (rhs >> 1) & 0x7fffffffu;
    if (wv17 & ~wm17) return 0;
    if ((wm17 & pin_m) && (((wv17 ^ pin_v) & wm17 & pin_m) != 0)) return 0;
    wm17 |= pin_m; wv17 |= (pin_v & pin_m);
    u32 ms1 = S1(x17);
    Opt18 opts[32][3][16]; int nopt[32][3]; memset(nopt, 0, sizeof(nopt));
    for (int b = 0; b < 32; b++) {
        int tb=(target>>b)&1, x17b=(x17>>b)&1, ms1b=(ms1>>b)&1;
        int f0=(e16_0>>b)&1, f1=(e16_1>>b)&1, g0=(e15_0>>b)&1, g1=(e15_1>>b)&1;
        int ff = !((x16>>b)&1), gf = !((x15>>b)&1);
        int nch=0; int8_t ch_e[6], ch_fg[6]; int ch_d[6];
        if (x17b) {
            int elo=(b<31)?((wv17>>b)&1):0, ehi=(b<31)?elo:1;
            for (int e0=elo;e0<=ehi;e0++) {
                int e1=e0^1;
                for (int fv=(ff?0:f0); fv<=(ff?1:f0); fv++) {
                    int tf0=ff?fv:f0, tf1=ff?fv:f1;
                    for (int gv=(gf?0:g0); gv<=(gf?1:g0); gv++) {
                        int tg0=gf?gv:g0, tg1=gf?gv:g1;
                        int d=(e1?tf1:tg1)-(e0?tf0:tg0);
                        int dup=0; for (int k=0;k<nch;k++) if (ch_e[k]==e0 && ch_d[k]==d){dup=1;break;}
                        if (!dup && nch<6) { ch_e[nch]=(int8_t)e0; ch_fg[nch]=(int8_t)((ff?((fv<<2)|8):0)|(gf?(gv|2):0)); ch_d[nch]=d; nch++; }
                    }
                }
            }
        } else {
            int d0=g1-g0, d1=f1-f0;
            if (d0==d1){ch_e[0]=-1;ch_fg[0]=0;ch_d[0]=d0;nch=1;}
            else {ch_e[0]=0;ch_fg[0]=0;ch_d[0]=d0;ch_e[1]=1;ch_fg[1]=0;ch_d[1]=d1;nch=2;}
        }
        int ns1=0; int8_t s1_r[2]; int s1_d[2];
        if (!ms1b){s1_r[0]=-1;s1_d[0]=0;ns1=1;} else if (b==31){s1_r[0]=-1;s1_d[0]=1;ns1=1;}
        else {s1_r[0]=0;s1_d[0]=1;s1_r[1]=1;s1_d[1]=-1;ns1=2;}
        for (int ci=0;ci<3;ci++) for (int i=0;i<nch;i++) for (int j=0;j<ns1;j++) {
            int sum=s1_d[j]+ch_d[i]+(ci-1); if ((sum&1)!=tb) continue;
            int co=(b==31)?0:((sum-tb)>>1); if (co<-1||co>1) continue;
            if (nopt[b][ci]<16) opts[b][ci][nopt[b][ci]++]=(Opt18){s1_r[j],ch_e[i],ch_fg[i],(int8_t)(co+1)};
        }
    }
    uint8_t reach[33][3]; memset(reach,0,sizeof(reach)); reach[32][0]=reach[32][1]=reach[32][2]=1;
    for (int b=31;b>=0;b--) for (int ci=0;ci<3;ci++) for (int k=0;k<nopt[b][ci];k++) if (reach[b+1][opts[b][ci][k].next_c]){reach[b][ci]=1;break;}
    if (!reach[0][1]) return 0;
    struct { int b, ci, k; u32 em, ev, sm, sv, fm, fv, gm, gv; } stk[33];
    int sp=0, nodes=0; stk[0]=(typeof(stk[0])){0,1,0,wm17,wv17,0,0,0,0,0,0};
    while (sp>=0 && nodes<96) {
        int b=stk[sp].b;
        if (b==32) {
            nodes++; u32 e17=0;
            if (solve_gf2(stk[sp].em, stk[sp].ev, stk[sp].sm, stk[sp].sv, rnd, &e17)) {
                u32 e17_1=e17+dE17, ne16=(e16_0&~stk[sp].fm)|stk[sp].fv, ne16_1=ne16+(e16_1-e16_0);
                u32 ne15=(e15_0&~stk[sp].gm)|stk[sp].gv, ne15_1=ne15+(e15_1-e15_0);
                if ((e17^e17_1)==x17 && (ne16^ne16_1)==x16 && (ne15^ne15_1)==x15 &&
                    ((S1(e17_1)-S1(e17))+(CH(e17_1,ne16_1,ne15_1)-CH(e17,ne16,ne15)))==target) {
                    *out_e17=e17; *out_e16=ne16; *out_e15=ne15; return 1;
                }
            }
            sp--; continue;
        }
        int ci=stk[sp].ci; if (stk[sp].k>=nopt[b][ci]){sp--;continue;}
        Opt18 o=opts[b][ci][stk[sp].k++]; if (!reach[b+1][o.next_c]) continue;
        u32 em=stk[sp].em,ev=stk[sp].ev,sm=stk[sp].sm,sv=stk[sp].sv,fm=stk[sp].fm,fv=stk[sp].fv,gm=stk[sp].gm,gv=stk[sp].gv;
        if (o.e_req>=0){ if ((em>>b)&1u){if (((ev>>b)&1u)!=(u32)o.e_req) continue;} else {em|=(1u<<b); if (o.e_req) ev|=(1u<<b);} }
        if (o.s1_req>=0){sm|=(1u<<b); if (o.s1_req) sv|=(1u<<b);}
        if (o.ch_opt&8){fm|=(1u<<b); if (o.ch_opt&4) fv|=(1u<<b);}
        if (o.ch_opt&2){gm|=(1u<<b); if (o.ch_opt&1) gv|=(1u<<b);}
        sp++; stk[sp]=(typeof(stk[0])){b+1,o.next_c,0,em,ev,sm,sv,fm,fv,gm,gv};
    }
    return 0;
}

typedef struct {
    int is_b31, p_rhs, hw17, hw16, hw15, score;
    u32 A0[4], A1[4], E0[4], E1[4], dE19;
    double smc;
} TCand;
typedef struct { u32 A[2][10], E[2][10]; } MiniSt;
static double eval_smc(const TCand *vc, int N, u64 seed) {
    u64 rs=seed;
    MiniSt *cur=(MiniSt*)malloc((size_t)N*sizeof(MiniSt)), *nx=(MiniSt*)malloc((size_t)N*sizeof(MiniSt));
    for (int i=0;i<N;i++) for (int j=0;j<4;j++){cur[i].A[0][j]=vc->A0[j];cur[i].A[1][j]=vc->A1[j];cur[i].E[0][j]=vc->E0[j];cur[i].E[1][j]=vc->E1[j];}
    u32 *p_CE0=(u32*)malloc((size_t)N*4),*p_CE1=(u32*)malloc((size_t)N*4),*p_CA0=(u32*)malloc((size_t)N*4),*p_CA1=(u32*)malloc((size_t)N*4);
    u32 dA18=vc->is_b31?0x80000000u:0xc0000000u, dE20=vc->is_b31?0xf9fe0000u:0xfcff0000u, dE22=vc->is_b31?0x80000000u:0xc0000000u;
    double tot=0.0;
    for (int r=18;r<=23;r++){
        int ic=r-14;
        for (int i=0;i<N;i++){
            MiniSt *p=&cur[i];
            u32 T1_0=p->E[0][ic-4]+S1(p->E[0][ic-1])+CH(p->E[0][ic-1],p->E[0][ic-2],p->E[0][ic-3])+K[r];
            u32 T1_1=p->E[1][ic-4]+S1(p->E[1][ic-1])+CH(p->E[1][ic-1],p->E[1][ic-2],p->E[1][ic-3])+K[r];
            u32 T2_0=S0(p->A[0][ic-1])+MJ(p->A[0][ic-1],p->A[0][ic-2],p->A[0][ic-3]);
            u32 T2_1=S0(p->A[1][ic-1])+MJ(p->A[1][ic-1],p->A[1][ic-2],p->A[1][ic-3]);
            p_CE0[i]=p->A[0][ic-4]+T1_0; p_CE1[i]=p->A[1][ic-4]+T1_1; p_CA0[i]=T1_0+T2_0; p_CA1[i]=T1_1+T2_1;
        }
        int got=0; u64 tries=0;
        while (got<N){
            tries++; if (tries>40000000ULL){tot=-999.0;goto done;}
            int idx=(int)(sm64(&rs)%(u64)N); u32 wx=(u32)(sm64(&rs)>>32);
            u32 ex=p_CE0[idx]+wx, ey=p_CE1[idx]+wx, ax=p_CA0[idx]+wx, ay=p_CA1[idx]+wx;
            if (r==18 && ((ay-ax)!=dA18||ex!=ey)) continue;
            if (r==19 && (ax!=ay||(ey-ex)!=vc->dE19)) continue;
            if (r==20 && (ax!=ay||(ey-ex)!=dE20)) continue;
            if (r==21 && (ax!=ay||ex!=ey)) continue;
            if (r==22 && (ax!=ay||(ey-ex)!=dE22)) continue;
            if (r==23 && (ax!=ay||ex!=ey||(!vc->is_b31 && ((ex>>30)&1u)!=0u))) continue;
            if (r<23){
                MiniSt *p=&cur[idx]; int ni=ic+1;
                u32 t1_0=p->E[0][ni-4]+S1(ex)+CH(ex,p->E[0][ni-2],p->E[0][ni-3]);
                u32 t1_1=p->E[1][ni-4]+S1(ey)+CH(ey,p->E[1][ni-2],p->E[1][ni-3]);
                u32 t2_0=S0(ax)+MJ(ax,p->A[0][ni-2],p->A[0][ni-3]);
                u32 t2_1=S0(ay)+MJ(ay,p->A[1][ni-2],p->A[1][ni-3]);
                u32 de_nx=(p->A[1][ni-4]+t1_1)-(p->A[0][ni-4]+t1_0), da_nx=(t1_1+t2_1)-(t1_0+t2_0);
                if (da_nx!=0u) continue;
                int nr=r+1;
                if (nr==19 && de_nx!=vc->dE19) continue;
                if (nr==20 && de_nx!=dE20) continue;
                if (nr==21 && de_nx!=0u) continue;
                if (nr==22 && de_nx!=dE22) continue;
                if (nr==23 && de_nx!=0u) continue;
            }
            MiniSt s=cur[idx]; s.E[0][ic]=ex; s.E[1][ic]=ey; s.A[0][ic]=ax; s.A[1][ic]=ay; nx[got++]=s;
        }
        tot += log2((double)(N-1)/(double)(tries-1));
        MiniSt *tmp=cur; cur=nx; nx=tmp;
    }
done:
    free(cur);free(nx);free(p_CE0);free(p_CE1);free(p_CA0);free(p_CA1);
    return tot;
}

#define MAX_T 256
static TCand g_b31_t[MAX_T], g_v3_t[MAX_T];
static int g_nb31_t = 0, g_nv3_t = 0;
static u64 g_b31_hw7 = 0, g_v3_exact = 0;

static void add_tc(TCand *arr, int *cnt, const TCand *c) {
    pthread_mutex_lock(&g_mtx);
    for (int i=0;i<*cnt;i++) if ((arr[i].E1[3]-arr[i].E0[3])==(c->E1[3]-c->E0[3]) && (arr[i].E1[2]-arr[i].E0[2])==(c->E1[2]-c->E0[2]) && (arr[i].A1[0]-arr[i].A0[0])==(c->A1[0]-c->A0[0])) {
        if (c->score < arr[i].score) arr[i]=*c; pthread_mutex_unlock(&g_mtx); return;
    }
    if (*cnt < MAX_T) arr[(*cnt)++] = *c;
    else { int wi=0; for (int i=1;i<*cnt;i++) if (arr[i].score > arr[wi].score) wi=i; if (c->score < arr[wi].score) arr[wi]=*c; }
    pthread_mutex_unlock(&g_mtx);
}

static void *tail_worker(void *arg) {
    int tid = *(int *)arg;
    int is_b31 = (tid < 5); /* 5 threads b=31 (hw<=8 + hw<=7!), 5 threads V3 b=30 (hw<=7, 15M/thr = 75M total!) */
    u64 rng = 0x202612019999ULL + (u64)tid * 0x9e3779b97f4a7c15ULL;
    const u32 dE19_v3[4]  = {0xfff80020u, 0x00080020u, 0xfff7ffe0u, 0x0007ffe0u};
    const u32 dE19_b31[4] = {0xfff00040u, 0x00100040u, 0xffefffc0u, 0x000fffc0u};
    u32 dE20 = is_b31 ? 0xf9fe0000u : 0xfcff0000u;
    u32 dA18 = is_b31 ? 0x80000000u : 0xc0000000u;
    u32 b_msb = is_b31 ? 0x80000000u : 0x40000000u;
    int max_hw17 = is_b31 ? (tid == 0 || tid == 1 ? 7 : 8) : 7;
    u64 niter = is_b31 ? 6000000ULL : 16000000ULL;

    for (u64 it = 0; it < niter; it++) {
        u32 dE19 = is_b31 ? dE19_b31[sm64(&rng) & 3u] : dE19_v3[sm64(&rng) & 3u];
        u32 e20_0 = min_xor_word(dE20, (u32)sm64(&rng)), e20_1 = e20_0 + dE20;
        u32 e19_0 = min_xor_word(dE19, (u32)sm64(&rng)), e19_1 = e19_0 + dE19;
        u32 e18_0 = (u32)sm64(&rng), e18_1 = e18_0;
        u32 dE17 = 0u - ((S1(e20_1)-S1(e20_0)) + (CH(e20_1,e19_1,e18_1)-CH(e20_0,e19_0,e18_0)));
        u32 x17 = min_xor_mask(dE17);
        int hw17 = __builtin_popcount(x17);
        if (hw17 > max_hw17) continue;

        u32 x20 = e20_0^e20_1, x19 = e19_0^e19_1, free19 = ~(x20|x19), ds1_19 = S1(e19_1)^S1(e19_0);
        e19_0 = (e19_0 & ~(x17 & free19)) | ((x17 & free19) & ~ds1_19); e19_1 = e19_0 + dE19;
        if ((e19_0^e19_1) != x19) continue;
        e18_0 &= ~(x17 & free19); e18_1 = e18_0;
        if ((0u - ((S1(e20_1)-S1(e20_0)) + (CH(e20_1,e19_1,e18_1)-CH(e20_0,e19_0,e18_0)))) != dE17) continue;

        u32 e17_tmp = min_xor_word(dE17, (u32)sm64(&rng)), e17_tmp1 = e17_tmp + dE17;
        u32 dE16 = 0u - ((S1(e19_1)-S1(e19_0)) + (CH(e19_1,e18_1,e17_tmp1)-CH(e19_0,e18_0,e17_tmp)));
        u32 e16_0 = min_xor_word(dE16, (u32)sm64(&rng)), e16_1 = e16_0 + dE16;
        u32 x16 = e16_0^e16_1; int hw16 = __builtin_popcount(x16);
        if (hw16 > 3) continue;

        u32 a19_0 = (u32)sm64(&rng), a19_1 = a19_0;
        u32 a18_0 = min_xor_word(dA18, (u32)sm64(&rng)), a18_1 = a18_0 + dA18;
        u32 a17_0 = ((u32)sm64(&rng) & ~b_msb) | (a19_0 & b_msb), a17_1 = a17_0;
        u32 dA16 = dE20 + (MJ(a19_1,a18_1,a17_1)-MJ(a19_0,a18_0,a17_0));
        u32 a16_0 = min_xor_word(dA16, (u32)sm64(&rng)), a16_1 = a16_0 + dA16;
        u32 x16a = a16_0^a16_1;
        a17_0 = (a17_0 & ~(x16a & ~b_msb)) | (a18_0 & (x16a & ~b_msb)); a17_1 = a17_0;

        u32 dA15 = dE19 + (S0(a18_1)-S0(a18_0)) + (MJ(a18_1,a17_1,a16_1)-MJ(a18_0,a17_0,a16_0));
        u32 a15_0 = min_xor_word(dA15, (u32)sm64(&rng)), a15_1 = a15_0 + dA15;
        u32 dE15 = dE19 - dA15 - (CH(e18_1,e17_tmp1,e16_1)-CH(e18_0,e17_tmp,e16_0));
        u32 e15_0 = min_xor_word(dE15, (u32)sm64(&rng)), e15_1 = e15_0 + dE15;
        u32 x15 = e15_0^e15_1; int hw15 = __builtin_popcount(x15);
        if (hw15 > 4) continue;

        u32 pin_m = x19 & ~x17, pin_v = e17_tmp & pin_m;
        u32 free_a17 = (a15_0^a15_1) & ~x16a & ~b_msb;
        for (int tries_a = 0; tries_a < 8; tries_a++) {
            u32 ta17 = (tries_a == 0) ? a17_0 : ((a17_0 & ~free_a17) | ((u32)sm64(&rng) & free_a17));
            u32 dA14 = (0u - dA18) + (MJ(ta17,a16_1,a15_1)-MJ(ta17,a16_0,a15_0));
            u32 s17=0, s16=0, s15=0;
            if (!solve_r18_de14_zero(dE17, x17, e16_0, e16_1, x16, e15_0, e15_1, x15, pin_m, pin_v, 0u-dA14, (u32)sm64(&rng), &s17, &s16, &s15))
                continue;
            u32 s17_1=s17+dE17, s16_1=s16+dE16, s15_1=s15+dE15;
            if ((0u-((S1(e19_1)-S1(e19_0))+(CH(e19_1,e18_1,s17_1)-CH(e19_0,e18_0,s17)))) != dE16) continue;
            if ((dE19-dA15-(CH(e18_1,s17_1,s16_1)-CH(e18_0,s17,s16))) != dE15) continue;
            if ((0u-(dA14+(S1(s17_1)-S1(s17))+(CH(s17_1,s16_1,s15_1)-CH(s17,s16,s15)))) != 0u) continue;
            u32 a14_0 = min_xor_word(dA14, (u32)sm64(&rng)), a14_1 = a14_0 + dA14;
            int p_rhs = __builtin_parity(x16 & ((1u<<6)|(1u<<11)|(1u<<25))) ^ (int)((CH(s16_1,s15_1,0u)^CH(s16,s15,0u))&1u);
            TCand c; memset(&c, 0, sizeof(c));
            c.is_b31=is_b31; c.p_rhs=p_rhs; c.hw17=hw17; c.hw16=hw16; c.hw15=hw15; c.dE19=dE19;
            c.A0[0]=a14_0; c.A1[0]=a14_1; c.A0[1]=a15_0; c.A1[1]=a15_1; c.A0[2]=a16_0; c.A1[2]=a16_1; c.A0[3]=ta17; c.A1[3]=ta17;
            c.E0[0]=0u; c.E1[0]=0u; c.E0[1]=s15; c.E1[1]=s15_1; c.E0[2]=s16; c.E1[2]=s16_1; c.E0[3]=s17; c.E1[3]=s17_1;
            c.score = 12*hw17 + 4*hw16 + 3*hw15 + __builtin_popcount(a14_0^a14_1);
            if (is_b31) {
                if (hw17 <= 7) __sync_fetch_and_add(&g_b31_hw7, 1);
                add_tc(g_b31_t, &g_nb31_t, &c);
            } else {
                __sync_fetch_and_add(&g_v3_exact, 1);
                add_tc(g_v3_t, &g_nv3_t, &c);
            }
            break;
        }
    }
    return NULL;
}

static void sort_fr(Frontier *a, int n) {
    for (int i=0;i<n;i++) for (int j=i+1;j<n;j++) if (a[j].score<a[i].score){Frontier t=a[i];a[i]=a[j];a[j]=t;}
}
static void sort_tc(TCand *a, int n) {
    for (int i=0;i<n;i++) for (int j=i+1;j<n;j++) if (a[j].score<a[i].score){TCand t=a[i];a[i]=a[j];a[j]=t;}
}

int main(void) {
    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    for (int b=0;b<32;b++) S1_ROW[b]=(1u<<((b+6)%32))^(1u<<((b+11)%32))^(1u<<((b+25)%32));
    u64 rng = 0x123456789abcdef0ULL;
    for (int di=0;di<N_DW11;di++) {
        u32 dw=DW11_LIST[di]; g_nw11[di]=0;
        for (int tries=0; tries<12000000 && g_nw11[di]<4096; tries++) {
            u32 w=(u32)sm64(&rng), ds=s0(w+dw)-s0(w);
            for (int k=0;k<12;k++) if (ds==GOOD_DS0_11[k]) { g_w11[di][g_nw11[di]++]=w; break; }
        }
    }
    int nr9=0;
    const u32 s1b[3]={1u<<25,1u<<20,1u<<6}, s0b[3]={1u<<29,1u<<18,1u<<9}, mjo[2]={0u,0x80000000u};
    for (int m1=0;m1<8;m1++){u32 ds1=0;for (int k=0;k<3;k++) ds1+=((m1>>k)&1)?s1b[k]:(0u-s1b[k]); u32 dE13=ds1+0xef002000u;
        for (int m0=0;m0<8;m0++){u32 ds0=0;for (int k=0;k<3;k++) ds0+=((m0>>k)&1)?s0b[k]:(0u-s0b[k]);
            for (int mj=0;mj<2;mj++){u32 dA13=dE13+ds0+mjo[mj]; g_r9[nr9++]=(R9){dE13,dA13,naf_hw(dE13)+naf_hw(dA13)};}}}
    for (int i=0;i<nr9;i++) for (int j=i+1;j<nr9;j++) if (g_r9[j].tot<g_r9[i].tot){R9 t=g_r9[i];g_r9[i]=g_r9[j];g_r9[j]=t;}

    pthread_t th[10]; int tids[10]={0,1,2,3,4,5,6,7,8,9};
    for (int t=0;t<10;t++) pthread_create(&th[t], NULL, left_worker, &tids[t]);
    for (int t=0;t<10;t++) pthread_join(th[t], NULL);
    sort_fr(g_fr_p1, g_np1); sort_fr(g_fr_p0, g_np0);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    printf("[24e PART A] b=31 Left Harvest DONE in %.2fs: P1=%d P0=%d\n", (t1.tv_sec-t0.tv_sec)+1e-9*(t1.tv_nsec-t0.tv_nsec), g_np1, g_np0);
    FILE *fp = fopen("b31_24e_frontiers.txt", "w");
    for (int bkt=0;bkt<2;bkt++) {
        Frontier *arr=(bkt==0)?g_fr_p1:g_fr_p0; int cnt=(bkt==0)?g_np1:g_np0;
        for (int i=0;i<cnt && i<512;i++) {
            Frontier *f=&arr[i];
            fprintf(fp, "%d %08x %d %d %08x %08x %08x %08x %08x %08x %08x %08x %08x %08x %08x %08x\n",
                    bkt==0?1:0, DW11_LIST[f->dw11_idx], f->par_mask, f->score,
                    f->dE13, f->dA13, f->dE14, f->dE15, f->dE16, f->dA16,
                    f->xE13, f->xA13, f->xE14, f->xE15, f->xE16, f->xA16);
        }
    }
    fclose(fp);

    clock_gettime(CLOCK_MONOTONIC, &t0);
    for (int t=0;t<10;t++) pthread_create(&th[t], NULL, tail_worker, &tids[t]);
    for (int t=0;t<10;t++) pthread_join(th[t], NULL);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    printf("[24e PART B] Tail Harvest DONE in %.2fs | b31_uniq=%d (hw<=7 hits=%llu) | V3_uniq=%d (exact_dE18=0 hits=%llu)\n",
           (t1.tv_sec-t0.tv_sec)+1e-9*(t1.tv_nsec-t0.tv_nsec), g_nb31_t, (unsigned long long)g_b31_hw7, g_nv3_t, (unsigned long long)g_v3_exact);

    sort_tc(g_b31_t, g_nb31_t);
    fp = fopen("b31_24e_tails.txt", "w");
    int saved_b31 = 0;
    for (int i=0; i<g_nb31_t && saved_b31 < 80; i++) {
        double smc = eval_smc(&g_b31_t[i], 256, 7001ULL+(u64)i);
        if (smc < -100.0) continue;
        saved_b31++;
        TCand *c=&g_b31_t[i];
        if (saved_b31 <= 12)
            printf("  b31#%2d hw(17..15=%d,%d,%d) p_rhs=%d dE17=%08x xE17=%08x | smc=%6.2f (%+.2fb)\n",
                   saved_b31, c->hw17, c->hw16, c->hw15, c->p_rhs, c->E1[3]-c->E0[3], c->E0[3]^c->E1[3], smc, smc+61.53);
        fprintf(fp, "# rank=%d hw17=%d hw14=0 p_rhs=%d smc=%.2f gain=%+.2f dE19=%08x\n", saved_b31, c->hw17, c->p_rhs, smc, smc+61.53, c->dE19);
        fprintf(fp, "A0 %08x %08x %08x %08x\nA1 %08x %08x %08x %08x\nE0 %08x %08x %08x %08x\nE1 %08x %08x %08x %08x\n",
                c->A0[0],c->A0[1],c->A0[2],c->A0[3], c->A1[0],c->A1[1],c->A1[2],c->A1[3],
                c->E0[0],c->E0[1],c->E0[2],c->E0[3], c->E1[0],c->E1[1],c->E1[2],c->E1[3]);
    }
    fclose(fp);

    sort_tc(g_v3_t, g_nv3_t);
    fp = fopen("v3_24e_tails.txt", "w");
    int saved_v3 = 0;
    for (int i=0; i<g_nv3_t && saved_v3 < 40; i++) {
        double smc = eval_smc(&g_v3_t[i], 256, 8001ULL+(u64)i);
        if (smc < -100.0) continue;
        saved_v3++;
        TCand *c=&g_v3_t[i];
        printf("  V3#%2d  hw(17..15=%d,%d,%d) dE17=%08x xE17=%08x | smc=%6.2f (%+.2fb!!)\n",
               saved_v3, c->hw17, c->hw16, c->hw15, c->E1[3]-c->E0[3], c->E0[3]^c->E1[3], smc, smc+61.53);
        fprintf(fp, "# rank=%d hw17=%d hw14=0 p_rhs=%d smc=%.2f gain=%+.2f dE19=%08x\n", saved_v3, c->hw17, c->p_rhs, smc, smc+61.53, c->dE19);
        fprintf(fp, "A0 %08x %08x %08x %08x\nA1 %08x %08x %08x %08x\nE0 %08x %08x %08x %08x\nE1 %08x %08x %08x %08x\n",
                c->A0[0],c->A0[1],c->A0[2],c->A0[3], c->A1[0],c->A1[1],c->A1[2],c->A1[3],
                c->E0[0],c->E0[1],c->E0[2],c->E0[3], c->E1[0],c->E1[1],c->E1[2],c->E1[3]);
    }
    fclose(fp);
    printf("[24e] SAVED b31_24e_frontiers.txt, b31_24e_tails.txt (%d), v3_24e_tails.txt (%d)!\n", saved_b31, saved_v3);
    return 0;
}
