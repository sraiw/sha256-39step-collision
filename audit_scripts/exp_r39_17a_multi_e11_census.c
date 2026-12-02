/*
 * exp_r39_17a_multi_e11_census.c — Exact Multi-E11 & Multi-(E12, E11) Double Cache-Line
 * Amortization Census on FixedV2 (Extrapolated from R=21 CR8 CH-Annihilation + CR2/CR23 Amortization)!
 *
 * Key Algebraic Observation:
 *   For fixed (E17..E12) on FixedV2:
 *     - W14, W15, W16*, W17*, and gamma9 are 100% INVARIANT to E11!
 *     - Therefore ALL valid E11 siblings whose v(a2) mass lands in the SAME Stage-1 128B
 *       cache line (v_anc + Span(B5)) share 100% of Stage-1 DRAM reads AND 100% of NEON inF9(W9)!
 *     - Moreover, Stage-2 g17 = W17* - s1(W15) - gamma10(E11) - c2 - W1 depends on E11 ONLY
 *       through gamma10(E11). Any siblings sharing identical gamma10 (or same Stage-2 128B line!)
 *       share Stage-2 DRAM reads too — while generating completely DISTINCT (A7, W11, W3..W7, W18..W23)
 *       candidate message pairs with exact additive expected yield under Theorem 2!
 *
 *   More generally, for fixed (E17..E13) (varying BOTH E12 and E11):
 *     - W14 and W15 are 100% invariant, and Stage-1 g16 + W9 depend ONLY on theta = gamma9(E12) + v!
 *
 *   Most generally, across ALL 52 harvested FixedV2 bases:
 *     - Stage-1 g16 depends ONLY on psi = s1(W14) + gamma9(E12) + v,
 *       and Stage-2 g17 depends ONLY on phi = s1(W15) + gamma10(E12, E11)!
 *
 * Build & Run (M3):
 *   clang -O3 -mcpu=apple-m3 -pthread -Wall -Wextra -Werror exp_r39_17a_multi_e11_census.c -lm -o /tmp/r39_17a && /tmp/r39_17a
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>

typedef uint32_t u32;
typedef uint64_t u64;

static const u32 K[18] = {
 0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
 0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
 0xe49b69c1u,0xefbe4786u
};
static inline u32 ror(u32 x, int n) { return (x >> n) | (x << (32 - n)); }
static inline u32 S0(u32 x) { return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22); }
static inline u32 S1(u32 x) { return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25); }
static inline u32 s0(u32 x) { return ror(x, 7) ^ ror(x, 18) ^ (x >> 3); }
static inline u32 s1(u32 x) { return ror(x, 17) ^ ror(x, 19) ^ (x >> 10); }
static inline u32 CH(u32 e, u32 f, u32 g) { return (e & f) ^ (~e & g); }
static inline u32 MJ(u32 a, u32 b, u32 c) { return (a & b) ^ (a & c) ^ (b & c); }

static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static u32 Av0[22], Av1[22], Ev0[22], Ev1[22], Wv0[18], Wv1[18];
static u32 dA_mod[22], dE_mod[22], dW_mod[18];
static u32 ds0_11, ds0_12, d9_base, req_dS1_12;

static void init_v2(void) {
    const u32 CV[8] = {0xaa79ff87u,0x65c5bb49u,0xd0a84bfdu,0x90ccc398u,0xfac64fb6u,0x4ff7998au,0xb1af5ec5u,0xaa1ed4d5u};
    const u32 MX[16] = {0x8334d670u,0x3813877eu,0xf19d46d5u,0x77556fc4u,0x902f98c7u,0x0500282cu,0xa4235533u,0x9100e365u,
                        0xa76f5fe2u,0x5eb3226du,0xdd603088u,0x00a467b3u,0xa95af91eu,0xb06304adu,0x43660038u,0xd80d950fu};
    const u32 DL[16] = {0,0,0,0,0,0,0,0, 0x40000000u,0xf7801000u,0xc0000000u,0x0601dcd4u,0xffefe800u,0,0,0};
    u32 W0[18], W1[18];
    for (int i = 0; i < 16; i++) { W0[i] = MX[i]; W1[i] = MX[i] + DL[i]; }
    for (int i = 16; i < 18; i++) {
        W0[i] = s1(W0[i-2]) + W0[i-7] + s0(W0[i-15]) + W0[i-16];
        W1[i] = s1(W1[i-2]) + W1[i-7] + s0(W1[i-15]) + W1[i-16];
    }
    for (int j = 0; j < 4; j++) { Av0[3-j] = Av1[3-j] = CV[j]; Ev0[3-j] = Ev1[3-j] = CV[4+j]; }
    for (int r = 0; r < 18; r++) {
        int i = r + 4;
        u32 e0 = Av0[i-4] + Ev0[i-4] + S1(Ev0[i-1]) + CH(Ev0[i-1],Ev0[i-2],Ev0[i-3]) + K[r] + W0[r];
        Av0[i] = e0 - Av0[i-4] + S0(Av0[i-1]) + MJ(Av0[i-1],Av0[i-2],Av0[i-3]); Ev0[i] = e0;
        u32 e1 = Av1[i-4] + Ev1[i-4] + S1(Ev1[i-1]) + CH(Ev1[i-1],Ev1[i-2],Ev1[i-3]) + K[r] + W1[r];
        Av1[i] = e1 - Av1[i-4] + S0(Av1[i-1]) + MJ(Av1[i-1],Av1[i-2],Av1[i-3]); Ev1[i] = e1;
        Wv0[r] = W0[r]; Wv1[r] = W1[r]; dW_mod[r] = W1[r] - W0[r];
    }
    for (int i = 0; i < 22; i++) { dA_mod[i] = Av1[i] - Av0[i]; dE_mod[i] = Ev1[i] - Ev0[i]; }
    ds0_11 = s0(Wv1[11]) - s0(Wv0[11]); ds0_12 = s0(Wv1[12]) - s0(Wv0[12]);
    d9_base = (Ev1[13] - S1(Ev1[12])) - (Ev0[13] - S1(Ev0[12]));
    req_dS1_12 = dE_mod[13] - d9_base;
}

/* ==================== Exact Fast Split-DP for |T(v)| over all 2^32 ==================== */
/* F10(w) depends ONLY on 14 bits: lo={2,3,9,10,13,14,15}, hi={16,19,20,26,27,30,31} */
static const int F10_LO[7] = {2, 3, 9, 10, 13, 14, 15};
static const int F10_HI[7] = {16, 19, 20, 26, 27, 30, 31};
static uint8_t g_f10_lut[128][128];
static int g_lo_bit_idx[16], g_hi_bit_idx[32];

static void init_f10_lut(void) {
    for (int i = 0; i < 16; i++) g_lo_bit_idx[i] = -1;
    for (int i = 0; i < 32; i++) g_hi_bit_idx[i] = -1;
    for (int j = 0; j < 7; j++) { g_lo_bit_idx[F10_LO[j]] = j; g_hi_bit_idx[F10_HI[j]] = j; }
    for (int li = 0; li < 128; li++) {
        u32 wl = 0;
        for (int j = 0; j < 7; j++) if ((li >> j) & 1) wl |= (1u << F10_LO[j]);
        for (int hi = 0; hi < 128; hi++) {
            u32 w = wl;
            for (int j = 0; j < 7; j++) if ((hi >> j) & 1) w |= (1u << F10_HI[j]);
            g_f10_lut[li][hi] = ((s0(w + 0xC0000000u) - s0(w)) == 0x087FF000u) ? 1u : 0u;
        }
    }
}

static u64 exact_T_split_dp(u32 a8, u32 a7, u32 e12, u32 e11, u32 c6, u32 g10, u32 v_target, u32 req_b30) {
    /* Low half: bits 0..15 -> dp[state(8)][lo7(128)] */
    u64 cur[8][128], nxt[8][128];
    memset(cur, 0, sizeof(cur));
    cur[0][0] = 1;
    for (int b = 0; b < 16; b++) {
        memset(nxt, 0, sizeof(nxt));
        int a8b=(a8>>b)&1, a7b=(a7>>b)&1, e12b=(e12>>b)&1, e11b=(e11>>b)&1;
        int c6b=(c6>>b)&1, g10b=(g10>>b)&1, vb=(v_target>>b)&1;
        int lbit = (g_lo_bit_idx[b] >= 0) ? (1 << g_lo_bit_idx[b]) : 0;
        for (int st = 0; st < 8; st++) {
            int cc = (st >> 2) & 1, bv = (st >> 1) & 1, bw = st & 1;
            int any = 0;
            for (int l = 0; l < 128; l++) if (cur[st][l]) { any = 1; break; }
            if (!any) continue;
            for (int a2b = 0; a2b < 2; a2b++) {
                int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
                int mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b);
                int chb = e12b ? e11b : e10b;
                int diff = mb - chb - bv;
                if ((diff & 1) != vb) continue;
                int nbv = diff < 0 ? 1 : 0;
                int wd = g10b - a2b - bw, wb = wd & 1, nbw = wd < 0 ? 1 : 0;
                int nst = (ncc << 2) | (nbv << 1) | nbw;
                if (wb && lbit) {
                    for (int l = 0; l < 128; l++) if (cur[st][l]) nxt[nst][l | lbit] += cur[st][l];
                } else {
                    for (int l = 0; l < 128; l++) if (cur[st][l]) nxt[nst][l] += cur[st][l];
                }
            }
        }
        memcpy(cur, nxt, sizeof(cur));
    }

    /* High half: for each reachable bridge state st0 in 0..7, propagate bits 16..31 */
    u64 tot_T = 0;
    for (int st0 = 0; st0 < 8; st0++) {
        int any0 = 0;
        for (int l = 0; l < 128; l++) if (cur[st0][l]) { any0 = 1; break; }
        if (!any0) continue;
        u64 hcur[8][128], hnxt[8][128];
        memset(hcur, 0, sizeof(hcur));
        hcur[st0][0] = 1;
        for (int b = 16; b < 32; b++) {
            memset(hnxt, 0, sizeof(hnxt));
            int a8b=(a8>>b)&1, a7b=(a7>>b)&1, e12b=(e12>>b)&1, e11b=(e11>>b)&1;
            int c6b=(c6>>b)&1, g10b=(g10>>b)&1, vb=(v_target>>b)&1;
            int hbit = (g_hi_bit_idx[b] >= 0) ? (1 << g_hi_bit_idx[b]) : 0;
            for (int st = 0; st < 8; st++) {
                int cc = (st >> 2) & 1, bv = (st >> 1) & 1, bw = st & 1;
                int any = 0;
                for (int h = 0; h < 128; h++) if (hcur[st][h]) { any = 1; break; }
                if (!any) continue;
                for (int a2b = 0; a2b < 2; a2b++) {
                    int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
                    if (b == 30 && (u32)e10b != req_b30) continue;
                    int mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b);
                    int chb = e12b ? e11b : e10b;
                    int diff = mb - chb - bv;
                    if ((diff & 1) != vb) continue;
                    int nbv = diff < 0 ? 1 : 0;
                    int wd = g10b - a2b - bw, wb = wd & 1, nbw = wd < 0 ? 1 : 0;
                    int nst = (ncc << 2) | (nbv << 1) | nbw;
                    if (wb && hbit) {
                        for (int h = 0; h < 128; h++) if (hcur[st][h]) hnxt[nst][h | hbit] += hcur[st][h];
                    } else {
                        for (int h = 0; h < 128; h++) if (hcur[st][h]) hnxt[nst][h] += hcur[st][h];
                    }
                }
            }
            memcpy(hcur, hnxt, sizeof(hcur));
        }
        u64 hhist[128];
        memset(hhist, 0, sizeof(hhist));
        for (int st = 0; st < 8; st++) for (int h = 0; h < 128; h++) hhist[h] += hcur[st][h];
        for (int l = 0; l < 128; l++) {
            if (!cur[st0][l]) continue;
            u64 lc = cur[st0][l];
            for (int h = 0; h < 128; h++) {
                if (hhist[h] && g_f10_lut[l][h]) tot_T += lc * hhist[h];
            }
        }
    }
    return tot_T;
}

static u64 count_same_line_unif(u32 dv, u32 bmask) {
    u64 dp0 = 1, dp1 = 0;
    for (int b = 0; b < 32; b++) {
        u32 db = (dv >> b) & 1u, inB = (bmask >> b) & 1u;
        u64 nd0 = 0, nd1 = 0;
        if (dp0 && (inB || db == 0u)) { nd0 += dp0; if (db) nd1 += dp0; else nd0 += dp0; }
        if (dp1 && (inB || db == 1u)) { if (db) nd1 += dp1; else nd0 += dp1; nd1 += dp1; }
        dp0 = nd0; dp1 = nd1;
    }
    return dp0 + dp1;
}

/* ==================== Exact Parallel F11 & F12 Precomputation ==================== */
static u32 *g_F11 = NULL, *g_F12 = NULL;
static u64 g_nF11 = 0, g_nF12 = 0;
typedef struct { int tid, nt; u32 *b11, *b12; u64 c11, c12, cap11, cap12; } PreArg;
static void *pre_thr(void *arg) {
    PreArg *pa = (PreArg *)arg;
    u64 lo = ((u64)pa->tid * (1ULL << 32)) / (u64)pa->nt;
    u64 hi = ((u64)(pa->tid + 1) * (1ULL << 32)) / (u64)pa->nt;
    pa->cap11 = 1 << 18; pa->cap12 = 1 << 20;
    pa->b11 = (u32 *)malloc(pa->cap11 * sizeof(u32));
    pa->b12 = (u32 *)malloc(pa->cap12 * sizeof(u32));
    pa->c11 = pa->c12 = 0;
    const u32 dw11 = dW_mod[11], ds11 = ds0_11, dw12 = dW_mod[12], ds12 = ds0_12;
    for (u64 w = lo; w < hi; w++) {
        u32 x = (u32)w, sx = s0(x);
        if ((s0(x + dw11) - sx) == ds11) {
            if (pa->c11 == pa->cap11) { pa->cap11 *= 2; pa->b11 = (u32 *)realloc(pa->b11, pa->cap11 * sizeof(u32)); }
            pa->b11[pa->c11++] = x;
        }
        if ((s0(x + dw12) - sx) == ds12) {
            if (pa->c12 == pa->cap12) { pa->cap12 *= 2; pa->b12 = (u32 *)realloc(pa->b12, pa->cap12 * sizeof(u32)); }
            pa->b12[pa->c12++] = x;
        }
    }
    return NULL;
}
static void build_F11_F12(int nt) {
    double t0 = now_sec();
    pthread_t th[16]; PreArg pa[16];
    for (int t = 0; t < nt; t++) { pa[t].tid = t; pa[t].nt = nt; pthread_create(&th[t], NULL, pre_thr, &pa[t]); }
    for (int t = 0; t < nt; t++) { pthread_join(th[t], NULL); g_nF11 += pa[t].c11; g_nF12 += pa[t].c12; }
    g_F11 = (u32 *)malloc(g_nF11 * sizeof(u32)); g_F12 = (u32 *)malloc(g_nF12 * sizeof(u32));
    u64 p11 = 0, p12 = 0;
    for (int t = 0; t < nt; t++) {
        memcpy(g_F11 + p11, pa[t].b11, pa[t].c11 * sizeof(u32)); p11 += pa[t].c11; free(pa[t].b11);
        memcpy(g_F12 + p12, pa[t].b12, pa[t].c12 * sizeof(u32)); p12 += pa[t].c12; free(pa[t].b12);
    }
    printf("[PRE] Built exact |F11|=%llu, |F12|=%llu in %.2fs\n",
           (unsigned long long)g_nF11, (unsigned long long)g_nF12, now_sec() - t0);
}

/* ==================== Valid E11 Sibling Record ==================== */
typedef struct {
    u32 e12, e11, a8, a7, c6, g9, g10, w11, req_b30;
    u64 exact_T_vstar;   /* exact |T(v*)| at champion v*=0x0fd4b117 (or theta*=g9*+v*) */
    double t_line4;      /* exact uniform |T_line(k=4)| around anchor */
    double t_line5;      /* exact uniform gross |T_line(k=5)| around anchor */
    int diff, hw31;
} Sibling;

static int cmp_sib_t5(const void *a, const void *b) {
    double x = ((const Sibling *)a)->t_line5, y = ((const Sibling *)b)->t_line5;
    return (y > x) - (y < x);
}
static int cmp_u32(const void *a, const void *b) {
    u32 x = *(const u32 *)a, y = *(const u32 *)b;
    return (x > y) - (x < y);
}

static const u32 MASK4 = (1u<<14)|(1u<<15)|(1u<<21)|(1u<<24);
static const u32 MASK5 = (1u<<5)|(1u<<14)|(1u<<15)|(1u<<21)|(1u<<24);
static const u32 V_ANC = 0x0fd4f117u;
static const u32 V_TOP = 0x0fd4b117u;

static u32 g_dvs[243];
static int g_ndv = 0;
static double g_sl4[243], g_sl5[243];

static void init_dv_table(void) {
    const int bits5[5] = {5, 14, 15, 21, 24};
    for (int m = 0; m < 243; m++) {
        int t = m; u32 dv = 0;
        for (int j = 0; j < 5; j++) {
            int d = (t % 3) - 1; t /= 3;
            if (d == 1) dv += (1u << bits5[j]);
            else if (d == -1) dv -= (1u << bits5[j]);
        }
        int dup = 0;
        for (int i = 0; i < g_ndv; i++) if (g_dvs[i] == dv) { dup = 1; break; }
        if (!dup) {
            g_dvs[g_ndv] = dv;
            g_sl4[g_ndv] = (double)count_same_line_unif(dv, MASK4) / 4294967296.0;
            g_sl5[g_ndv] = (double)count_same_line_unif(dv, MASK5) / 4294967296.0;
            g_ndv++;
        }
    }
}

/* Compute exact |T_line(k=4)| and gross |T_line(k=5)| for a sibling at target anchor v_anc_s */
static void eval_sibling_tline(Sibling *s, u32 v_anc_s, u32 v_top_s) {
    s->exact_T_vstar = exact_T_split_dp(s->a8, s->a7, s->e12, s->e11, s->c6, s->g10, v_top_s, s->req_b30);
    double sum4 = 0.0, sum5 = 0.0;
    for (int i = 0; i < g_ndv; i++) {
        u32 v = v_anc_s + g_dvs[i];
        /* Quick 32-step bit-DP check: skip v if |v & b30| == 0! */
        u32 dp = 1u; /* bitmask of reachable (cc, bv) in {0..3} */
        for (int b = 0; b < 32 && dp; b++) {
            int a8b=(s->a8>>b)&1, a7b=(s->a7>>b)&1, e12b=(s->e12>>b)&1, e11b=(s->e11>>b)&1;
            int c6b=(s->c6>>b)&1, vb=(v>>b)&1;
            u32 ndp = 0;
            for (int st = 0; st < 4; st++) if ((dp >> st) & 1u) {
                int cc = st >> 1, bv = st & 1;
                for (int a2b = 0; a2b < 2; a2b++) {
                    int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
                    if (b == 30 && (u32)e10b != s->req_b30) continue;
                    int mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b);
                    int chb = e12b ? e11b : e10b;
                    int diff = mb - chb - bv;
                    if ((diff & 1) != vb) continue;
                    ndp |= (1u << ((ncc << 1) | (diff < 0 ? 1 : 0)));
                }
            }
            dp = ndp;
        }
        if (!dp) continue;
        u64 tv = exact_T_split_dp(s->a8, s->a7, s->e12, s->e11, s->c6, s->g10, v, s->req_b30);
        if (tv) {
            sum4 += (double)tv * g_sl4[i];
            sum5 += (double)tv * g_sl5[i];
        }
    }
    s->t_line4 = sum4;
    s->t_line5 = sum5;
}

typedef struct { int tid, nt, n_sib; Sibling *sibs; u32 theta_anc, theta_top; } EvalArg;
static void *eval_sibs_thr(void *arg) {
    EvalArg *ea = (EvalArg *)arg;
    for (int i = ea->tid; i < ea->n_sib; i += ea->nt) {
        u32 v_anc_s = ea->theta_anc - ea->sibs[i].g9;
        u32 v_top_s = ea->theta_top - ea->sibs[i].g9;
        eval_sibling_tline(&ea->sibs[i], v_anc_s, v_top_s);
    }
    return NULL;
}

int main(void) {
    double t0 = now_sec();
    init_v2();
    init_f10_lut();
    init_dv_table();
    build_F11_F12(8);

    /* Champion base (E17..E13) and champion E12 */
    const u32 E17 = 0xa87dbd19u, E16 = 0xbc4a3994u, E15 = 0xff00d825u, E14 = 0x1e3b4ffdu, E13 = 0x2c210e77u;
    const u32 E12_CH = 0x91df32a8u;
    u32 A0[22], E0[22];
    for (int i = 14; i < 22; i++) A0[i] = Av0[i];
    for (int i = 18; i < 22; i++) E0[i] = Ev0[i];
    E0[17]=E17; E0[16]=E16; E0[15]=E15; E0[14]=E14; E0[13]=E13;
    for (int idx = 17; idx >= 13; idx--) {
        A0[idx-4] = E0[idx] - A0[idx] + S0(A0[idx-1]) + MJ(A0[idx-1], A0[idx-2], A0[idx-3]);
    }
    /* A0[13..9] are fixed for this (E17..E13) base! */

    /* ==================== PART 1: EXACT MULTI-E11 CENSUS ON CHAMPION (E17..E12) ==================== */
    printf("\n================ PART 1: EXACT MULTI-E11 CENSUS ON CHAMPION (E17..E12) ================\n");
    u32 e12 = E12_CH, e12_1 = e12 + dE_mod[12];
    u32 a8 = e12 - A0[12] + S0(A0[11]) + MJ(A0[11], A0[10], A0[9]);
    u32 g9 = E13 - 2u*A0[9] + S0(a8) - S1(e12) - K[9];
    u32 w11_base = E15 - A0[11] - S1(E14) - CH(E14, E13, e12) - K[11];
    u32 e13_1 = E13 + dE_mod[13], e14_1 = E14 + dE_mod[14];
    u32 d10_fixed = (e14_1 - S1(e13_1)) - (E14 - S1(E13));
    u32 req_dCH10 = d10_fixed - dW_mod[10];

    Sibling *sib1 = (Sibling *)malloc(g_nF11 * sizeof(Sibling));
    int n_sib1 = 0;
    for (u64 i = 0; i < g_nF11; i++) {
        u32 w11 = g_F11[i];
        u32 e11 = w11_base - w11;
        /* Check dW10 == 0xC0000000 */
        u32 dch10 = CH(e13_1, e12_1, e11) - CH(E13, e12, e11);
        if (dch10 != req_dCH10) continue;
        u32 a7 = e11 - A0[11] + S0(A0[10]) + MJ(A0[10], A0[9], a8);
        u32 c6 = A0[10] - S0(A0[9]) - MJ(A0[9], a8, a7);
        u32 g10 = E14 - A0[10] - c6 - S1(E13) - CH(E13, e12, e11) - K[10];
        Sibling *s = &sib1[n_sib1++];
        s->e12 = e12; s->e11 = e11; s->a8 = a8; s->a7 = a7; s->c6 = c6; s->g9 = g9; s->g10 = g10;
        s->w11 = w11; s->req_b30 = (e11 >> 30) & 1u;
        s->diff = __builtin_popcount((a8 ^ a7) ^ (~e12));
        s->hw31 = __builtin_popcount(c6 & 0x7FFFFFFFu);
    }
    printf("Exact valid E11 siblings on champion (E17..E12): %d (out of |F11|=%llu)\n",
           n_sib1, (unsigned long long)g_nF11);

    /* Evaluate exact |T(v*)|, |T_line(k=4)|, |T_line(k=5)| for ALL valid E11 siblings in parallel! */
    double t1 = now_sec();
    pthread_t th[8]; EvalArg ea[8];
    u32 theta_anc = g9 + V_ANC, theta_top = g9 + V_TOP;
    for (int t = 0; t < 8; t++) {
        ea[t] = (EvalArg){t, 8, n_sib1, sib1, theta_anc, theta_top};
        pthread_create(&th[t], NULL, eval_sibs_thr, &ea[t]);
    }
    for (int t = 0; t < 8; t++) pthread_join(th[t], NULL);
    qsort(sib1, (size_t)n_sib1, sizeof(Sibling), cmp_sib_t5);

    /* Self-test champion entry! */
    int found_ch = 0;
    for (int i = 0; i < n_sib1; i++) {
        if (sib1[i].e11 == 0x2862ed10u) {
            found_ch = 1;
            if (sib1[i].exact_T_vstar != 1504512ULL || (u64)llround(sib1[i].t_line4) != 7097140ULL || (u64)llround(sib1[i].t_line5) != 9506140ULL) {
                fprintf(stderr, "FATAL self-test mismatch: v*=%llu t4=%.1f t5=%.1f\n",
                        (unsigned long long)sib1[i].exact_T_vstar, sib1[i].t_line4, sib1[i].t_line5);
                exit(1);
            }
        }
    }
    if (!found_ch) { fprintf(stderr, "FATAL: champion E11 missing!\n"); exit(1); }
    printf("[SELF-TEST PASS] Champion E11=0x2862ed10 verified: |T(v*)|=1,504,512 | k4=7,097,140 | k5=9,506,140 (eval %.2fs)\n",
           now_sec() - t1);

    u64 sum_vstar = 0; double sum_t4 = 0.0, sum_t5 = 0.0;
    int nz_vstar = 0, nz_t4 = 0, nz_t5 = 0;
    for (int i = 0; i < n_sib1; i++) {
        if (sib1[i].exact_T_vstar > 0) { sum_vstar += sib1[i].exact_T_vstar; nz_vstar++; }
        if (sib1[i].t_line4 > 0.5) { sum_t4 += sib1[i].t_line4; nz_t4++; }
        if (sib1[i].t_line5 > 0.5) { sum_t5 += sib1[i].t_line5; nz_t5++; }
    }
    printf("AGGREGATE across ALL %d valid E11 siblings (100%% shared Stage-1 & inF9!):\n", n_sib1);
    printf("  Single-bucket v*=0x0fd4b117 : sum |T| = %12llu (%d nonzero, %.2fx = +%.2fb vs single E11!)\n",
           (unsigned long long)sum_vstar, nz_vstar, (double)sum_vstar / 1504512.0, log2((double)sum_vstar / 1504512.0));
    printf("  k=4 (16-slot) cache line    : sum |T| = %12.0f (%d nonzero, %.2fx = +%.2fb vs single E11 k=4!)\n",
           sum_t4, nz_t4, sum_t4 / 7097140.0, log2(sum_t4 / 7097140.0));
    printf("  k=5 (32-slot) cache line    : sum |T| = %12.0f (%d nonzero, %.2fx = +%.2fb vs single E11 k=5!)\n",
           sum_t5, nz_t5, sum_t5 / 9506140.0, log2(sum_t5 / 9506140.0));

    printf("\nTOP-25 valid E11 siblings (sorted by k=5 cache-line mass):\n");
    for (int i = 0; i < n_sib1 && i < 25; i++) {
        Sibling *s = &sib1[i];
        printf("  #%2d E11=%08x W11=%08x g10=%08x (dg10=%08x) c6=%08x d=%2d hw=%2d | v*=%8llu | k4=%9.0f | k5=%9.0f\n",
               i+1, s->e11, s->w11, s->g10, s->g10 ^ 0x7cc1cc2bu, s->c6, s->diff, s->hw31,
               (unsigned long long)s->exact_T_vstar, s->t_line4, s->t_line5);
    }

    /* Check EXACT gamma10 collisions & XOR bit-spread among nonzero k=5 siblings! */
    printf("\n--- EXACT gamma10 CLUSTERING (Stage-2 FREE sharing!) ---\n");
    /* Group by exact g10 */
    typedef struct { u32 g10; int cnt; u64 sum_v; double sum_t4, sum_t5; } G10Grp;
    G10Grp *grps = (G10Grp *)calloc((size_t)n_sib1, sizeof(G10Grp));
    int n_grp = 0;
    for (int i = 0; i < n_sib1; i++) {
        if (sib1[i].t_line5 < 0.5) continue;
        int found = -1;
        for (int j = 0; j < n_grp; j++) if (grps[j].g10 == sib1[i].g10) { found = j; break; }
        if (found < 0) { found = n_grp++; grps[found].g10 = sib1[i].g10; }
        grps[found].cnt++;
        grps[found].sum_v += sib1[i].exact_T_vstar;
        grps[found].sum_t4 += sib1[i].t_line4;
        grps[found].sum_t5 += sib1[i].t_line5;
    }
    printf("Distinct gamma10 values among %d nonzero k=5 siblings: %d\n", nz_t5, n_grp);
    /* Sort groups by sum_t5 desc */
    for (int i = 0; i < n_grp; i++) for (int j = i+1; j < n_grp; j++)
        if (grps[j].sum_t5 > grps[i].sum_t5) { G10Grp tmp = grps[i]; grps[i] = grps[j]; grps[j] = tmp; }
    for (int i = 0; i < n_grp && i < 15; i++) {
        printf("  g10=%08x (dg10_ch=%08x) | cnt=%3d E11s | sum_v*=%9llu | sum_k4=%10.0f | sum_k5=%10.0f (%.2fx single)\n",
               grps[i].g10, grps[i].g10 ^ 0x7cc1cc2bu, grps[i].cnt,
               (unsigned long long)grps[i].sum_v, grps[i].sum_t4, grps[i].sum_t5, grps[i].sum_t5 / 9506140.0);
    }

    /* Check Pareto curve for M distinct g10 groups with Stage-1 = 1.00 read + Stage-2 = M * 0.18 reads (NO Stage-2 packing yet!) */
    printf("\n--- PARETO CURVE: M distinct g10 groups (Stage-1=1.00 line, Stage-2=M*0.18 lines, NO Stage-2 packing) ---\n");
    double cum_t5 = 0.0; u64 cum_v = 0;
    const double P_1ROOT = 0.63367278;
    for (int m = 1; m <= n_grp; m++) {
        cum_t5 += grps[m-1].sum_t5;
        cum_v  += grps[m-1].sum_v;
        if (m <= 12 || m == 16 || m == 24 || m == 32 || m == 64 || m == 128 || m == n_grp) {
            double reads_est = 1.0 + (double)m * 0.180; /* Perm32-Hybrid baseline: 1.00 + 0.18 = 1.18 reads */
            double eff_ratio = (cum_t5 / 9506140.0) / (reads_est / 1.180);
            double gain_bits = log2(eff_ratio);
            double reads_vstar = 1.0 + (double)m * 0.01587; /* Single-v* CSR: only 0.01587 Stage-2 reads per g10! */
            double vstar_gain = log2(((double)cum_v / 1504512.0) / (reads_vstar / 1.01587));
            printf("  M=%3d g10s | k5_1r=%11.0f (%.2fx) | reads=%.2f -> NET=%.2fx (%+.2fb -> ~2^%.2f sc!) | v*=%10llu (%+.2fb)\n",
                   m, cum_t5 * P_1ROOT, cum_t5 / 9506140.0, reads_est, eff_ratio, gain_bits, 92.85 - gain_bits,
                   (unsigned long long)cum_v, vstar_gain);
        }
    }

    /* Check BEST 5-bit Stage-2 cache-line mask for gamma10 clustering! */
    printf("\n--- STAGE-2 BIT-PERMUTED PACKING CHECK (greedy best 5 bits for g10 around top g10=%08x) ---\n", grps[0].g10);
    /* Bit frequency of (grps[i].g10 - grps[0].g10) or XOR weighted by sum_t5 */
    double bit_w[32] = {0};
    for (int i = 1; i < n_grp; i++) {
        u32 x = grps[i].g10 ^ grps[0].g10;
        for (int b = 0; b < 32; b++) if ((x >> b) & 1u) bit_w[b] += grps[i].sum_t5;
    }
    /* Find top 5 bits by greedy subset sum of exact same-line g10 (Stage-2 bit-perm!) */
    u32 b2mask = 0;
    for (int step = 0; step < 5; step++) {
        int best_b = -1; double best_val = -1.0;
        for (int b = 0; b < 32; b++) {
            if ((b2mask >> b) & 1u) continue;
            u32 tm = b2mask | (1u << b);
            double val = 0.0;
            for (int i = 0; i < n_grp; i++) {
                u32 dv = grps[i].g10 - grps[0].g10;
                double sl = (double)count_same_line_unif(dv, tm) / 4294967296.0;
                val += grps[i].sum_t5 * sl;
            }
            if (val > best_val) { best_val = val; best_b = b; }
        }
        b2mask |= (1u << best_b);
        printf("  Stage-2 +bit %2d (mask=%08x): 1-Stage2-line effective k5_gross = %11.0f (%.2fx = +%.2fb FREE Stage-2!)\n",
               best_b, b2mask, best_val, best_val / 9506140.0, log2(best_val / 9506140.0));
    }

    /* ==================== PART 2: MULTI-(E12, E11) ON CHAMPION (E17..E13) BASE ==================== */
    printf("\n================ PART 2: ALL VALID (E12, E11) ON CHAMPION (E17..E13) BASE ================\n");
    /* Find all valid E12 for this (E17..E13) base */
    u32 w12_base = E16 - A0[12] - S1(E15) - CH(E15, E14, E13) - K[12];
    u32 valid_e12[4096]; int n_e12 = 0;
    for (u64 i = 0; i < g_nF12; i++) {
        u32 e = w12_base - g_F12[i];
        if ((e >> 30) & 1u) continue;
        if ((S1(e + 0x40000000u) - S1(e)) != req_dS1_12) continue;
        /* Verify dW11 == dW_mod[11] */
        u32 dw11 = (E15 + dE_mod[15] - S1(E14 + dE_mod[14]) - CH(E14 + dE_mod[14], E13 + dE_mod[13], e + 0x40000000u))
                 - (E15 - S1(E14) - CH(E14, E13, e));
        if (dw11 != dW_mod[11]) continue;
        if (n_e12 < 4096) valid_e12[n_e12++] = e;
    }
    printf("Valid E12 values on champion (E17..E13) base: %d\n", n_e12);
    /* Count total valid (E12, E11) pairs and check how many have g9+v near theta_anc! */
    int tot_pairs = 0, near_pairs = 0;
    Sibling *sib2 = (Sibling *)malloc(200000 * sizeof(Sibling));
    int n_sib2 = 0;
    for (int ie = 0; ie < n_e12; ie++) {
        u32 ce12 = valid_e12[ie], ce12_1 = ce12 + 0x40000000u;
        u32 ca8 = ce12 - A0[12] + S0(A0[11]) + MJ(A0[11], A0[10], A0[9]);
        u32 cg9 = E13 - 2u*A0[9] + S0(ca8) - S1(ce12) - K[9];
        u32 cw11_base = E15 - A0[11] - S1(E14) - CH(E14, E13, ce12) - K[11];
        for (u64 i = 0; i < g_nF11; i++) {
            u32 w11 = g_F11[i];
            u32 ce11 = cw11_base - w11;
            if ((CH(e13_1, ce12_1, ce11) - CH(E13, ce12, ce11)) != req_dCH10) continue;
            tot_pairs++;
            /* Quick 16-sample check: can this (ce12, ce11) hit theta_anc + Span(MASK5)? */
            u32 ca7 = ce11 - A0[11] + S0(A0[10]) + MJ(A0[10], A0[9], ca8);
            u32 cc6 = A0[10] - S0(A0[9]) - MJ(A0[9], ca8, ca7);
            if (ce12 == E12_CH) continue; /* already counted in Part 1 */
            u32 rb = (ce11 >> 30) & 1u;
            int hit = 0;
            /* Fast check on v_need_anc + 0 and top 3 dvs? No, check bit-DP for v_need_anc masked by ~MASK5!
               Even cleaner: check 1024 pseudo-random a2s to see if cg9 + v lands in same blk5 as theta_anc! */
            u32 blk_anc = theta_anc & ~MASK5;
            u32 x = 0x12345678u ^ ce12 ^ (ce11 * 2654435761u);
            for (int k = 0; k < 512; k++) {
                x = x * 1664525u + 1013904223u;
                u32 e10 = x + cc6;
                if (((e10 >> 30) & 1u) != rb) continue;
                u32 tv = MJ(ca8, ca7, x) - CH(ce12, ce11, e10);
                if (((cg9 + tv) & ~MASK5) == blk_anc) { hit = 1; break; }
            }
            if (hit && n_sib2 < 200000) {
                near_pairs++;
                Sibling *s = &sib2[n_sib2++];
                s->e12 = ce12; s->e11 = ce11; s->a8 = ca8; s->a7 = ca7; s->c6 = cc6; s->g9 = cg9;
                s->g10 = E14 - A0[10] - cc6 - S1(E13) - CH(E13, ce12, ce11) - K[10];
                s->w11 = w11; s->req_b30 = rb;
                s->diff = __builtin_popcount((ca8 ^ ca7) ^ (~ce12));
                s->hw31 = __builtin_popcount(cc6 & 0x7FFFFFFFu);
            }
        }
    }
    printf("Total valid (E12, E11) pairs on champion base: %d | non-champ-E12 hitting same blk5: %d\n",
           tot_pairs, near_pairs);
    if (n_sib2 > 0) {
        for (int t = 0; t < 8; t++) {
            ea[t] = (EvalArg){t, 8, n_sib2, sib2, theta_anc, theta_top};
            pthread_create(&th[t], NULL, eval_sibs_thr, &ea[t]);
        }
        for (int t = 0; t < 8; t++) pthread_join(th[t], NULL);
        double add_t5 = 0.0; u64 add_v = 0;
        for (int i = 0; i < n_sib2; i++) { add_t5 += sib2[i].t_line5; add_v += sib2[i].exact_T_vstar; }
        printf("Extra mass from OTHER E12s in exact same theta_anc blk5: +%.0f (k5), +%llu (v*)\n",
               add_t5, (unsigned long long)add_v);
    }

    (void)cmp_u32; (void)bit_w;
    free(sib1); free(sib2); free(grps); free(g_F11); free(g_F12);
    printf("\n[17a] Total runtime: %.2fs\n", now_sec() - t0);
    return 0;
}
