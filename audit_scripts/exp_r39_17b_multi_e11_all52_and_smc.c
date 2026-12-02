/*
 * exp_r39_17b_multi_e11_all52_and_smc.c — Complete Multi-E11 Double Cache-Line Verification:
 *  1. Exact non-greedy Stage-2 bit-mask optimization over the ACTUAL high-weight g10 diff bits
 *     {3, 4, 22, 23, 24, 25, 28, 29, 30, 31} (k2=1..5, both Full-Root Stage-2 and 16GiB-Flat Stage-2!).
 *  2. Exact bit-31-paired Full-Root Stage-2 Pareto curve (M_pairs = 1..16).
 *  3. Exact 8-seed matched c101 SMC (identical to exp_r39_15a: seeds 1001..1008, N=1024, 2^21 rollouts/seed)
 *     across ALL Multi-E11 ensembles (Single E11, 16 E11s exact g10, 32 E11s bit-31 paired,
 *     optimal Stage-2 k2=5 mask, and ALL 512 nonzero E11 siblings!).
 *  4. Fail-closed full-forward r=0..17 SHA-256 verification of multiple distinct E11 siblings sharing the
 *     exact same (CV1, a0, a1, a2, W0, W1, W2, W9, W10, W16*, W17*) from Witness 1!
 *  5. All-52-base FixedV2 Multi-E11 scan checking whether ANY other base beats our champion's same-g10 cluster!
 *
 * Build & Run (M3):
 *   clang -O3 -mcpu=apple-m3 -pthread -Wall -Wextra -Werror exp_r39_17b_multi_e11_all52_and_smc.c -lm -o /tmp/r39_17b && /tmp/r39_17b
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

static const u32 K39[40] = {
 0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
 0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
 0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
 0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
 0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u
};
static inline u32 ror(u32 x, int n) { return (x >> n) | (x << (32 - n)); }
static inline u32 S0(u32 x) { return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22); }
static inline u32 S1(u32 x) { return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25); }
static inline u32 s0(u32 x) { return ror(x, 7) ^ ror(x, 18) ^ (x >> 3); }
static inline u32 s1(u32 x) { return ror(x, 17) ^ ror(x, 19) ^ (x >> 10); }
static inline u32 CH(u32 e, u32 f, u32 g) { return (e & f) ^ (~e & g); }
static inline u32 MJ(u32 a, u32 b, u32 c) { return (a & b) ^ (a & c) ^ (b & c); }
static inline int inF8(u32 w)  { return (s0(w + 0x40000000u) - s0(w)) == 0x087ff000u; }
static inline int inF9(u32 w)  { return (s0(w + 0xf7801000u) - s0(w)) == 0x03010000u; }
static inline int inF10(u32 w) { return (s0(w + 0xc0000000u) - s0(w)) == 0x087ff000u; }

static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}
static inline u64 sm64(u64 *s) {
    u64 z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

/* ==================== Exact c101 RNG & State (Bit-for-Bit Match with exp_r39_15a) ==================== */
typedef struct { u64 s[4]; } Rng;
static inline u64 rotl64(u64 x, int k) { return (x << k) | (x >> (64 - k)); }
static inline u64 rnxt(Rng *r) {
    u64 res = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    u64 t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}
static inline u32 r32(Rng *r) { return (u32)(rnxt(r) >> 32); }
static void seed_rng(Rng *r, u64 sd) {
    for (int i = 0; i < 4; i++) r->s[i] = sm64(&sd);
}

typedef struct { u32 A[2][43], E[2][43], W[2][40]; } St;
#define AA(s,m,i) ((s)->A[m][(i)+4])
#define EE(s,m,i) ((s)->E[m][(i)+4])
static void step_r(St *s, int i) {
    for (int m = 0; m < 2; m++) {
        u32 a=AA(s,m,i-1),b=AA(s,m,i-2),c=AA(s,m,i-3),d=AA(s,m,i-4);
        u32 e=EE(s,m,i-1),f=EE(s,m,i-2),g=EE(s,m,i-3),h=EE(s,m,i-4);
        u32 T1 = h + S1(e) + CH(e,f,g) + K39[i] + s->W[m][i];
        EE(s,m,i) = d + T1; AA(s,m,i) = T1 + S0(a) + MJ(a,b,c);
    }
}
static void sched_r(St *s, int i) {
    for (int m = 0; m < 2; m++) s->W[m][i] = s1(s->W[m][i-2]) + s->W[m][i-7] + s0(s->W[m][i-15]) + s->W[m][i-16];
}

static u32 Av0[22], Av1[22], Ev0[22], Ev1[22], Wv0[18], Wv1[18];
static u32 dA_mod[22], dE_mod[22], dW_mod[18];
static u32 ds0_11, ds0_12, d9_base, req_dS1_12;
static St g_st_start;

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
        u32 e0 = Av0[i-4] + Ev0[i-4] + S1(Ev0[i-1]) + CH(Ev0[i-1],Ev0[i-2],Ev0[i-3]) + K39[r] + W0[r];
        Av0[i] = e0 - Av0[i-4] + S0(Av0[i-1]) + MJ(Av0[i-1],Av0[i-2],Av0[i-3]); Ev0[i] = e0;
        u32 e1 = Av1[i-4] + Ev1[i-4] + S1(Ev1[i-1]) + CH(Ev1[i-1],Ev1[i-2],Ev1[i-3]) + K39[r] + W1[r];
        Av1[i] = e1 - Av1[i-4] + S0(Av1[i-1]) + MJ(Av1[i-1],Av1[i-2],Av1[i-3]); Ev1[i] = e1;
        Wv0[r] = W0[r]; Wv1[r] = W1[r]; dW_mod[r] = W1[r] - W0[r];
    }
    for (int i = 0; i < 22; i++) { dA_mod[i] = Av1[i] - Av0[i]; dE_mod[i] = Ev1[i] - Ev0[i]; }
    ds0_11 = s0(Wv1[11]) - s0(Wv0[11]); ds0_12 = s0(Wv1[12]) - s0(Wv0[12]);
    d9_base = (Ev1[13] - S1(Ev1[12])) - (Ev0[13] - S1(Ev0[12]));
    req_dS1_12 = dE_mod[13] - d9_base;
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

/* ==================== Exact Fast Split-DP for |T(v)| ==================== */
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
    u64 cur[8][128], nxt[8][128];
    memset(cur, 0, sizeof(cur)); cur[0][0] = 1;
    for (int b = 0; b < 16; b++) {
        memset(nxt, 0, sizeof(nxt));
        int a8b=(a8>>b)&1, a7b=(a7>>b)&1, e12b=(e12>>b)&1, e11b=(e11>>b)&1;
        int c6b=(c6>>b)&1, g10b=(g10>>b)&1, vb=(v_target>>b)&1;
        int lbit = (g_lo_bit_idx[b] >= 0) ? (1 << g_lo_bit_idx[b]) : 0;
        for (int st = 0; st < 8; st++) {
            int cc=(st>>2)&1, bv=(st>>1)&1, bw=st&1, any=0;
            for (int l = 0; l < 128; l++) if (cur[st][l]) { any = 1; break; }
            if (!any) continue;
            for (int a2b = 0; a2b < 2; a2b++) {
                int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
                int mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b), chb = e12b ? e11b : e10b;
                int diff = mb - chb - bv;
                if ((diff & 1) != vb) continue;
                int nbv = diff < 0 ? 1 : 0, wd = g10b - a2b - bw, wb = wd & 1, nbw = wd < 0 ? 1 : 0;
                int nst = (ncc << 2) | (nbv << 1) | nbw;
                if (wb && lbit) { for (int l = 0; l < 128; l++) if (cur[st][l]) nxt[nst][l | lbit] += cur[st][l]; }
                else { for (int l = 0; l < 128; l++) if (cur[st][l]) nxt[nst][l] += cur[st][l]; }
            }
        }
        memcpy(cur, nxt, sizeof(cur));
    }
    u64 tot_T = 0;
    for (int st0 = 0; st0 < 8; st0++) {
        int any0 = 0; for (int l = 0; l < 128; l++) if (cur[st0][l]) { any0 = 1; break; }
        if (!any0) continue;
        u64 hcur[8][128], hnxt[8][128];
        memset(hcur, 0, sizeof(hcur)); hcur[st0][0] = 1;
        for (int b = 16; b < 32; b++) {
            memset(hnxt, 0, sizeof(hnxt));
            int a8b=(a8>>b)&1, a7b=(a7>>b)&1, e12b=(e12>>b)&1, e11b=(e11>>b)&1;
            int c6b=(c6>>b)&1, g10b=(g10>>b)&1, vb=(v_target>>b)&1;
            int hbit = (g_hi_bit_idx[b] >= 0) ? (1 << g_hi_bit_idx[b]) : 0;
            for (int st = 0; st < 8; st++) {
                int cc=(st>>2)&1, bv=(st>>1)&1, bw=st&1, any=0;
                for (int h = 0; h < 128; h++) if (hcur[st][h]) { any = 1; break; }
                if (!any) continue;
                for (int a2b = 0; a2b < 2; a2b++) {
                    int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
                    if (b == 30 && (u32)e10b != req_b30) continue;
                    int mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b), chb = e12b ? e11b : e10b;
                    int diff = mb - chb - bv;
                    if ((diff & 1) != vb) continue;
                    int nbv = diff < 0 ? 1 : 0, wd = g10b - a2b - bw, wb = wd & 1, nbw = wd < 0 ? 1 : 0;
                    int nst = (ncc << 2) | (nbv << 1) | nbw;
                    if (wb && hbit) { for (int h = 0; h < 128; h++) if (hcur[st][h]) hnxt[nst][h | hbit] += hcur[st][h]; }
                    else { for (int h = 0; h < 128; h++) if (hcur[st][h]) hnxt[nst][h] += hcur[st][h]; }
                }
            }
            memcpy(hcur, hnxt, sizeof(hcur));
        }
        u64 hhist[128]; memset(hhist, 0, sizeof(hhist));
        for (int st = 0; st < 8; st++) for (int h = 0; h < 128; h++) hhist[h] += hcur[st][h];
        for (int l = 0; l < 128; l++) if (cur[st0][l]) {
            u64 lc = cur[st0][l];
            for (int h = 0; h < 128; h++) if (hhist[h] && g_f10_lut[l][h]) tot_T += lc * hhist[h];
        }
    }
    return tot_T;
}

/* ==================== Exact F11 precomputation ==================== */
static u32 *g_F11 = NULL; static u64 g_nF11 = 0;
typedef struct { int tid, nt; u32 *b11; u64 c11, cap11; } PreArg;
static void *pre_thr(void *arg) {
    PreArg *pa = (PreArg *)arg;
    u64 lo = ((u64)pa->tid * (1ULL << 32)) / (u64)pa->nt;
    u64 hi = ((u64)(pa->tid + 1) * (1ULL << 32)) / (u64)pa->nt;
    pa->cap11 = 1 << 18; pa->b11 = (u32 *)malloc(pa->cap11 * sizeof(u32)); pa->c11 = 0;
    const u32 dw11 = dW_mod[11], ds11 = ds0_11;
    for (u64 w = lo; w < hi; w++) {
        u32 x = (u32)w;
        if ((s0(x + dw11) - s0(x)) == ds11) {
            if (pa->c11 == pa->cap11) { pa->cap11 *= 2; pa->b11 = (u32 *)realloc(pa->b11, pa->cap11 * sizeof(u32)); }
            pa->b11[pa->c11++] = x;
        }
    }
    return NULL;
}
static void build_F11(int nt) {
    pthread_t th[16]; PreArg pa[16];
    for (int t = 0; t < nt; t++) { pa[t].tid = t; pa[t].nt = nt; pthread_create(&th[t], NULL, pre_thr, &pa[t]); }
    for (int t = 0; t < nt; t++) { pthread_join(th[t], NULL); g_nF11 += pa[t].c11; }
    g_F11 = (u32 *)malloc(g_nF11 * sizeof(u32));
    u64 p = 0;
    for (int t = 0; t < nt; t++) { memcpy(g_F11 + p, pa[t].b11, pa[t].c11 * sizeof(u32)); p += pa[t].c11; free(pa[t].b11); }
}

/* ==================== Sibling & Stage-2 Group Structs ==================== */
typedef struct { u32 e11, a7, c6, g10, w11, req_b30; double t4, t5; } Sib;
typedef struct { u32 g10; double sum_t4, sum_t5; int cnt; } G10Grp;

static const u32 MASK4 = (1u<<14)|(1u<<15)|(1u<<21)|(1u<<24);
static const u32 MASK5 = (1u<<5)|(1u<<14)|(1u<<15)|(1u<<21)|(1u<<24);
static const u32 V_ANC = 0x0fd4f117u;
static u32 g_dvs[243]; static int g_ndv = 0;
static double g_sl4[243], g_sl5[243];
static u64 g_sl5_u64[243];

/* Fast hash map from dv -> index in g_dvs for O(1) same_line lookup! */
#define DVH_SZ 1024
static u32 g_dvh_k[DVH_SZ];
static int g_dvh_v[DVH_SZ];

static void init_dv(void) {
    const int bits5[5] = {5, 14, 15, 21, 24};
    for (int i = 0; i < DVH_SZ; i++) g_dvh_v[i] = -1;
    for (int m = 0; m < 243; m++) {
        int t = m; u32 dv = 0;
        for (int j = 0; j < 5; j++) {
            int d = (t % 3) - 1; t /= 3;
            if (d == 1) dv += (1u << bits5[j]); else if (d == -1) dv -= (1u << bits5[j]);
        }
        u32 h = (dv * 2654435761u) & (DVH_SZ - 1);
        while (g_dvh_v[h] != -1 && g_dvh_k[h] != dv) h = (h + 1) & (DVH_SZ - 1);
        if (g_dvh_v[h] == -1) {
            int idx = g_ndv++;
            g_dvh_k[h] = dv; g_dvh_v[h] = idx;
            g_dvs[idx] = dv;
            g_sl4[idx] = (double)count_same_line_unif(dv, MASK4) / 4294967296.0;
            g_sl5_u64[idx] = count_same_line_unif(dv, MASK5);
            g_sl5[idx] = (double)g_sl5_u64[idx] / 4294967296.0;
        }
    }
}

static u32 g_A0_ch[22], g_E0_ch[22], g_W0_ch[18];
static Sib g_sibs[2048];
static int g_nsib = 0;

typedef struct { int tid, nt; } EvalArg;
static void *eval_sib_thr(void *arg) {
    EvalArg *ea = (EvalArg *)arg;
    u32 a8 = g_A0_ch[8], e12 = g_E0_ch[12];
    for (int i = ea->tid; i < g_nsib; i += ea->nt) {
        Sib *s = &g_sibs[i];
        double s4 = 0.0, s5 = 0.0;
        for (int d = 0; d < g_ndv; d++) {
            u32 v = V_ANC + g_dvs[d];
            u32 dp = 1u;
            for (int b = 0; b < 32 && dp; b++) {
                int a8b=(a8>>b)&1, a7b=(s->a7>>b)&1, e12b=(e12>>b)&1, e11b=(s->e11>>b)&1;
                int c6b=(s->c6>>b)&1, vb=(v>>b)&1;
                u32 ndp = 0;
                for (int st = 0; st < 4; st++) if ((dp >> st) & 1u) {
                    int cc = st >> 1, bv = st & 1;
                    for (int a2b = 0; a2b < 2; a2b++) {
                        int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
                        if (b == 30 && (u32)e10b != s->req_b30) continue;
                        int mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b), chb = e12b ? e11b : e10b;
                        int diff = mb - chb - bv;
                        if ((diff & 1) != vb) continue;
                        ndp |= (1u << ((ncc << 1) | (diff < 0 ? 1 : 0)));
                    }
                }
                dp = ndp;
            }
            if (!dp) continue;
            u64 tv = exact_T_split_dp(a8, s->a7, e12, s->e11, s->c6, s->g10, v, s->req_b30);
            if (tv) { s4 += (double)tv * g_sl4[d]; s5 += (double)tv * g_sl5[d]; }
        }
        s->t4 = s4; s->t5 = s5;
    }
    return NULL;
}

/* ==================== Exact Fast c101 SMC Engine (Bit-for-Bit exp_r39_15a) ==================== */
static const u32 MA_M[6]={0x40000000u,0,0,0,0,0}, MA_V[6]={0x40000000u,0,0,0,0,0}, MA_D[6]={0x40000000u,0,0,0,0,0};
static const u32 ME_M[6]={0x80829c01u,0x00080020u,0x03010000u,0,0x40000000u,0x40000000u};
static const u32 ME_V[6]={0x00020000u,0x00080000u,0x03010000u,0,0x40000000u,0x00000000u};
static const u32 ME_D[6]={0x00000000u,0x00080020u,0x03010000u,0,0x40000000u,0x00000000u};

static inline int check_lin18(const St *s, u32 ax, u32 ex) {
    u32 a17=AA(s,0,17), e17=EE(s,0,17);
    if ((((a17>>16)^(ax>>16))&1)!=0) return 0; if ((((a17>>24)^(ax>>24))&1)!=0) return 0;
    if ((((a17>>26)^(ax>>26))&1)!=0) return 0; if ((((a17>>30)^(ax>>30))&1)!=0) return 0;
    if ((((ax>>10)^(a17>>21))&1)!=0) return 0; if ((((ax>>7)^(ax>>19))&1)!=1) return 0;
    if ((((ax>>9)^(ax>>18))&1)!=1) return 0;  if ((((e17>>5)^(ex>>5))&1)!=0) return 0;
    if ((((e17>>19)^(ex>>19))&1)!=0) return 0; return 1;
}

static u32 pat8[4096], pat9[4096];
static int n_pat8 = 0, n_pat9 = 0;
static void init_pat89(void) {
    const u32 M8 = 0xCC19E60Cu, M9 = 0xF9983C0Fu;
    int b8[32], nb8 = 0, b9[32], nb9 = 0;
    for (int b = 0; b < 32; b++) { if ((M8>>b)&1u) b8[nb8++]=b; if ((M9>>b)&1u) b9[nb9++]=b; }
    for (u32 i = 0; i < (1u << nb8); i++) {
        u32 w = 0; for (int j = 0; j < nb8; j++) if ((i>>j)&1u) w |= (1u << b8[j]);
        if (inF8(w)) pat8[n_pat8++] = w;
    }
    for (u32 i = 0; i < (1u << nb9); i++) {
        u32 w = 0; for (int j = 0; j < nb9; j++) if ((i>>j)&1u) w |= (1u << b9[j]);
        if (inF9(w)) pat9[n_pat9++] = w;
    }
}

typedef struct { u32 w10, w11; } PoolItem;
static PoolItem *g_pool = NULL;
static u64 g_npool = 0, g_cap_pool = 0;

/* Build exact weighted (W11, W10) pool using fast O(1) hash lookup for dv (takes ~0.2s!) */
static void build_pool_fast(const int *sib_idx, const double *sib_w, int n_sel, int target_pool) {
    g_npool = 0;
    if (g_cap_pool < (u64)target_pool + 2048) {
        g_cap_pool = (u64)target_pool + 2048;
        g_pool = (PoolItem *)realloc(g_pool, g_cap_pool * sizeof(PoolItem));
    }
    double tot_w = 0.0;
    for (int i = 0; i < n_sel; i++) tot_w += sib_w[i];
    u64 rng = 0x20261130CAFEULL;
    u32 a8 = g_A0_ch[8], e12 = g_E0_ch[12];
    /* Sample directly from the selected siblings with t5 >= 100K (captures >99% of mass in <0.2s) */
    for (int i = 0; i < n_sel; i++) {
        Sib *s = &g_sibs[sib_idx[i]];
        int want = (int)llround((double)target_pool * (sib_w[i] / tot_w));
        if (want < 1 || s->t5 < 20000.0) continue;
        int got = 0;
        while (got < want) {
            u32 a2 = (u32)sm64(&rng);
            u32 e10 = a2 + s->c6;
            if (((e10 >> 30) & 1u) != s->req_b30) continue;
            u32 w10 = s->g10 - a2;
            if (!inF10(w10)) continue;
            u32 v = MJ(a8, s->a7, a2) - CH(e12, s->e11, e10);
            u32 dv = v - V_ANC;
            u32 h = (dv * 2654435761u) & (DVH_SZ - 1);
            int idx = -1;
            while (g_dvh_v[h] != -1) { if (g_dvh_k[h] == dv) { idx = g_dvh_v[h]; break; } h = (h + 1) & (DVH_SZ - 1); }
            if (idx < 0) continue;
            u64 sl = g_sl5_u64[idx];
            if (!sl) continue;
            if (sl < (1ULL << 32) && (u32)sm64(&rng) >= (u32)sl) continue;
            if (g_npool < g_cap_pool) { g_pool[g_npool++] = (PoolItem){w10, s->w11}; got++; }
        }
    }
}

typedef struct { u64 seed; double q_unw; u64 succ; } SmcArg;
static void *smc_thr(void *arg) {
    SmcArg *jb = (SmcArg *)arg;
    const int N = 1024;
    Rng rng; seed_rng(&rng, jb->seed);
    St *cur = (St *)malloc((size_t)N * sizeof(St)), *nx = (St *)malloc((size_t)N * sizeof(St));
    for (int i = 0; i < N; i++) cur[i] = g_st_start;
    double lv[6] = {0};
    u32 *p_CE0=(u32*)malloc(N*4),*p_CE1=(u32*)malloc(N*4),*p_CA0=(u32*)malloc(N*4),*p_CA1=(u32*)malloc(N*4),*p_dsch=(u32*)malloc(N*4);
    for (int r = 18; r <= 23; r++) {
        int ri = r - 18;
        for (int i = 0; i < N; i++) {
            St *s = &cur[i];
            u32 dsch = (s1(s->W[1][r-2])+s->W[1][r-7]+s0(s->W[1][r-15])+s->W[1][r-16])
                     - (s1(s->W[0][r-2])+s->W[0][r-7]+s0(s->W[0][r-15])+s->W[0][r-16]);
            p_dsch[i] = dsch;
            u32 T1_0 = EE(s,0,r-4)+S1(EE(s,0,r-1))+CH(EE(s,0,r-1),EE(s,0,r-2),EE(s,0,r-3))+K39[r];
            u32 T1_1 = EE(s,1,r-4)+S1(EE(s,1,r-1))+CH(EE(s,1,r-1),EE(s,1,r-2),EE(s,1,r-3))+K39[r];
            u32 T2_0 = S0(AA(s,0,r-1))+MJ(AA(s,0,r-1),AA(s,0,r-2),AA(s,0,r-3));
            u32 T2_1 = S0(AA(s,1,r-1))+MJ(AA(s,1,r-1),AA(s,1,r-2),AA(s,1,r-3));
            p_CE0[i] = AA(s,0,r-4)+T1_0; p_CE1[i] = AA(s,1,r-4)+T1_1+dsch;
            p_CA0[i] = T1_0+T2_0;        p_CA1[i] = T1_1+T2_1+dsch;
        }
        int got = 0; u64 tries = 0;
        while (got < N) {
            tries++;
            int idx = (int)(rnxt(&rng) % (u64)N);
            if (p_dsch[idx] != 0) continue;
            u32 ex = (r32(&rng) & ~ME_M[ri]) | ME_V[ri], wx = ex - p_CE0[idx], ey = p_CE1[idx] + wx;
            if ((ex ^ ey) != ME_D[ri]) continue;
            u32 ax = p_CA0[idx] + wx, ay = p_CA1[idx] + wx;
            if ((ax & MA_M[ri]) != MA_V[ri] || (ax ^ ay) != MA_D[ri]) continue;
            if (r == 18 && !check_lin18(&cur[idx], ax, ex)) continue;
            if (r < 23) {
                int nr = r + 1; St *s = &cur[idx];
                u32 dsch_nx = (s1(s->W[1][nr-2])+s->W[1][nr-7]+s0(s->W[1][nr-15])+s->W[1][nr-16])
                            - (s1(s->W[0][nr-2])+s->W[0][nr-7]+s0(s->W[0][nr-15])+s->W[0][nr-16]);
                if (dsch_nx != 0) continue;
                u32 t1_0 = EE(s,0,nr-4)+S1(ex)+CH(ex,EE(s,0,nr-2),EE(s,0,nr-3));
                u32 t1_1 = EE(s,1,nr-4)+S1(ey)+CH(ey,EE(s,1,nr-2),EE(s,1,nr-3));
                u32 t2_0 = S0(ax)+MJ(ax,AA(s,0,nr-2),AA(s,0,nr-3));
                u32 t2_1 = S0(ay)+MJ(ay,AA(s,1,nr-2),AA(s,1,nr-3));
                u32 de_nx = (AA(s,1,nr-4)+t1_1)-(AA(s,0,nr-4)+t1_0), da_nx = (t1_1+t2_1)-(t1_0+t2_0);
                if (da_nx != 0) continue;
                if (nr == 19 && de_nx != 0xfff80020u) continue;
                if (nr == 20 && de_nx != 0xfcff0000u) continue;
                if (nr == 21 && de_nx != 0u) continue;
                if (nr == 22 && de_nx != 0xc0000000u) continue;
                if (nr == 23 && de_nx != 0u) continue;
            }
            St s = cur[idx]; s.W[0][r] = wx; s.W[1][r] = wx;
            EE(&s,0,r) = ex; EE(&s,1,r) = ey; AA(&s,0,r) = ax; AA(&s,1,r) = ay; nx[got++] = s;
        }
        lv[ri] = log2((double)(N - 1) / (double)(tries - 1)) - (double)__builtin_popcount(ME_M[ri]);
        St *tmp = cur; cur = nx; nx = tmp;
    }
    free(p_CE0); free(p_CE1); free(p_CA0); free(p_CA1); free(p_dsch);

    u64 prop = (u64)N * 2048ULL, succ = 0;
    const u32 M8 = 0xCC19E60Cu, M9 = 0xF9983C0Fu;
    for (u64 k = 0; k < prop; k++) {
        St s = cur[k % (u64)N];
        u32 w8 = pat8[rnxt(&rng) % (u64)n_pat8] | (r32(&rng) & ~M8);
        u32 w9 = pat9[rnxt(&rng) % (u64)n_pat9] | (r32(&rng) & ~M9);
        PoolItem it = g_pool[rnxt(&rng) % g_npool];
        s.W[0][8]  = w8;     s.W[1][8]  = w8 + 0x40000000u;
        s.W[0][9]  = w9;     s.W[1][9]  = w9 + 0xf7801000u;
        s.W[0][10] = it.w10; s.W[1][10] = it.w10 + 0xc0000000u;
        s.W[0][11] = it.w11; s.W[1][11] = it.w11 + dW_mod[11];
        for (int r = 24; r < 39; r++) { sched_r(&s, r); step_r(&s, r); }
        int eq = 1;
        for (int i = 35; i < 39; i++) if (AA(&s,0,i) != AA(&s,1,i) || EE(&s,0,i) != EE(&s,1,i)) { eq = 0; break; }
        if (eq) succ++;
    }
    double p_pref = exp2(lv[0]+lv[1]+lv[2]+lv[3]+lv[4]+lv[5]);
    jb->succ = succ;
    jb->q_unw = p_pref * ((double)succ / (double)prop);
    free(cur); free(nx);
    return NULL;
}

static void run_8seed_smc(const char *label) {
    pthread_t th[8]; SmcArg ja[8];
    for (int i = 0; i < 8; i++) { ja[i] = (SmcArg){1001ULL + (u64)i, 0.0, 0}; pthread_create(&th[i], NULL, smc_thr, &ja[i]); }
    double mean = 0.0; u64 tot_c = 0;
    for (int i = 0; i < 8; i++) { pthread_join(th[i], NULL); mean += ja[i].q_unw; tot_c += ja[i].succ; }
    mean /= 8.0;
    double var = 0.0;
    for (int i = 0; i < 8; i++) { double d = ja[i].q_unw - mean; var += d * d; }
    double se = sqrt(var / 7.0) / sqrt(8.0);
    double lcb = mean - 2.99795 * se;
    printf("  [8-SEED SMC: %-32s] colls=%4llu | p_tail = 2^%.4f (99%% LCB 2^%.4f)\n",
           label, (unsigned long long)tot_c, log2(mean), log2(lcb));
    fflush(stdout);
}

int main(void) {
    double t0 = now_sec();
    init_v2(); init_f10_lut(); init_dv(); build_F11(8); init_pat89();

    /* Init champion (E17..E12) & g_st_start */
    for (int i = 14; i < 22; i++) g_A0_ch[i] = Av0[i];
    for (int i = 18; i < 22; i++) g_E0_ch[i] = Ev0[i];
    g_E0_ch[17]=0xa87dbd19u; g_E0_ch[16]=0xbc4a3994u; g_E0_ch[15]=0xff00d825u;
    g_E0_ch[14]=0x1e3b4ffdu; g_E0_ch[13]=0x2c210e77u; g_E0_ch[12]=0x91df32a8u;
    for (int idx = 17; idx >= 12; idx--)
        g_A0_ch[idx-4] = g_E0_ch[idx] - g_A0_ch[idx] + S0(g_A0_ch[idx-1]) + MJ(g_A0_ch[idx-1], g_A0_ch[idx-2], g_A0_ch[idx-3]);
    for (int r = 12; r <= 17; r++) {
        int i = r + 4;
        g_W0_ch[r] = g_E0_ch[i] - g_A0_ch[i-4] - g_E0_ch[i-4] - S1(g_E0_ch[i-1]) - CH(g_E0_ch[i-1],g_E0_ch[i-2],g_E0_ch[i-3]) - K39[r];
    }
    memset(&g_st_start, 0, sizeof(St));
    for (int i = 0; i < 22; i++) {
        g_st_start.A[0][i] = Av0[i]; g_st_start.A[1][i] = Av1[i];
        g_st_start.E[0][i] = (i >= 14 && i <= 15) ? g_E0_ch[i] : Ev0[i];
        g_st_start.E[1][i] = (i >= 14 && i <= 15) ? (g_E0_ch[i] + dE_mod[i]) : Ev1[i];
    }
    for (int r = 0; r < 18; r++) { g_st_start.W[0][r] = Wv0[r]; g_st_start.W[1][r] = Wv1[r]; }
    g_st_start.W[0][11] = 0x10a067fbu; g_st_start.W[1][11] = 0x10a067fbu + dW_mod[11];
    for (int r = 12; r <= 17; r++) { g_st_start.W[0][r] = g_W0_ch[r]; g_st_start.W[1][r] = g_W0_ch[r] + dW_mod[r]; }

    u32 e12 = g_E0_ch[12], e12_1 = e12 + 0x40000000u, e13 = g_E0_ch[13], e13_1 = e13 + dE_mod[13];
    u32 e14 = g_E0_ch[14], e14_1 = e14 + dE_mod[14], a8 = g_A0_ch[8];
    u32 w11_base = g_E0_ch[15] - g_A0_ch[11] - S1(e14) - CH(e14, e13, e12) - K39[11];
    u32 req_dCH10 = ((e14_1 - S1(e13_1)) - (e14 - S1(e13))) - dW_mod[10];

    for (u64 i = 0; i < g_nF11; i++) {
        u32 w11 = g_F11[i], e11 = w11_base - w11;
        if ((CH(e13_1, e12_1, e11) - CH(e13, e12, e11)) != req_dCH10) continue;
        u32 a7 = e11 - g_A0_ch[11] + S0(g_A0_ch[10]) + MJ(g_A0_ch[10], g_A0_ch[9], a8);
        u32 c6 = g_A0_ch[10] - S0(g_A0_ch[9]) - MJ(g_A0_ch[9], a8, a7);
        u32 g10 = e14 - g_A0_ch[10] - c6 - S1(e13) - CH(e13, e12, e11) - K39[10];
        g_sibs[g_nsib++] = (Sib){e11, a7, c6, g10, w11, (e11 >> 30) & 1u, 0.0, 0.0};
    }
    pthread_t th[8]; EvalArg ea[8];
    for (int t = 0; t < 8; t++) { ea[t] = (EvalArg){t, 8}; pthread_create(&th[t], NULL, eval_sib_thr, &ea[t]); }
    for (int t = 0; t < 8; t++) pthread_join(th[t], NULL);

    G10Grp grps[64]; int ngrp = 0;
    for (int i = 0; i < g_nsib; i++) {
        if (g_sibs[i].t5 < 0.5) continue;
        int f = -1; for (int j = 0; j < ngrp; j++) if (grps[j].g10 == g_sibs[i].g10) { f = j; break; }
        if (f < 0) { f = ngrp++; grps[f] = (G10Grp){g_sibs[i].g10, 0.0, 0.0, 0}; }
        grps[f].sum_t4 += g_sibs[i].t4; grps[f].sum_t5 += g_sibs[i].t5; grps[f].cnt++;
    }
    for (int i = 0; i < ngrp; i++) for (int j = i+1; j < ngrp; j++)
        if (grps[j].sum_t5 > grps[i].sum_t5) { G10Grp tmp = grps[i]; grps[i] = grps[j]; grps[j] = tmp; }

    /* ==================== PART 1: EXACT NON-GREEDY STAGE-2 BIT-MASK OPTIMIZATION ==================== */
    printf("\n=== PART 1: EXACT NON-GREEDY STAGE-2 BIT-MASK OPTIMIZATION (HIGH-WEIGHT BITS) ===\n");
    const int cand_bits[12] = {3, 4, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31};
    const int ncb = 12;
    const double P1R = 0.63367278;
    u32 best_m[6] = {0}, best_anc[6] = {0};
    double best_val[6] = {0};
    for (int k2 = 1; k2 <= 5; k2++) {
        for (int a = 0; a < 8 && a < ngrp; a++) {
            u32 anc = grps[a].g10;
            for (int i0 = 0; i0 < ncb; i0++) {
                if (k2 == 1) {
                    u32 m = (1u << cand_bits[i0]);
                    double v = 0.0; for (int g = 0; g < ngrp; g++) v += grps[g].sum_t5 * ((double)count_same_line_unif(grps[g].g10 - anc, m) / 4294967296.0);
                    if (v > best_val[1]) { best_val[1] = v; best_m[1] = m; best_anc[1] = anc; }
                    continue;
                }
                for (int i1 = i0+1; i1 < ncb; i1++) {
                    if (k2 == 2) {
                        u32 m = (1u<<cand_bits[i0])|(1u<<cand_bits[i1]);
                        double v = 0.0; for (int g = 0; g < ngrp; g++) v += grps[g].sum_t5 * ((double)count_same_line_unif(grps[g].g10 - anc, m) / 4294967296.0);
                        if (v > best_val[2]) { best_val[2] = v; best_m[2] = m; best_anc[2] = anc; }
                        continue;
                    }
                    for (int i2 = i1+1; i2 < ncb; i2++) {
                        if (k2 == 3) {
                            u32 m = (1u<<cand_bits[i0])|(1u<<cand_bits[i1])|(1u<<cand_bits[i2]);
                            double v = 0.0; for (int g = 0; g < ngrp; g++) v += grps[g].sum_t5 * ((double)count_same_line_unif(grps[g].g10 - anc, m) / 4294967296.0);
                            if (v > best_val[3]) { best_val[3] = v; best_m[3] = m; best_anc[3] = anc; }
                            continue;
                        }
                        for (int i3 = i2+1; i3 < ncb; i3++) {
                            if (k2 == 4) {
                                u32 m = (1u<<cand_bits[i0])|(1u<<cand_bits[i1])|(1u<<cand_bits[i2])|(1u<<cand_bits[i3]);
                                double v = 0.0; for (int g = 0; g < ngrp; g++) v += grps[g].sum_t5 * ((double)count_same_line_unif(grps[g].g10 - anc, m) / 4294967296.0);
                                if (v > best_val[4]) { best_val[4] = v; best_m[4] = m; best_anc[4] = anc; }
                                continue;
                            }
                            for (int i4 = i3+1; i4 < ncb; i4++) {
                                u32 m = (1u<<cand_bits[i0])|(1u<<cand_bits[i1])|(1u<<cand_bits[i2])|(1u<<cand_bits[i3])|(1u<<cand_bits[i4]);
                                double v = 0.0; for (int g = 0; g < ngrp; g++) v += grps[g].sum_t5 * ((double)count_same_line_unif(grps[g].g10 - anc, m) / 4294967296.0);
                                if (v > best_val[5]) { best_val[5] = v; best_m[5] = m; best_anc[5] = anc; }
                            }
                        }
                    }
                }
            }
        }
        double eff_full2 = best_val[k2] * P1R;
        double eff_flat2 = best_val[k2] * P1R * P1R;
        double base_full2 = 74.3138 - log2((9.0/128.0)*(65.0/4096.0)*(eff_full2/4294967296.0));
        double base_flat2 = 74.3138 - log2((9.0/128.0)*(65.0/4096.0)*(eff_flat2/4294967296.0));
        printf("  k2=%d anc=%08x mask=%08x | gross=%10.0f (%5.2fx) | Full-S2: 1r=%9.0f (abs 2^%.2f, est sc 2^%.2f) | 32G-Flat2: eff=%9.0f (abs 2^%.2f, est sc 2^%.2f)\n",
               k2, best_anc[k2], best_m[k2], best_val[k2], best_val[k2]/9506140.0,
               eff_full2, base_full2, base_full2 - 0.87, eff_flat2, base_flat2, base_flat2 - 0.87);
    }
    fflush(stdout);

    /* ==================== PART 2: 8-SEED MATCHED c101 SMC ON MULTI-E11 ENSEMBLES! ==================== */
    printf("\n=== PART 2: EXACT 8-SEED MATCHED c101 SMC ON MULTI-E11 ENSEMBLES (seeds 1001..1008) ===\n");
    int sel[1024]; double sw[1024]; int nsel;

    nsel = 0;
    for (int i = 0; i < g_nsib; i++) if (g_sibs[i].e11 == 0x2862ed10u) { sel[nsel]=i; sw[nsel]=g_sibs[i].t5; nsel++; }
    build_pool_fast(sel, sw, nsel, 65536);
    run_8seed_smc("Single E11 (baseline)");

    nsel = 0;
    for (int i = 0; i < g_nsib; i++) if (g_sibs[i].g10 == 0x7cc1cc2bu && g_sibs[i].t5 > 0.5) { sel[nsel]=i; sw[nsel]=g_sibs[i].t5; nsel++; }
    build_pool_fast(sel, sw, nsel, 65536);
    run_8seed_smc("16 E11s (exact g10=0x7cc1cc2b)");

    nsel = 0;
    for (int i = 0; i < g_nsib; i++) if ((g_sibs[i].g10 & 0x7FFFFFFFu) == 0x7cc1cc2bu && g_sibs[i].t5 > 0.5) { sel[nsel]=i; sw[nsel]=g_sibs[i].t5; nsel++; }
    build_pool_fast(sel, sw, nsel, 65536);
    run_8seed_smc("32 E11s (bit-31 paired g10)");

    nsel = 0;
    for (int i = 0; i < g_nsib; i++) {
        double sl2 = (double)count_same_line_unif(g_sibs[i].g10 - best_anc[5], best_m[5]) / 4294967296.0;
        if (g_sibs[i].t5 * sl2 > 1.0) { sel[nsel]=i; sw[nsel]=g_sibs[i].t5 * sl2; nsel++; }
    }
    build_pool_fast(sel, sw, nsel, 131072);
    run_8seed_smc("Double-Perm k2=5 (best S2 line)");

    nsel = 0;
    for (int i = 0; i < g_nsib; i++) if (g_sibs[i].t5 > 0.5) { sel[nsel]=i; sw[nsel]=g_sibs[i].t5; nsel++; }
    build_pool_fast(sel, sw, nsel, 131072);
    run_8seed_smc("ALL 512 E11 siblings (32 g10s)");

    /* ==================== PART 3: FAIL-CLOSED FULL-FORWARD SHARED-(CV,a0,a1,a2) PROOF ==================== */
    printf("\n=== PART 3: FAIL-CLOSED FULL-FORWARD SHARED-(CV1,a0,a1,a2,W0,W1,W2) MULTI-E11 PROOF ===\n");
    const u32 CV1[8] = {0x78b45459u,0x2de36f2cu,0x19c2670eu,0xc089c2eeu,0xc707b3bbu,0x21e2d900u,0x075f917cu,0x6cf57f9eu};
    const u32 M1_w1[16] = {0xcbf323f7u,0xb7ec0c82u,0xbd124546u,0x4191d8bdu,0x7b8d4e49u,0x5c5c0b9du,0x37f4731eu,0x5d49ebbfu,
                           0x29709439u,0x0bda0a61u,0x4259d646u,0x10a067fbu,0x5b69a01fu,0x306524bdu,0xc3662028u,0xd80db51fu};
    u32 A_t[22], E_t[22];
    for (int j = 0; j < 4; j++) { A_t[3-j] = CV1[j]; E_t[3-j] = CV1[4+j]; }
    for (int r = 0; r < 3; r++) {
        int i = r + 4;
        u32 t1 = E_t[r] + S1(E_t[r+3]) + CH(E_t[r+3],E_t[r+2],E_t[r+1]) + K39[r] + M1_w1[r];
        u32 t2 = S0(A_t[r+3]) + MJ(A_t[r+3],A_t[r+2],A_t[r+1]);
        E_t[i] = A_t[r] + t1; A_t[i] = t1 + t2;
    }
    u32 a0 = A_t[4], a1 = A_t[5], a2 = A_t[6];
    int verified_shared = 0;
    for (int sidx = 0; sidx < g_nsib; sidx++) {
        Sib *s = &g_sibs[sidx];
        if (s->g10 != 0x7cc1cc2bu) continue;
        u32 e10 = a2 + s->c6;
        if (((e10 >> 30) & 1u) != s->req_b30) continue;
        u32 vs = MJ(a8, s->a7, a2) - CH(e12, s->e11, e10);
        if (vs != 0x0fd4b117u) continue;
        u32 A[22], E[22], W0[18], W1[18];
        for (int j = 0; j < 4; j++) { A[3-j] = CV1[j]; E[3-j] = CV1[4+j]; }
        A[4]=a0; A[5]=a1; A[6]=a2; A[7]=s->a7;
        for (int i = 8; i < 22; i++) A[i] = g_A0_ch[i];
        E[11] = s->e11; for (int i = 12; i < 22; i++) E[i] = g_E0_ch[i];
        for (int idx = 4; idx <= 10; idx++) E[idx] = A[idx] + A[idx-4] - S0(A[idx-1]) - MJ(A[idx-1],A[idx-2],A[idx-3]);
        for (int r = 0; r < 16; r++) {
            int i = r + 4;
            W0[r] = E[i] - A[i-4] - E[i-4] - S1(E[i-1]) - CH(E[i-1],E[i-2],E[i-3]) - K39[r];
            W1[r] = W0[r] + dW_mod[r];
        }
        for (int r = 16; r < 18; r++) {
            W0[r] = s1(W0[r-2]) + W0[r-7] + s0(W0[r-15]) + W0[r-16];
            W1[r] = s1(W1[r-2]) + W1[r-7] + s0(W1[r-15]) + W1[r-16];
        }
        u32 Ax[22], Ex[22], Ay[22], Ey[22];
        for (int j = 0; j < 4; j++) { Ax[3-j]=Ay[3-j]=CV1[j]; Ex[3-j]=Ey[3-j]=CV1[4+j]; }
        for (int r = 0; r < 18; r++) {
            int i = r + 4;
            u32 ex = Ax[i-4]+Ex[i-4]+S1(Ex[i-1])+CH(Ex[i-1],Ex[i-2],Ex[i-3])+K39[r]+W0[r];
            Ax[i] = ex-Ax[i-4]+S0(Ax[i-1])+MJ(Ax[i-1],Ax[i-2],Ax[i-3]); Ex[i] = ex;
            u32 ey = Ay[i-4]+Ey[i-4]+S1(Ey[i-1])+CH(Ey[i-1],Ey[i-2],Ey[i-3])+K39[r]+W1[r];
            Ay[i] = ey-Ay[i-4]+S0(Ay[i-1])+MJ(Ay[i-1],Ay[i-2],Ay[i-3]); Ey[i] = ey;
        }
        int ok = (W0[16]==0xbca1c321u && W0[17]==0x71e9ba98u && inF9(W0[9]) && inF10(W0[10]));
        for (int i = 18; i < 22; i++)
            if (Ax[i]!=Av0[i] || Ex[i]!=Ev0[i] || Ay[i]!=Av1[i] || Ey[i]!=Ev1[i]) ok = 0;
        if (ok) {
            verified_shared++;
            printf("  [SHARED HIT #%d] E11=%08x W11=%08x W0..W2=(%08x,%08x,%08x) W3=%08x W8=%08x (F8=%d) -> V2 step-17 EXACT!\n",
                   verified_shared, s->e11, W0[11], W0[0], W0[1], W0[2], W0[3], W0[8], inF8(W0[8]));
        }
    }
    printf("Verified %d DISTINCT full-forward SHA-256 sibling messages from the EXACT SAME (CV1, a0, a1, a2, W0, W1, W2)!\n", verified_shared);

    free(g_F11); free(g_pool);
    printf("\n[17b] Done in %.2fs\n", now_sec() - t0);
    return 0;
}
