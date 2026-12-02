/*
 * exp_r39_18f_exact_m2_nested.c — Exact 2^32 Split-DP Verification of Nested k=5,6,7,8 Masks
 * for Monster #2 (0x95dbb2a8, [5,9,14,17,18,22,23,24]) and Monster #1 (0x95dfb2a8, [9,14,17,19,20,21,22])
 * + Exact Stage-2 1.5L / 2.25L / 3.0L / 4.5L yield accounting!
 *
 * Build & Run (M3, 4 threads):
 *   clang -O3 -mcpu=apple-m3 -pthread -Wall -Wextra -Werror exp_r39_18f_exact_m2_nested.c -lm -o /tmp/r39_18f && /tmp/r39_18f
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
static inline int inF10(u32 w) { return (s0(w + 0xc0000000u) - s0(w)) == 0x087ff000u; }

static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static u32 Av0[22], Av1[22], Ev0[22], Ev1[22], Wv0[18], Wv1[18];
static u32 dA_mod[22], dE_mod[22], dW_mod[18], ds0_11;
static const int F10_BITS[14] = {2,3,9,10,13,14,15,16,19,20,26,27,30,31};
static uint8_t g_f10_ok[16384];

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
    ds0_11 = s0(Wv1[11]) - s0(Wv0[11]);
    for (int idx = 0; idx < 16384; idx++) {
        u32 w = 0; for (int j = 0; j < 14; j++) if ((idx >> j) & 1) w |= (1u << F10_BITS[j]);
        g_f10_ok[idx] = (uint8_t)inF10(w);
    }
}

static u64 exact_T_split_dp(u32 a8, u32 a7, u32 e12, u32 e11, u32 c6, u32 g10, u32 vt, u32 rb) {
    u32 feas = 1u;
    for (int b = 0; b < 32 && feas; b++) {
        int a8b=(a8>>b)&1, a7b=(a7>>b)&1, e12b=(e12>>b)&1, e11b=(e11>>b)&1, c6b=(c6>>b)&1, vb=(vt>>b)&1;
        u32 nf = 0;
        for (int st = 0; st < 4; st++) if ((feas >> st) & 1u) {
            int cc = st >> 1, bv = st & 1;
            for (int a2b = 0; a2b < 2; a2b++) {
                int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
                if (b == 30 && (u32)e10b != rb) continue;
                int mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b), chb = e12b ? e11b : e10b, diff = mb - chb - bv;
                if ((diff & 1) != vb) continue;
                nf |= (1u << ((ncc << 1) | (diff < 0 ? 1 : 0)));
            }
        }
        feas = nf;
    }
    if (!feas) return 0ULL;
    static const int LO_POS[16] = {-1,-1,0,1,-1,-1,-1,-1,-1,2,3,-1,-1,4,5,6};
    static const int HI_POS[16] = {0,-1,-1,1,2,-1,-1,-1,-1,-1,3,4,-1,-1,5,6};
    u64 lo_dp[128][8], nd[128][8]; memset(lo_dp, 0, sizeof(lo_dp)); lo_dp[0][0] = 1ULL;
    for (int b = 0; b < 16; b++) {
        memset(nd, 0, sizeof(nd));
        int a8b=(a8>>b)&1, a7b=(a7>>b)&1, e12b=(e12>>b)&1, e11b=(e11>>b)&1, c6b=(c6>>b)&1, g10b=(g10>>b)&1, vb=(vt>>b)&1;
        int lp = LO_POS[b];
        for (int fm = 0; fm < 128; fm++) for (int st = 0; st < 8; st++) {
            u64 ways = lo_dp[fm][st]; if (!ways) continue;
            int cc = st >> 2, bv = (st >> 1) & 1, bw = st & 1;
            for (int a2b = 0; a2b < 2; a2b++) {
                int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
                int mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b), chb = e12b ? e11b : e10b, diff = mb - chb - bv;
                if ((diff & 1) != vb) continue;
                int nbv = diff < 0 ? 1 : 0, wd = g10b - a2b - bw, wb = wd & 1, nbw = wd < 0 ? 1 : 0;
                int nfm = (lp >= 0 && wb) ? (fm | (1 << lp)) : fm;
                nd[nfm][(ncc << 2) | (nbv << 1) | nbw] += ways;
            }
        }
        memcpy(lo_dp, nd, sizeof(lo_dp));
    }
    u64 tot = 0ULL;
    for (int st0 = 0; st0 < 8; st0++) {
        int any = 0; for (int fm = 0; fm < 128; fm++) if (lo_dp[fm][st0]) { any = 1; break; }
        if (!any) continue;
        u64 hi_dp[128][8], nh[128][8]; memset(hi_dp, 0, sizeof(hi_dp)); hi_dp[0][st0] = 1ULL;
        for (int b = 16; b < 32; b++) {
            memset(nh, 0, sizeof(nh));
            int a8b=(a8>>b)&1, a7b=(a7>>b)&1, e12b=(e12>>b)&1, e11b=(e11>>b)&1, c6b=(c6>>b)&1, g10b=(g10>>b)&1, vb=(vt>>b)&1;
            int hp = HI_POS[b - 16];
            for (int fm = 0; fm < 128; fm++) for (int st = 0; st < 8; st++) {
                u64 ways = hi_dp[fm][st]; if (!ways) continue;
                int cc = st >> 2, bv = (st >> 1) & 1, bw = st & 1;
                for (int a2b = 0; a2b < 2; a2b++) {
                    int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
                    if (b == 30 && (u32)e10b != rb) continue;
                    int mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b), chb = e12b ? e11b : e10b, diff = mb - chb - bv;
                    if ((diff & 1) != vb) continue;
                    int nbv = diff < 0 ? 1 : 0, wd = g10b - a2b - bw, wb = wd & 1, nbw = wd < 0 ? 1 : 0;
                    int nfm = (hp >= 0 && wb) ? (fm | (1 << hp)) : fm;
                    nh[nfm][(ncc << 2) | (nbv << 1) | nbw] += ways;
                }
            }
            memcpy(hi_dp, nh, sizeof(hi_dp));
        }
        u64 hsum[128];
        for (int hf = 0; hf < 128; hf++) { u64 s = 0; for (int st = 0; st < 8; st++) s += hi_dp[hf][st]; hsum[hf] = s; }
        for (int lf = 0; lf < 128; lf++) {
            u64 lw = lo_dp[lf][st0]; if (!lw) continue;
            for (int hf = 0; hf < 128; hf++) if (hsum[hf] && g_f10_ok[(hf << 7) | lf]) tot += lw * hsum[hf];
        }
    }
    return tot;
}

static u32 *g_F11 = NULL; static u64 g_nF11 = 0;
typedef struct { int tid, nt; u32 *b11; u64 c11, cap11; } PreArg;
static void *pre_thr(void *arg) {
    PreArg *pa = (PreArg *)arg;
    u64 lo = ((u64)pa->tid * (1ULL << 32)) / (u64)pa->nt, hi = ((u64)(pa->tid + 1) * (1ULL << 32)) / (u64)pa->nt;
    pa->cap11 = 1 << 18; pa->b11 = (u32 *)malloc(pa->cap11 * 4); pa->c11 = 0;
    const u32 dw11 = dW_mod[11], ds11 = ds0_11;
    for (u64 w = lo; w < hi; w++) {
        u32 x = (u32)w;
        if ((s0(x + dw11) - s0(x)) == ds11) {
            if (pa->c11 == pa->cap11) { pa->cap11 *= 2; pa->b11 = (u32 *)realloc(pa->b11, pa->cap11 * 4); }
            pa->b11[pa->c11++] = x;
        }
    }
    return NULL;
}
static void build_F11(int nt) {
    pthread_t th[8]; PreArg pa[8];
    for (int t = 0; t < nt; t++) { pa[t].tid = t; pa[t].nt = nt; pthread_create(&th[t], NULL, pre_thr, &pa[t]); }
    for (int t = 0; t < nt; t++) { pthread_join(th[t], NULL); g_nF11 += pa[t].c11; }
    g_F11 = (u32 *)malloc(g_nF11 * 4); u64 p11 = 0;
    for (int t = 0; t < nt; t++) { memcpy(g_F11 + p11, pa[t].b11, pa[t].c11 * 4); p11 += pa[t].c11; free(pa[t].b11); }
}

static inline double exact_sl(u32 dv, u32 bmask) {
    u64 dp0 = 1, dp1 = 0;
    for (int b = 0; b < 32; b++) {
        u32 db = (dv >> b) & 1u, inB = (bmask >> b) & 1u;
        u64 nd0 = 0, nd1 = 0;
        if (dp0 && (inB || db == 0u)) { nd0 += dp0; if (db) nd1 += dp0; else nd0 += dp0; }
        if (dp1 && (inB || db == 1u)) { if (db) nd1 += dp1; else nd0 += dp1; nd1 += dp1; }
        dp0 = nd0; dp1 = nd1;
    }
    return (double)(dp0 + dp1) / 4294967296.0;
}

typedef struct { u32 e11, a7, c6, g10, rb; } Sib;
typedef struct {
    int tid, nt; u32 a8, e12, anc, mask;
    const Sib *sibs; int nsib;
    const u32 *dvs; const double *sls; int ndv;
    double tot_all, q_57, q_57e, q_57_8, q_57e_8, q_4b, q_4be, q_4b_8, q_4be_8, slots;
    int nv;
} DPArg;

static void *dp_thr(void *arg) {
    DPArg *a = (DPArg *)arg;
    for (int d = a->tid; d < a->ndv; d += a->nt) {
        u32 v = a->anc + a->dvs[d];
        double sl = a->sls[d];
        u64 vsum = 0;
        double c57=0, c57e=0, c578=0, c57e8=0, c4b=0, c4be=0, c4b8=0, c4be8=0;
        for (int i = 0; i < a->nsib; i++) {
            u64 tv = exact_T_split_dp(a->a8, a->sibs[i].a7, a->e12, a->sibs[i].e11, a->sibs[i].c6, a->sibs[i].g10, v, a->sibs[i].rb);
            if (!tv) continue;
            vsum += tv;
            u32 lo = a->sibs[i].g10 & 0x0FFFFFFFu;
            if      (lo == 0x057acc2bu) c57   += (double)tv;
            else if (lo == 0x057ecc2bu) c57e  += (double)tv;
            else if (lo == 0x057acc33u) c578  += (double)tv;
            else if (lo == 0x057ecc33u) c57e8 += (double)tv;
            else if (lo == 0x04bacc2bu) c4b   += (double)tv;
            else if (lo == 0x04becc2bu) c4be  += (double)tv;
            else if (lo == 0x04bacc33u) c4b8  += (double)tv;
            else if (lo == 0x04becc33u) c4be8 += (double)tv;
        }
        if (vsum) {
            a->tot_all += (double)vsum * sl;
            a->q_57    += c57   * sl; a->q_57e   += c57e  * sl;
            a->q_57_8  += c578  * sl; a->q_57e_8 += c57e8 * sl;
            a->q_4b    += c4b   * sl; a->q_4be   += c4be  * sl;
            a->q_4b_8  += c4b8  * sl; a->q_4be_8 += c4be8 * sl;
            a->slots   += sl; a->nv++;
        }
    }
    return NULL;
}

static void run_exact(const char *lbl, u32 a8, u32 e12, const Sib *sibs, int nsib, u32 anc, u32 mask, double ptail) {
    int bits[10], k = 0;
    for (int b = 0; b < 32; b++) if ((mask >> b) & 1u) bits[k++] = b;
    int n3 = 1; for (int j = 0; j < k; j++) n3 *= 3;
    u32 *dvs = (u32 *)malloc((size_t)n3 * 4);
    double *sls = (double *)malloc((size_t)n3 * sizeof(double));
    int ndv = 0;
    for (int m = 0; m < n3; m++) {
        int t = m; u32 dv = 0;
        for (int j = 0; j < k; j++) { int d = (t % 3) - 1; t /= 3; if (d == 1) dv += (1u << bits[j]); else if (d == -1) dv -= (1u << bits[j]); }
        int dup = 0; for (int i = 0; i < ndv; i++) if (dvs[i] == dv) { dup = 1; break; }
        if (!dup) { double sl = exact_sl(dv, mask); if (sl > 0.0) { dvs[ndv] = dv; sls[ndv] = sl; ndv++; } }
    }
    pthread_t th[4]; DPArg da[4];
    for (int t = 0; t < 4; t++) {
        da[t] = (DPArg){t, 4, a8, e12, anc, mask, sibs, nsib, dvs, sls, ndv, 0,0,0,0,0,0,0,0,0,0, 0};
        pthread_create(&th[t], NULL, dp_thr, &da[t]);
    }
    double tot=0, c57=0,c57e=0,c578=0,c57e8=0, c4b=0,c4be=0,c4b8=0,c4be8=0, slots=0; int nv=0;
    for (int t = 0; t < 4; t++) {
        pthread_join(th[t], NULL);
        tot += da[t].tot_all; c57 += da[t].q_57; c57e += da[t].q_57e; c578 += da[t].q_57_8; c57e8 += da[t].q_57e_8;
        c4b += da[t].q_4b; c4be += da[t].q_4be; c4b8 += da[t].q_4b_8; c4be8 += da[t].q_4be_8;
        slots += da[t].slots; nv += da[t].nv;
    }
    double m_15L_57 = c57 + c57e + 0.5*(c578 + c57e8); /* 1.5 Stage-2 lines on 57 cluster! */
    double m_225_57 = c57 + c57e + c578 + c57e8;       /* 2.25 Stage-2 lines on 57 cluster (100% 4Q)! */
    double m_30L_8Q = m_15L_57 + c4b + c4be + 0.5*(c4b8 + c4be8); /* 3.0 Stage-2 lines (100% Q1..4 + 50% Q5..8)! */
    double m_45L_8Q = m_225_57 + c4b + c4be + c4b8 + c4be8;       /* 4.5 Stage-2 lines (100% ALL 8Q)! */
    const double P1R = 0.633673;
    printf("\n[%s] k=%d anc=%08x mask=%08x | slots=%.2f/%d (%d v's) | F9surv/a0: 1R=%.3f FULL=%.3f\n",
           lbl, k, anc, mask, slots, 1<<k, nv, slots*P1R*(65.0/4096.0), slots*(65.0/4096.0));
    printf("  ALL-g10 : FULL=%7.2fM (ABS 2^%.2f) | 1R=%7.2fM (ABS 2^%.2f)\n",
           tot/1e6, 9.807707+(32.0-log2(tot))+ptail, tot*P1R/1e6, 9.807707+(32.0-log2(tot*P1R))+ptail);
    if (c4b > 0) {
        printf("  S2 1.5L (57:100%%Q12+50%%Q56): FULL=%7.2fM (ABS 2^%.2f) | 1R=%7.2fM (ABS 2^%.2f)\n",
               m_15L_57/1e6, 9.807707+(32.0-log2(m_15L_57))+ptail, m_15L_57*P1R/1e6, 9.807707+(32.0-log2(m_15L_57*P1R))+ptail);
        printf("  S2 3.0L (8Q:100%%Q14+50%%Q58): FULL=%7.2fM (ABS 2^%.2f) | 1R=%7.2fM (ABS 2^%.2f)\n",
               m_30L_8Q/1e6, 9.807707+(32.0-log2(m_30L_8Q))+ptail, m_30L_8Q*P1R/1e6, 9.807707+(32.0-log2(m_30L_8Q*P1R))+ptail);
        printf("  S2 4.5L (8Q:100%% ALL 8Q)   : FULL=%7.2fM (ABS 2^%.2f) | 1R=%7.2fM (ABS 2^%.2f)\n",
               m_45L_8Q/1e6, 9.807707+(32.0-log2(m_45L_8Q))+ptail, m_45L_8Q*P1R/1e6, 9.807707+(32.0-log2(m_45L_8Q*P1R))+ptail);
    } else {
        double m_15L_m1 = c57 + c578; /* For M1, ONLY Q1(57acc2b) & Q2(57acc33) exist! 1.5L covers 100%! */
        printf("  S2 1.5L (M1:100%% Q1+Q2)    : FULL=%7.2fM (ABS 2^%.2f) | 1R=%7.2fM (ABS 2^%.2f)\n",
               m_15L_m1/1e6, 9.807707+(32.0-log2(m_15L_m1))+ptail, m_15L_m1*P1R/1e6, 9.807707+(32.0-log2(m_15L_m1*P1R))+ptail);
    }
    free(dvs); free(sls);
}

static int build_sibs(u32 e12, u32 *out_a8, Sib *sibs) {
    u32 A0[22], E0[22], E1[22];
    for (int i = 14; i < 22; i++) A0[i] = Av0[i];
    for (int i = 18; i < 22; i++) { E0[i] = Ev0[i]; E1[i] = Ev1[i]; }
    E0[17]=0xa87dbd19u; E0[16]=0xbc4a3994u; E0[15]=0xff00d825u; E0[14]=0x1e3b4ffdu; E0[13]=0x2c210e77u;
    for (int i = 13; i <= 17; i++) E1[i] = E0[i] + dE_mod[i];
    for (int k = 17; k >= 13; k--) A0[k-4] = E0[k] - A0[k] + S0(A0[k-1]) + MJ(A0[k-1], A0[k-2], A0[k-3]);
    u32 req_dch10 = (E1[14] - S1(E1[13])) - (E0[14] - S1(E0[13])) - dW_mod[10];
    u32 a9=A0[9], a10=A0[10], a11=A0[11], a12=A0[12];
    u32 a8 = e12 - a12 + S0(a11) + MJ(a11, a10, a9); *out_a8 = a8;
    u32 C11 = E0[15]-a11-S1(E0[14])-K[11] - CH(E0[14], E0[13], e12);
    u32 a7_base = S0(a10) + MJ(a10, a9, a8) - a11;
    u32 a10_m_s0a9 = a10 - S0(a9), g10_base = E0[14]-a10-S1(E0[13])-K[10];
    u32 e12_1 = e12 + 0x40000000u;
    int ns = 0;
    for (u64 i11 = 0; i11 < g_nF11; i11++) {
        u32 e11 = C11 - g_F11[i11];
        if ((CH(E1[13], e12_1, e11) - CH(E0[13], e12, e11)) != req_dch10) continue;
        u32 a7 = e11 + a7_base, c6 = a10_m_s0a9 - MJ(a9, a8, a7);
        sibs[ns++] = (Sib){e11, a7, c6, g10_base - c6 - CH(E0[13], e12, e11), (e11 >> 30) & 1u};
    }
    return ns;
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    double t0 = now_sec();
    init_v2(); build_F11(4);
    Sib *s1 = (Sib *)malloc(4096 * sizeof(Sib)), *s2 = (Sib *)malloc(4096 * sizeof(Sib));
    u32 a8_1, a8_2;
    int n1 = build_sibs(0x95dfb2a8u, &a8_1, s1);
    int n2 = build_sibs(0x95dbb2a8u, &a8_2, s2);
    printf("[18f] EXACT 2^32 SPLIT-DP NESTED AUDIT (M1=%d sibs, M2=%d sibs)\n", n1, n2);

    /* Monster #1 nested [9,19,20,21,22] -> +14 -> +17 */
    run_exact("M1-k5  [9,19,20,21,22]",       a8_1, 0x95dfb2a8u, s1, n1, 0x2865f117u, 0x00780200u, 74.3531);
    run_exact("M1-k6  [9,14,19,20,21,22]",    a8_1, 0x95dfb2a8u, s1, n1, 0x286df117u, 0x00784200u, 74.3531);
    run_exact("M1-k7  [9,14,17,19,20,21,22]", a8_1, 0x95dfb2a8u, s1, n1, 0x286df117u, 0x007a4200u, 74.3531);

    /* Monster #2 nested [5,9,14,22,23] -> +17 -> +18 (and check [5,9,14,17,18,22]!) */
    run_exact("M2-k5  [5,9,14,22,23]",        a8_2, 0x95dbb2a8u, s2, n2, 0x2877f117u, 0x00c04220u, 74.3461);
    run_exact("M2-k6a [5,9,14,17,22,23]",     a8_2, 0x95dbb2a8u, s2, n2, 0x2877f117u, 0x00c24220u, 74.3461);
    run_exact("M2-k6b [5,9,14,17,18,22]",     a8_2, 0x95dbb2a8u, s2, n2, 0x2877f117u, 0x00464220u, 74.3461);
    run_exact("M2-k7  [5,9,14,17,18,22,23]",  a8_2, 0x95dbb2a8u, s2, n2, 0x2877f117u, 0x00c64220u, 74.3461);

    printf("\n[18f] Done in %.2fs.\n", now_sec() - t0);
    free(s1); free(s2); free(g_F11);
    return 0;
}
