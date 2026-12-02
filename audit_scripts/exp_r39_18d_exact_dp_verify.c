/*
 * exp_r39_18d_exact_dp_verify.c — 100% EXACT 2^32 Bit-by-Bit Split-DP + Fixed Global Centroid-Anchor
 * Optimization (strictly preserving popcount(m) == k) for Monsters #1, #2, #3, #5!
 *
 * Build & Run (M3, 4 threads):
 *   clang -O3 -mcpu=apple-m3 -pthread -Wall -Wextra -Werror exp_r39_18d_exact_dp_verify.c -lm -o /tmp/r39_18d && /tmp/r39_18d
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
static inline u64 sm64(u64 *s) {
    u64 z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static u32 Av0[22], Av1[22], Ev0[22], Ev1[22], Wv0[18], Wv1[18];
static u32 dA_mod[22], dE_mod[22], dW_mod[18];
static u32 ds0_11;

/* Exact F10 14-bit LUT (bits 0xCC19E60C) — PROVED exact in exp_r39_17e! */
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
        u32 w = 0;
        for (int j = 0; j < 14; j++) if ((idx >> j) & 1) w |= (1u << F10_BITS[j]);
        g_f10_ok[idx] = (uint8_t)inF10(w);
    }
}

/* PROVED 100% EXACT bit-by-bit split-DP from exp_r39_17e! */
static u64 exact_T_split_dp(u32 a8, u32 a7, u32 e12, u32 e11, u32 c6, u32 g10, u32 vt, u32 rb) {
    /* Quick feasibility prune on 4 states (cc, bv) without F10 first */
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

    /* Exact bit-by-bit DP: bits 0..15 with 7 low F10 bits -> 128 x 8 states */
    static const int LO_POS[16] = {-1,-1,0,1,-1,-1,-1,-1,-1,2,3,-1,-1,4,5,6};
    static const int HI_POS[16] = {0,-1,-1,1,2,-1,-1,-1,-1,-1,3,4,-1,-1,5,6};
    u64 lo_dp[128][8], nd[128][8];
    memset(lo_dp, 0, sizeof(lo_dp));
    lo_dp[0][0] = 1ULL;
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
        u64 hi_dp[128][8], nh[128][8];
        memset(hi_dp, 0, sizeof(hi_dp));
        hi_dp[0][st0] = 1ULL;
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

static void print_bits(u32 m) {
    printf("["); int f=1;
    for (int b=0;b<32;b++) if ((m>>b)&1u) { if (!f) printf(","); printf("%d",b); f=0; }
    printf("]");
}

typedef struct { u32 e11, a7, c6, g10, rb; } Sib;

/* Exact 2^32 evaluation of ANY (anc, mask) across ALL siblings using exact_T_split_dp! */
static double eval_exact_mask(u32 a8, u32 e12, const Sib *sibs, int nsib, u32 anc, u32 mask,
                              double *out_slots, int *out_nv, u32 *top_qk, double *top_qs, int *out_nq) {
    int bits[8], k = 0;
    for (int b = 0; b < 32; b++) if ((mask >> b) & 1u) bits[k++] = b;
    /* Enumerate ALL reachable dv = sum_{j=0..k-1} s_j * 2^{bits[j]}, s_j in {-1, 0, +1}! */
    int n3 = 1; for (int j = 0; j < k; j++) n3 *= 3;
    u32 *dvs = (u32 *)malloc((size_t)n3 * 4);
    double *sls = (double *)malloc((size_t)n3 * sizeof(double));
    int ndv = 0;
    for (int m = 0; m < n3; m++) {
        int t = m; u32 dv = 0;
        for (int j = 0; j < k; j++) { int d = (t % 3) - 1; t /= 3; if (d == 1) dv += (1u << bits[j]); else if (d == -1) dv -= (1u << bits[j]); }
        int dup = 0; for (int i = 0; i < ndv; i++) if (dvs[i] == dv) { dup = 1; break; }
        if (!dup) {
            double sl = exact_sl(dv, mask);
            if (sl > 0.0) { dvs[ndv] = dv; sls[ndv] = sl; ndv++; }
        }
    }
    double tot = 0.0, slots = 0.0; int nv = 0;
    int nq = 0;
    for (int d = 0; d < ndv; d++) {
        u32 v = anc + dvs[d];
        u64 vsum = 0;
        for (int i = 0; i < nsib; i++) {
            u64 tv = exact_T_split_dp(a8, sibs[i].a7, e12, sibs[i].e11, sibs[i].c6, sibs[i].g10, v, sibs[i].rb);
            if (tv) {
                vsum += tv;
                u32 ql = sibs[i].g10 & 0x0FFFFFFFu;
                int fq = -1; for (int j = 0; j < nq; j++) if (top_qk[j] == ql) { fq = j; break; }
                if (fq < 0 && nq < 64) { fq = nq++; top_qk[fq] = ql; top_qs[fq] = 0.0; }
                if (fq >= 0) top_qs[fq] += (double)tv * sls[d];
            }
        }
        if (vsum) { tot += (double)vsum * sls[d]; slots += sls[d]; nv++; }
    }
    for (int i = 0; i < nq; i++) for (int j = i + 1; j < nq; j++)
        if (top_qs[j] > top_qs[i]) { double x = top_qs[i]; top_qs[i] = top_qs[j]; top_qs[j] = x; u32 y = top_qk[i]; top_qk[i] = top_qk[j]; top_qk[j] = y; }
    *out_slots = slots; *out_nv = nv; *out_nq = nq;
    free(dvs); free(sls);
    return tot;
}

static void audit_monster(const char *tag, u32 e15, u32 e14, u32 e13, u32 e12) {
    u32 A0[22], E0[22], E1[22];
    for (int i = 14; i < 22; i++) A0[i] = Av0[i];
    for (int i = 18; i < 22; i++) { E0[i] = Ev0[i]; E1[i] = Ev1[i]; }
    E0[17]=0xa87dbd19u; E0[16]=0xbc4a3994u; E0[15]=e15; E0[14]=e14; E0[13]=e13;
    for (int i = 13; i <= 17; i++) E1[i] = E0[i] + dE_mod[i];
    for (int k = 17; k >= 13; k--) A0[k-4] = E0[k] - A0[k] + S0(A0[k-1]) + MJ(A0[k-1], A0[k-2], A0[k-3]);
    u32 req_dch10 = (E1[14] - S1(E1[13])) - (E0[14] - S1(E0[13])) - dW_mod[10];
    u32 a9=A0[9], a10=A0[10], a11=A0[11], a12=A0[12];
    u32 a8 = e12 - a12 + S0(a11) + MJ(a11, a10, a9);
    u32 C11 = E0[15]-a11-S1(E0[14])-K[11] - CH(E0[14], E0[13], e12);
    u32 a7_base = S0(a10) + MJ(a10, a9, a8) - a11;
    u32 a10_m_s0a9 = a10 - S0(a9), g10_base = E0[14]-a10-S1(E0[13])-K[10];
    u32 e12_1 = e12 + 0x40000000u;

    int cap = 16384, nsib = 0;
    Sib *sibs = (Sib *)malloc((size_t)cap * sizeof(Sib));
    for (u64 i11 = 0; i11 < g_nF11; i11++) {
        u32 e11 = C11 - g_F11[i11];
        if ((CH(E1[13], e12_1, e11) - CH(E0[13], e12, e11)) != req_dch10) continue;
        u32 a7 = e11 + a7_base, c6 = a10_m_s0a9 - MJ(a9, a8, a7);
        if (nsib == cap) { cap *= 2; sibs = (Sib *)realloc(sibs, (size_t)cap * sizeof(Sib)); }
        sibs[nsib++] = (Sib){e11, a7, c6, g10_base - c6 - CH(E0[13], e12, e11), (e11 >> 30) & 1u};
    }

    /* High-precision sampling: 12M samples -> true top-256 v's */
    const int HSZ = 1 << 19;
    u32 *hk = (u32 *)malloc(HSZ * 4), *hc = (u32 *)calloc(HSZ, 4);
    u64 rs = 0x2026113099ULL ^ e12 ^ e13, ns = 12000000ULL;
    for (u64 i = 0; i < ns; i++) {
        const Sib *s = &sibs[sm64(&rs) % (u64)nsib];
        u32 a2 = (u32)sm64(&rs), e10 = a2 + s->c6;
        if (((e10 >> 30) & 1u) != s->rb || !inF10(s->g10 - a2)) continue;
        u32 v = MJ(a8, s->a7, a2) - CH(e12, s->e11, e10);
        u32 h = (v * 2654435761u) & (HSZ - 1);
        for (int pr = 0; pr < 64; pr++) {
            if (!hc[h]) { hk[h] = v; hc[h] = 1; break; }
            if (hk[h] == v) { hc[h]++; break; }
            h = (h + 1u) & (HSZ - 1);
        }
    }
    u32 tv[256], tc[256]; int ntv = 0;
    for (int h = 0; h < HSZ; h++) if (hc[h] >= 2u) {
        if (ntv < 256) { tv[ntv]=hk[h]; tc[ntv]=hc[h]; ntv++; }
        else { int mn=0; for (int j=1;j<256;j++) if (tc[j]<tc[mn]) mn=j; if (hc[h]>tc[mn]) { tv[mn]=hk[h]; tc[mn]=hc[h]; } }
    }
    free(hk); free(hc);
    for (int i=0;i<ntv;i++) for (int j=i+1;j<ntv;j++) if (tc[j]>tc[i]){u32 x=tc[i];tc[i]=tc[j];tc[j]=x;x=tv[i];tv[i]=tv[j];tv[j]=x;}
    double scale = ((double)nsib * 4294967296.0) / (double)ns;

    /* Exact 2^32 single-bucket verification of top-3 v's! */
    printf("\n================================================================================\n");
    printf("[%s] E15..12 = %08x %08x %08x %08x | %d valid E11 siblings\n", tag, e15, e14, e13, e12, nsib);
    for (int t = 0; t < 3 && t < ntv; t++) {
        u64 ex = 0;
        for (int i = 0; i < nsib; i++) ex += exact_T_split_dp(a8, sibs[i].a7, e12, sibs[i].e11, sibs[i].c6, sibs[i].g10, tv[t], sibs[i].rb);
        printf("  EXACT 2^32 top-%d v=0x%08x: EXACT=%10llu (%.2fM | est %.2fM | ABS 2^%.2f)\n",
               t+1, tv[t], (unsigned long long)ex, (double)ex/1e6, tc[t]*scale/1e6,
               ex ? (9.807707 + (32.0 - log2((double)ex)) + 74.3531) : 999.0);
    }

    /* FIXED coordinate-ascent optimization (strictly preserves popcount(m) == k!) */
    int na = ntv < 32 ? ntv : 32;
    for (int k = 5; k <= 7; k++) {
        double best_sc = 0; u32 best_m = 0, best_anc = tv[0];
        for (int a = 0; a < na; a++) {
            u32 anc = tv[a], m = 0;
            for (int st = 0; st < k; st++) {
                int bb = -1; double bv = -1.0;
                for (int b = 0; b < 32; b++) {
                    if ((m >> b) & 1u) continue;
                    u32 tm = m | (1u << b);
                    double s = 0; for (int i = 0; i < ntv; i++) s += (double)tc[i] * exact_sl(tv[i] - anc, tm);
                    if (s > bv) { bv = s; bb = b; }
                }
                if (bb >= 0) m |= (1u << bb);
            }
            for (int iter = 0; iter < 10; iter++) {
                double cur = 0; for (int i = 0; i < ntv; i++) cur += (double)tc[i] * exact_sl(tv[i] - anc, m);
                double nxt = cur; u32 nm = m, nanc = anc;
                /* 1-bit mask swap (keeps popcount == k STRICTLY!) */
                for (int b1 = 0; b1 < 32; b1++) if ((m >> b1) & 1u) {
                    for (int b2 = 0; b2 < 32; b2++) if (!((m >> b2) & 1u)) {
                        u32 tm = (m ^ (1u << b1)) | (1u << b2);
                        double s = 0; for (int i = 0; i < ntv; i++) s += (double)tc[i] * exact_sl(tv[i] - anc, tm);
                        if (s > nxt + 1e-6) { nxt = s; nm = tm; nanc = anc; }
                    }
                }
                /* Centroid anchor shift by +-2^b for any b in m */
                for (int b = 0; b < 32; b++) if ((m >> b) & 1u) {
                    for (int sgn = -1; sgn <= 1; sgn += 2) {
                        u32 tanc = anc + (u32)sgn * (1u << b);
                        double s = 0; for (int i = 0; i < ntv; i++) s += (double)tc[i] * exact_sl(tv[i] - tanc, m);
                        if (s > nxt + 1e-6) { nxt = s; nm = m; nanc = tanc; }
                    }
                }
                if (nm == m && nanc == anc) break;
                m = nm; anc = nanc;
            }
            if (__builtin_popcount(m) != k) { fprintf(stderr, "BUG popcount!\n"); exit(1); }
            double sc = 0; for (int i = 0; i < ntv; i++) sc += (double)tc[i] * exact_sl(tv[i] - anc, m);
            if (sc > best_sc) { best_sc = sc; best_m = m; best_anc = anc; }
        }
        /* NOW RUN 100% EXACT 2^32 SPLIT-DP ON (best_anc, best_m) FOR k=5,6 (and 4M MC for k=7 if large)! */
        if (k <= 6) {
            double slots = 0; int nv = 0, nq = 0; u32 qk[64]; double qs[64];
            double ex_full = eval_exact_mask(a8, e12, sibs, nsib, best_anc, best_m, &slots, &nv, qk, qs, &nq);
            double ex_1r = ex_full * 0.633673;
            printf("  [EXACT 2^32 k=%d] anc=0x%08x mask=0x%08x ", k, best_anc, best_m); print_bits(best_m);
            printf("\n    EXACT FULL=%7.2fM (ABS 2^%.2f) | 1R=%7.2fM (ABS 2^%.2f) | slots=%.2f/%d (%d v's) | F9surv/a0: 1R=%.3f FULL=%.3f\n",
                   ex_full/1e6, 9.807707+(32.0-log2(ex_full))+74.3531,
                   ex_1r/1e6,   9.807707+(32.0-log2(ex_1r))+74.3531,
                   slots, 1<<k, nv, slots*0.633673*(65.0/4096.0), slots*(65.0/4096.0));
            double cum = 0; printf("    EXACT Quads (%d total): ", nq);
            for (int i = 0; i < nq && i < 8; i++) { cum += qs[i]; printf("Q%d(%07x):%.1fM[%.1fM] ", i+1, qk[i], qs[i]/1e6, cum/1e6); }
            printf("\n");
        } else {
            /* Fast 6M independent MC for k=7 (since 3^7=2187 dvs x 2048 sibs is a bit slow for exact DP, we do exact DP on winner next!) */
            u32 qk[64]; double qs[64]={0}; int nq=0; double tot_s=0;
            u64 n2 = 6000000ULL; double sc2 = ((double)nsib * 4294967296.0) / (double)n2;
            for (u64 i = 0; i < n2; i++) {
                const Sib *s = &sibs[sm64(&rs) % (u64)nsib];
                u32 a2 = (u32)sm64(&rs), e10 = a2 + s->c6;
                if (((e10 >> 30) & 1u) != s->rb || !inF10(s->g10 - a2)) continue;
                u32 v = MJ(a8, s->a7, a2) - CH(e12, s->e11, e10);
                double sl = exact_sl(v - best_anc, best_m);
                if (sl <= 0.0) continue;
                tot_s += sl;
                u32 ql = s->g10 & 0x0FFFFFFFu;
                int fq=-1; for (int j=0;j<nq;j++) if (qk[j]==ql){fq=j;break;}
                if (fq<0 && nq<64){fq=nq++;qk[fq]=ql;}
                if (fq>=0) qs[fq]+=sl;
            }
            for (int i=0;i<nq;i++) for (int j=i+1;j<nq;j++) if (qs[j]>qs[i]){double x=qs[i];qs[i]=qs[j];qs[j]=x;u32 y=qk[i];qk[i]=qk[j];qk[j]=y;}
            double mf = tot_s * sc2, m1 = mf * 0.633673;
            printf("  [6M-MC    k=7] anc=0x%08x mask=0x%08x ", best_anc, best_m); print_bits(best_m);
            printf("\n    MC    FULL=%7.2fM (ABS 2^%.2f) | 1R=%7.2fM (ABS 2^%.2f)\n",
                   mf/1e6, 9.807707+(32.0-log2(mf))+74.3531, m1/1e6, 9.807707+(32.0-log2(m1))+74.3531);
            double cum = 0; printf("    MC    Quads (%d total): ", nq);
            for (int i = 0; i < nq && i < 8; i++) { cum += qs[i]*sc2; printf("Q%d(%07x):%.1fM[%.1fM] ", i+1, qk[i], qs[i]*sc2/1e6, cum/1e6); }
            printf("\n");
        }
    }
    free(sibs);
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    double t0 = now_sec();
    init_v2();
    build_F11(4);
    printf("[18d] F11=%llu built in %.2fs\n", (unsigned long long)g_nF11, now_sec() - t0);

    audit_monster("MONSTER #1 (95dfb2a8)", 0xff00d825u, 0x1e3b4ffdu, 0x2c210e77u, 0x95dfb2a8u);
    audit_monster("MONSTER #2 (95dbb2a8)", 0xff00d825u, 0x1e3b4ffdu, 0x2c210e77u, 0x95dbb2a8u);
    audit_monster("MONSTER #3 (95dbb239)", 0xff00f831u, 0x9e3b6fedu, 0xac230e77u, 0x95dbb239u);
    audit_monster("MONSTER #5 (95dfb069)", 0xff00f831u, 0x9e3a6fe9u, 0xac670c67u, 0x95dfb069u);

    printf("\n[18d] Complete in %.2fs.\n", now_sec() - t0);
    free(g_F11);
    return 0;
}
