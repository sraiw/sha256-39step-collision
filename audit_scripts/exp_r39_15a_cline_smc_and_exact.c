/*
 * exp_r39_15a_cline_smc_and_exact.c — Exact 2^32 Census + Exact Q0-Weighted Transfer
 * + 8-Seed Matched c101 SMC Verification for Bit-Permuted Single-Cache-Line Multi-v Packing!
 *
 * On our |T|=1,504,512 champion spine (E17..E11 = a87dbd19 bc4a3994 ff00d825 1e3b4ffd 2c210e77 91df32a8 2862ed10):
 *  1. Exhaustively sweeps ALL 2^32 values of a2 (8 threads, < 1s) to compute EXACT integer |T(v)|
 *     for every v reachable inside the k=4 (16-slot, bits [14,15,21,24]) and k=5 (32-slot, bits [5,14,15,21,24])
 *     cache lines around v_anc = 0x0fd4f117.
 *  2. Exhaustively sweeps ALL 2^32 values of u for Q0(u)=s0(u)-u to compute:
 *       - EXACT full-root same-line probability P_full(dv) = Pr_{u~Unif}[same_line(Q0(u), dv)]
 *       - EXACT 1-root-flat same-line probability P_1root(dv) = (1/2^32) * sum_{g: K(g)>=1} 1[same_line(g, dv)]
 *     (ZERO uniformity approximation on Q0(W1)!)
 *  3. Runs exact 8-seed matched c101 SMC (seeds 1001..1008, N=1024, 2^21 rollouts/seed) drawing W10 from the
 *     exact multi-v distribution, reconstructs EVERY round-39 collision back to (W1, W2), and directly measures:
 *       - Exact p_tail(E_filt) linear mean & 99% Student-t LCB on T_multi_4 and T_multi_5
 *       - Exact empirical transfer ratio E[1[same_line(Q0(W1), dv)] | Coll] vs exact theoretical P_full(dv)
 *       - Exact empirical 1-root-flat transfer E[(1/K(Q0(W1))) * 1[same_line] | Coll] vs exact P_1root(dv)
 *
 * Build & Run (M3):
 *   clang -O3 -mcpu=apple-m3 -pthread -Wall -Wextra -Werror exp_r39_15a_cline_smc_and_exact.c -lm -o /tmp/r39_15a && /tmp/r39_15a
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
static inline u32 Q0(u32 u) { return s0(u) - u; }
static inline int inF8(u32 w)  { return (s0(w + 0x40000000u) - s0(w)) == 0x087ff000u; }
static inline int inF9(u32 w)  { return (s0(w + 0xf7801000u) - s0(w)) == 0x03010000u; }

static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

/* Exact P(same_line(x, x + dv, bmask)) for uniform x in Z_{2^32} */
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

/* Champion Spine Globals */
static u32 g_A0[22], g_A1[22], g_E0[22], g_E1[22], g_W0[18], g_W1[18];
static u32 g_a8, g_a7, g_e12, g_e11, g_c6, g_g10, g_req_b30;

static const u32 MASK4 = (1u<<14)|(1u<<15)|(1u<<21)|(1u<<24);          /* 0x0120c000 */
static const u32 MASK5 = (1u<<5)|(1u<<14)|(1u<<15)|(1u<<21)|(1u<<24);  /* 0x0120c020 */
static const u32 V_ANC = 0x0fd4f117u;
static const u32 V_TOP = 0x0fd4b117u;

static void init_champion(void) {
    const u32 CV_V2[8]={0xaa79ff87u,0x65c5bb49u,0xd0a84bfdu,0x90ccc398u,0xfac64fb6u,0x4ff7998au,0xb1af5ec5u,0xaa1ed4d5u};
    const u32 MX_V2[16]={0x8334d670u,0x3813877eu,0xf19d46d5u,0x77556fc4u,0x902f98c7u,0x0500282cu,0xa4235533u,0x9100e365u,
                         0xa76f5fe2u,0x5eb3226du,0xdd603088u,0x00a467b3u,0xa95af91eu,0xb06304adu,0x43660038u,0xd80d950fu};
    const u32 DL[16]={0,0,0,0,0,0,0,0, 0x40000000u,0xf7801000u,0xc0000000u,0x0601dcd4u,0xffefe800u,0,0,0};
    for (int i=0; i<16; i++) { g_W0[i]=MX_V2[i]; g_W1[i]=MX_V2[i]+DL[i]; }
    for (int i=16; i<18; i++) {
        g_W0[i]=s1(g_W0[i-2])+g_W0[i-7]+s0(g_W0[i-15])+g_W0[i-16];
        g_W1[i]=s1(g_W1[i-2])+g_W1[i-7]+s0(g_W1[i-15])+g_W1[i-16];
    }
    for (int j=0; j<4; j++) { g_A0[3-j]=g_A1[3-j]=CV_V2[j]; g_E0[3-j]=g_E1[3-j]=CV_V2[4+j]; }
    for (int r=0; r<18; r++) {
        int i=r+4;
        u32 e0=g_A0[i-4]+g_E0[i-4]+S1(g_E0[i-1])+CH(g_E0[i-1],g_E0[i-2],g_E0[i-3])+K39[r]+g_W0[r];
        g_A0[i]=e0-g_A0[i-4]+S0(g_A0[i-1])+MJ(g_A0[i-1],g_A0[i-2],g_A0[i-3]); g_E0[i]=e0;
        u32 e1=g_A1[i-4]+g_E1[i-4]+S1(g_E1[i-1])+CH(g_E1[i-1],g_E1[i-2],g_E1[i-3])+K39[r]+g_W1[r];
        g_A1[i]=e1-g_A1[i-4]+S0(g_A1[i-1])+MJ(g_A1[i-1],g_A1[i-2],g_A1[i-3]); g_E1[i]=e1;
    }
    u32 dA[22], dE[22];
    for (int i=0; i<22; i++) { dA[i]=g_A1[i]-g_A0[i]; dE[i]=g_E1[i]-g_E0[i]; }
    g_E0[17]=0xa87dbd19u; g_E0[16]=0xbc4a3994u; g_E0[15]=0xff00d825u; g_E0[14]=0x1e3b4ffdu;
    g_E0[13]=0x2c210e77u; g_E0[12]=0x91df32a8u; g_E0[11]=0x2862ed10u;
    for (int i=11; i<=17; i++) g_E1[i] = g_E0[i] + dE[i];
    for (int idx=17; idx>=11; idx--) {
        g_A0[idx-4]=g_E0[idx]-g_A0[idx]+S0(g_A0[idx-1])+MJ(g_A0[idx-1],g_A0[idx-2],g_A0[idx-3]);
        g_A1[idx-4]=(idx-4>=12)?(g_A0[idx-4]+dA[idx-4]):g_A0[idx-4];
    }
    for (int r=11; r<=17; r++) {
        int i=r+4;
        g_W0[r]=g_E0[i]-g_A0[i-4]-g_E0[i-4]-S1(g_E0[i-1])-CH(g_E0[i-1],g_E0[i-2],g_E0[i-3])-K39[r];
        g_W1[r]=g_E1[i]-g_A1[i-4]-g_E1[i-4]-S1(g_E1[i-1])-CH(g_E1[i-1],g_E1[i-2],g_E1[i-3])-K39[r];
    }
    g_a8=g_A0[8]; g_a7=g_A0[7]; g_e12=g_E0[12]; g_e11=g_E0[11];
    g_c6=g_A0[10]-S0(g_A0[9])-MJ(g_A0[9],g_A0[8],g_A0[7]);
    g_g10=g_E0[14]-g_A0[10]-g_c6-S1(g_E0[13])-CH(g_E0[13],g_E0[12],g_E0[11])-K39[10];
    g_req_b30=(g_e11>>30)&1u;
}

/* ==================== Part 1: Exact 2^32 Sweep of ALL Reachable v Classes ==================== */
/* Collect all distinct dv = s1 - s2 where s1, s2 in Span(MASK5) => at most 32*32 = 1024, actually <= 243 (3^5)! */
typedef struct { u32 v; u32 dv; u64 exact_T; u64 unif4, unif5; u64 q0_full4, q0_full5, q0_1r4, q0_1r5; } VEntry;
static VEntry g_vent[512];
static int g_nvent = 0;

/* Fast hash map from v -> index in g_vent */
#define VH_SZ 2048
static u32 g_vhk[VH_SZ];
static int g_vhv[VH_SZ];

static void init_reachable_vs(void) {
    /* Every v reachable in MASK5 has v - V_ANC = sum_{b in B5} e_b * 2^b with e_b in {-1, 0, +1} -> 3^5 = 243 values! */
    const int bits5[5] = {5, 14, 15, 21, 24};
    for (int i = 0; i < VH_SZ; i++) g_vhv[i] = -1;
    for (int m = 0; m < 243; m++) {
        int t = m; u32 dv = 0;
        for (int j = 0; j < 5; j++) {
            int d = (t % 3) - 1; t /= 3;
            if (d == 1) dv += (1u << bits5[j]);
            else if (d == -1) dv -= (1u << bits5[j]);
        }
        u32 v = V_ANC + dv;
        u32 h = (v * 2654435761u) & (VH_SZ - 1);
        while (g_vhv[h] != -1 && g_vhk[h] != v) h = (h + 1) & (VH_SZ - 1);
        if (g_vhv[h] == -1) {
            int idx = g_nvent++;
            g_vhk[h] = v; g_vhv[h] = idx;
            memset(&g_vent[idx], 0, sizeof(VEntry));
            g_vent[idx].v = v; g_vent[idx].dv = dv;
            g_vent[idx].unif4 = count_same_line_unif(dv, MASK4);
            g_vent[idx].unif5 = count_same_line_unif(dv, MASK5);
        }
    }
}

typedef struct { int tid, nt; u64 cnt[512]; u64 tot_valid; } A2Arg;
static void *a2_sweep_thr(void *arg) {
    A2Arg *a = (A2Arg *)arg;
    memset(a->cnt, 0, sizeof(a->cnt));
    a->tot_valid = 0;
    u64 lo = ((u64)a->tid * (1ULL << 32)) / (u64)a->nt;
    u64 hi = ((u64)(a->tid + 1) * (1ULL << 32)) / (u64)a->nt;
    const u32 a8=g_a8, a7=g_a7, e12=g_e12, e11=g_e11, c6=g_c6, g10=g_g10, rb=g_req_b30;
    for (u64 x = lo; x < hi; x++) {
        u32 a2 = (u32)x, e10 = a2 + c6;
        if (((e10 >> 30) & 1u) != rb) continue;
        u32 w10 = g10 - a2;
        if ((s0(w10 + 0xC0000000u) - s0(w10)) != 0x087ff000u) continue;
        a->tot_valid++;
        u32 v = MJ(a8, a7, a2) - CH(e12, e11, e10);
        u32 h = (v * 2654435761u) & (VH_SZ - 1);
        while (g_vhv[h] != -1) {
            if (g_vhk[h] == v) { a->cnt[g_vhv[h]]++; break; }
            h = (h + 1) & (VH_SZ - 1);
        }
    }
    return NULL;
}

/* ==================== Part 2: Exact 2^32 Q0 Multiplicity & Exact Q0-Weighted same_line ==================== */
static uint8_t *g_K = NULL; /* 2 GiB packed nibbles for K(g) = |Q0^{-1}(g)|! */
static inline u32 get_K(u32 g) {
    uint8_t b = g_K[g >> 1];
    return (g & 1u) ? (u32)(b >> 4) : (u32)(b & 0xFu);
}

typedef struct { int tid, nt; u64 f4[512], f5[512], r4[512], r5[512]; } Q0Arg;
static uint8_t *g_tmpK = NULL;
static void *q0_cnt_thr(void *arg) {
    Q0Arg *qa = (Q0Arg *)arg;
    u64 lo = ((u64)qa->tid * (1ULL << 32)) / (u64)qa->nt;
    u64 hi = ((u64)(qa->tid + 1) * (1ULL << 32)) / (u64)qa->nt;
    for (u64 u = lo; u < hi; u++) __atomic_fetch_add(&g_tmpK[Q0((u32)u)], 1u, __ATOMIC_RELAXED);
    return NULL;
}
/* List of only the non-zero-T reachable v entries to speed up exact Q0 sweep */
static int g_nz_idx[512];
static int g_nnz = 0;

static void *q0_sl_thr(void *arg) {
    Q0Arg *qa = (Q0Arg *)arg;
    memset(qa->f4, 0, sizeof(qa->f4)); memset(qa->f5, 0, sizeof(qa->f5));
    memset(qa->r4, 0, sizeof(qa->r4)); memset(qa->r5, 0, sizeof(qa->r5));
    u64 lo = ((u64)qa->tid * (1ULL << 32)) / (u64)qa->nt;
    u64 hi = ((u64)(qa->tid + 1) * (1ULL << 32)) / (u64)qa->nt;
    const u32 nm4 = ~MASK4, nm5 = ~MASK5;
    u32 dvs[512]; int has4[512];
    for (int j = 0; j < g_nnz; j++) {
        dvs[j] = g_vent[g_nz_idx[j]].dv;
        has4[j] = (g_vent[g_nz_idx[j]].unif4 > 0);
    }
    for (u64 gx = lo; gx < hi; gx++) {
        u32 g = (u32)gx;
        u32 k = get_K(g);
        if (k == 0u) continue;
        for (int j = 0; j < g_nnz; j++) {
            u32 g0 = g + dvs[j];
            u32 diff = g0 ^ g;
            if ((diff & nm5) == 0u) {
                qa->f5[j] += k;
                qa->r5[j] += 1u;
                if (has4[j] && (diff & nm4) == 0u) {
                    qa->f4[j] += k;
                    qa->r4[j] += 1u;
                }
            }
        }
    }
    return NULL;
}

/* ==================== Part 3: Exact 8-Seed Matched c101 SMC ==================== */
typedef struct { u64 rs[4]; } Rng;
static inline u64 rotl64(u64 x, int k) { return (x << k) | (x >> (64 - k)); }
static inline u64 nxt(Rng *r) {
    u64 res = rotl64(r->rs[1]*5, 7)*9, t = r->rs[1]<<17;
    r->rs[2]^=r->rs[0]; r->rs[3]^=r->rs[1]; r->rs[1]^=r->rs[2]; r->rs[0]^=r->rs[3];
    r->rs[2]^=t; r->rs[3]=rotl64(r->rs[3], 45); return res;
}
static void seed_rng(Rng *r, u64 s) {
    for (int i=0; i<4; i++) {
        s+=0x9e3779b97f4a7c15ULL; u64 z=s;
        z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; r->rs[i]=z^(z>>31);
    }
}
static inline u32 r32(Rng *r) { return (u32)(nxt(r) >> 32); }

typedef struct { u32 A[2][43], E[2][43], W[2][39]; } St;
#define AA(s,m,i) (s)->A[m][(i)+4]
#define EE(s,m,i) (s)->E[m][(i)+4]
static u32 pat8[2048], pat9[4096];
static int n_pat8=0, n_pat9=0;
static St g_st_start;

/* Store exact (w10, dv) pairs for ALL a2 in V4 (and V5) sampled uniformly! */
typedef struct { u32 w10; u32 dv; } W10Rec;
static W10Rec *g_pool4 = NULL, *g_pool5 = NULL;
static u64 g_npool4 = 0, g_npool5 = 0;

/* Collect exact a2 pool for V4 (exact_T > 0 && unif4 > 0) and V5 (exact_T > 0 && unif5 > 0) */
typedef struct { int tid, nt; W10Rec *p4, *p5; u64 n4, n5, c4, c5; } PoolArg;
static uint8_t g_in4[512], g_in5[512];

static void *collect_pool_thr(void *arg) {
    PoolArg *pa = (PoolArg *)arg;
    pa->c4 = 1<<20; pa->c5 = 1<<20;
    pa->p4 = (W10Rec *)malloc(pa->c4 * sizeof(W10Rec));
    pa->p5 = (W10Rec *)malloc(pa->c5 * sizeof(W10Rec));
    pa->n4 = pa->n5 = 0;
    u64 lo = ((u64)pa->tid * (1ULL << 32)) / (u64)pa->nt;
    u64 hi = ((u64)(pa->tid + 1) * (1ULL << 32)) / (u64)pa->nt;
    const u32 a8=g_a8, a7=g_a7, e12=g_e12, e11=g_e11, c6=g_c6, g10=g_g10, rb=g_req_b30;
    for (u64 x = lo; x < hi; x++) {
        u32 a2 = (u32)x, e10 = a2 + c6;
        if (((e10 >> 30) & 1u) != rb) continue;
        u32 w10 = g10 - a2;
        if ((s0(w10 + 0xC0000000u) - s0(w10)) != 0x087ff000u) continue;
        u32 v = MJ(a8, a7, a2) - CH(e12, e11, e10);
        u32 h = (v * 2654435761u) & (VH_SZ - 1);
        while (g_vhv[h] != -1) {
            if (g_vhk[h] == v) {
                int idx = g_vhv[h];
                u32 dv = v - V_ANC;
                if (g_in4[idx]) {
                    if (pa->n4 == pa->c4) { pa->c4 *= 2; pa->p4 = (W10Rec *)realloc(pa->p4, pa->c4 * sizeof(W10Rec)); }
                    pa->p4[pa->n4++] = (W10Rec){w10, dv};
                }
                if (g_in5[idx]) {
                    if (pa->n5 == pa->c5) { pa->c5 *= 2; pa->p5 = (W10Rec *)realloc(pa->p5, pa->c5 * sizeof(W10Rec)); }
                    pa->p5[pa->n5++] = (W10Rec){w10, dv};
                }
                break;
            }
            h = (h + 1) & (VH_SZ - 1);
        }
    }
    return NULL;
}

static void step_r(St *s, int i) {
    for (int m=0; m<2; m++) {
        u32 a=AA(s,m,i-1),b=AA(s,m,i-2),c=AA(s,m,i-3),d=AA(s,m,i-4);
        u32 e=EE(s,m,i-1),f=EE(s,m,i-2),g=EE(s,m,i-3),h=EE(s,m,i-4);
        u32 T1=h+S1(e)+CH(e,f,g)+K39[i]+s->W[m][i];
        EE(s,m,i)=d+T1; AA(s,m,i)=T1+S0(a)+MJ(a,b,c);
    }
}
static void sched_r(St *s, int i) {
    for (int m=0; m<2; m++) s->W[m][i]=s1(s->W[m][i-2])+s->W[m][i-7]+s0(s->W[m][i-15])+s->W[m][i-16];
}

static const u32 MA_M[6]={0x40000000,0,0,0,0,0}, MA_V[6]={0x40000000,0,0,0,0,0}, MA_D[6]={0x40000000,0,0,0,0,0};
static const u32 ME_M[6]={0x80829c01,0x00080020,0x03010000,0,0x40000000,0x40000000};
static const u32 ME_V[6]={0x00020000,0x00080000,0x03010000,0,0x40000000,0x00000000};
static const u32 ME_D[6]={0x00000000,0x00080020,0x03010000,0,0x40000000,0x00000000};

static inline int check_lin18(const St *s, u32 ax, u32 ex) {
    u32 a17=AA(s,0,17), e17=EE(s,0,17);
    if ((((a17>>16)^(ax>>16))&1)!=0) return 0; if ((((a17>>24)^(ax>>24))&1)!=0) return 0;
    if ((((a17>>26)^(ax>>26))&1)!=0) return 0; if ((((a17>>30)^(ax>>30))&1)!=0) return 0;
    if ((((ax>>10)^(a17>>21))&1)!=0) return 0; if ((((ax>>7)^(ax>>19))&1)!=1) return 0;
    if ((((ax>>9)^(ax>>18))&1)!=1) return 0;  if ((((e17>>5)^(ex>>5))&1)!=0) return 0;
    if ((((e17>>19)^(ex>>19))&1)!=0) return 0; return 1;
}

typedef struct {
    u64 seed; int mode; /* 4 or 5 */
    double q_unw, q_line_full, q_line_1r;
    u64 succ, sl_hits;
    double w_1r_sum;
} SmcArg;

static void *smc_thr(void *arg) {
    SmcArg *jb = (SmcArg *)arg;
    const int N = 1024;
    Rng rng; seed_rng(&rng, jb->seed);
    St *cur=(St*)malloc(N*sizeof(St)), *nx=(St*)malloc(N*sizeof(St));
    for (int i=0; i<N; i++) cur[i] = g_st_start;
    double lv[6]={0};
    u32 *p_CE0=(u32*)malloc(N*4),*p_CE1=(u32*)malloc(N*4),*p_CA0=(u32*)malloc(N*4),*p_CA1=(u32*)malloc(N*4),*p_dsch=(u32*)malloc(N*4);
    for (int r=18; r<=23; r++) {
        int ri=r-18;
        for (int i=0; i<N; i++) {
            St *s=&cur[i];
            u32 dsch=(s1(s->W[1][r-2])+s->W[1][r-7]+s0(s->W[1][r-15])+s->W[1][r-16])
                    -(s1(s->W[0][r-2])+s->W[0][r-7]+s0(s->W[0][r-15])+s->W[0][r-16]);
            p_dsch[i]=dsch;
            u32 T1_0=EE(s,0,r-4)+S1(EE(s,0,r-1))+CH(EE(s,0,r-1),EE(s,0,r-2),EE(s,0,r-3))+K39[r];
            u32 T1_1=EE(s,1,r-4)+S1(EE(s,1,r-1))+CH(EE(s,1,r-1),EE(s,1,r-2),EE(s,1,r-3))+K39[r];
            u32 T2_0=S0(AA(s,0,r-1))+MJ(AA(s,0,r-1),AA(s,0,r-2),AA(s,0,r-3));
            u32 T2_1=S0(AA(s,1,r-1))+MJ(AA(s,1,r-1),AA(s,1,r-2),AA(s,1,r-3));
            p_CE0[i]=AA(s,0,r-4)+T1_0; p_CE1[i]=AA(s,1,r-4)+T1_1+dsch;
            p_CA0[i]=T1_0+T2_0;        p_CA1[i]=T1_1+T2_1+dsch;
        }
        int got=0; u64 tries=0;
        while (got < N) {
            tries++;
            int idx=(int)(nxt(&rng)%(u64)N);
            if (p_dsch[idx]!=0) continue;
            u32 ex=(r32(&rng)&~ME_M[ri])|ME_V[ri], wx=ex-p_CE0[idx], ey=p_CE1[idx]+wx;
            if ((ex^ey)!=ME_D[ri]) continue;
            u32 ax=p_CA0[idx]+wx, ay=p_CA1[idx]+wx;
            if ((ax&MA_M[ri])!=MA_V[ri] || (ax^ay)!=MA_D[ri]) continue;
            if (r==18 && !check_lin18(&cur[idx], ax, ex)) continue;
            if (r<23) {
                int nr=r+1; St *s=&cur[idx];
                u32 dsch_nx=(s1(s->W[1][nr-2])+s->W[1][nr-7]+s0(s->W[1][nr-15])+s->W[1][nr-16])
                           -(s1(s->W[0][nr-2])+s->W[0][nr-7]+s0(s->W[0][nr-15])+s->W[0][nr-16]);
                if (dsch_nx!=0) continue;
                u32 t1_0=EE(s,0,nr-4)+S1(ex)+CH(ex,EE(s,0,nr-2),EE(s,0,nr-3));
                u32 t1_1=EE(s,1,nr-4)+S1(ey)+CH(ey,EE(s,1,nr-2),EE(s,1,nr-3));
                u32 t2_0=S0(ax)+MJ(ax,AA(s,0,nr-2),AA(s,0,nr-3));
                u32 t2_1=S0(ay)+MJ(ay,AA(s,1,nr-2),AA(s,1,nr-3));
                u32 de_nx=(AA(s,1,nr-4)+t1_1)-(AA(s,0,nr-4)+t1_0), da_nx=(t1_1+t2_1)-(t1_0+t2_0);
                if (da_nx!=0) continue;
                if (nr==19 && de_nx!=0xfff80020u) continue;
                if (nr==20 && de_nx!=0xfcff0000u) continue;
                if (nr==21 && de_nx!=0u) continue;
                if (nr==22 && de_nx!=0xc0000000u) continue;
                if (nr==23 && de_nx!=0u) continue;
            }
            St s=cur[idx]; s.W[0][r]=wx; s.W[1][r]=wx;
            EE(&s,0,r)=ex; EE(&s,1,r)=ey; AA(&s,0,r)=ax; AA(&s,1,r)=ay; nx[got++]=s;
        }
        lv[ri]=log2((double)(N-1)/(double)(tries-1))-(double)__builtin_popcount(ME_M[ri]);
        St *tmp=cur; cur=nx; nx=tmp;
    }
    free(p_CE0); free(p_CE1); free(p_CA0); free(p_CA1); free(p_dsch);

    const W10Rec *pool = (jb->mode == 4) ? g_pool4 : g_pool5;
    const u64 npool = (jb->mode == 4) ? g_npool4 : g_npool5;
    const u32 nmask = (jb->mode == 4) ? ~MASK4 : ~MASK5;
    u64 prop = (u64)N * 2048ULL, succ = 0, sl_hits = 0;
    double w_1r = 0.0;
    const u32 MASK8=0xCC19E60Cu, MASK9=0xF9983C0Fu;

    for (u64 k=0; k<prop; k++) {
        St s = cur[k % (u64)N];
        u32 w8 = pat8[nxt(&rng)%(u64)n_pat8] | (r32(&rng)&~MASK8);
        u32 w9 = pat9[nxt(&rng)%(u64)n_pat9] | (r32(&rng)&~MASK9);
        W10Rec wr = pool[nxt(&rng) % npool];
        s.W[0][8]=w8;     s.W[1][8]=w8+0x40000000u;
        s.W[0][9]=w9;     s.W[1][9]=w9+0xf7801000u;
        s.W[0][10]=wr.w10; s.W[1][10]=wr.w10+0xc0000000u;
        for (int r=24; r<39; r++) { sched_r(&s,r); step_r(&s,r); }
        int eq=1;
        for (int i=35; i<39; i++) if (AA(&s,0,i)!=AA(&s,1,i) || EE(&s,0,i)!=EE(&s,1,i)) { eq=0; break; }
        if (eq) {
            succ++;
            /* EXACT backward recovery of W0[1] from (W0[8..23])! */
            u32 W0[18];
            for (int r=8; r<=17; r++) W0[r] = s.W[0][r];
            W0[7] = s.W[0][23] - s1(s.W[0][21]) - W0[16] - s0(W0[8]);
            W0[6] = s.W[0][22] - s1(s.W[0][20]) - W0[15] - s0(W0[7]);
            W0[5] = s.W[0][21] - s1(s.W[0][19]) - W0[14] - s0(W0[6]);
            W0[4] = s.W[0][20] - s1(s.W[0][18]) - W0[13] - s0(W0[5]);
            W0[3] = s.W[0][19] - s1(W0[17])     - W0[12] - s0(W0[4]);
            W0[2] = s.W[0][18] - s1(W0[16])     - W0[11] - s0(W0[3]);
            W0[1] = W0[17]     - s1(W0[15])     - W0[10] - s0(W0[2]);
            u32 g1 = Q0(W0[1]);
            u32 k1 = get_K(g1);
            if (k1 == 0u) { fprintf(stderr, "FATAL k1=0!\n"); exit(1); }
            /* Exact check: does Q0(W1) lie in the SAME cache line as g0 = Q0(W1) + dv? */
            if ((((g1 + wr.dv) ^ g1) & nmask) == 0u) {
                sl_hits++;
                w_1r += 1.0 / (double)k1;
            }
        }
    }
    double pref = lv[0]+lv[1]+lv[2]+lv[3]+lv[4]+lv[5];
    double p_pref = exp2(pref);
    jb->succ = succ; jb->sl_hits = sl_hits; jb->w_1r_sum = w_1r;
    jb->q_unw       = p_pref * ((double)succ    / (double)prop);
    jb->q_line_full = p_pref * ((double)sl_hits / (double)prop);
    jb->q_line_1r   = p_pref * (w_1r            / (double)prop);
    free(cur); free(nx);
    return NULL;
}

static void summarize_smc(const char *tag, int mode, double exact_T_pool, double exact_T_eff_full, double exact_T_eff_1r) {
    pthread_t th[8]; SmcArg ja[8];
    for (int s=0; s<8; s++) { ja[s].seed = 1001ULL + (u64)s; ja[s].mode = mode; pthread_create(&th[s], NULL, smc_thr, &ja[s]); }
    double m_unw=0, m_full=0, m_1r=0; u64 tot_succ=0, tot_sl=0; double tot_w1r=0;
    for (int s=0; s<8; s++) {
        pthread_join(th[s], NULL);
        m_unw += ja[s].q_unw; m_full += ja[s].q_line_full; m_1r += ja[s].q_line_1r;
        tot_succ += ja[s].succ; tot_sl += ja[s].sl_hits; tot_w1r += ja[s].w_1r_sum;
    }
    m_unw /= 8.0; m_full /= 8.0; m_1r /= 8.0;
    double v_unw=0, v_full=0, v_1r=0;
    for (int s=0; s<8; s++) {
        double du=ja[s].q_unw-m_unw, df=ja[s].q_line_full-m_full, dr=ja[s].q_line_1r-m_1r;
        v_unw += du*du; v_full += df*df; v_1r += dr*dr;
    }
    const double t99 = 2.99795; /* Student-t 99% one-sided df=7 */
    double se_unw  = sqrt(v_unw/7.0)/sqrt(8.0),  lcb_unw  = m_unw  - t99*se_unw;
    double se_full = sqrt(v_full/7.0)/sqrt(8.0), lcb_full = m_full - t99*se_full;
    double se_1r   = sqrt(v_1r/7.0)/sqrt(8.0),   lcb_1r   = m_1r   - t99*se_1r;

    double emp_sl_ratio = (double)tot_sl / (double)tot_succ;
    double th_sl_ratio  = exact_T_eff_full / exact_T_pool;
    double emp_1r_ratio = tot_w1r / (double)tot_succ;
    double th_1r_ratio  = exact_T_eff_1r / exact_T_pool;

    double p_f8f9 = (9.0/128.0) * (65.0/4096.0);
    /* Direct SMC total per-line collision probability = p_f8f9 * (|T_pool|/2^32) * q_line! */
    double p_tot_full = p_f8f9 * (exact_T_pool / 4294967296.0) * m_full;
    double p_lcb_full = p_f8f9 * (exact_T_pool / 4294967296.0) * lcb_full;
    double p_tot_1r   = p_f8f9 * (exact_T_pool / 4294967296.0) * m_1r;
    double p_lcb_1r   = p_f8f9 * (exact_T_pool / 4294967296.0) * lcb_1r;

    printf("\n=== 8-SEED MATCHED c101 SMC: %s ===\n", tag);
    printf("  Total real 39-step collisions reconstructed: %llu (same_line hits=%llu)\n",
           (unsigned long long)tot_succ, (unsigned long long)tot_sl);
    printf("  Unweighted p_tail(E_filt) on T_pool : 2^%.4f (99%% LCB 2^%.4f) [vs V2 baseline 2^-74.3138]\n",
           log2(m_unw), log2(lcb_unw));
    printf("  Direct same_line transfer ratio     : empirical %.6f vs exact Q0 theory %.6f (ratio = %.4f)\n",
           emp_sl_ratio, th_sl_ratio, emp_sl_ratio / th_sl_ratio);
    printf("  Direct 1-root-flat transfer ratio   : empirical %.6f vs exact Q0 theory %.6f (ratio = %.4f)\n",
           emp_1r_ratio, th_1r_ratio, emp_1r_ratio / th_1r_ratio);
    printf("  DIRECT SMC TOTAL (FULL-ROOT per a0) : 2^%.4f (99%% LCB 2^%.4f)  [gain vs 2^95.6007: %+.3fb]\n",
           -log2(p_tot_full), -log2(p_lcb_full), 95.6007 + log2(p_tot_full));
    printf("  DIRECT SMC TOTAL (1-ROOT-FLAT / a0) : 2^%.4f (99%% LCB 2^%.4f)  [gain vs 2^95.6007: %+.3fb]\n",
           -log2(p_tot_1r), -log2(p_lcb_1r), 95.6007 + log2(p_tot_1r));
}

int main(void) {
    int nt = 8;
    double t0 = now_sec();
    init_champion();
    init_reachable_vs();
    printf("[15a] Initialized champion spine | %d reachable v candidates in Span(B5)\n", g_nvent);

    /* Part 1: Exact 2^32 a2 sweep */
    pthread_t th[16]; A2Arg aa[16];
    for (int t=0; t<nt; t++) { aa[t].tid=t; aa[t].nt=nt; pthread_create(&th[t], NULL, a2_sweep_thr, &aa[t]); }
    u64 tot_valid_a2 = 0;
    for (int t=0; t<nt; t++) {
        pthread_join(th[t], NULL);
        tot_valid_a2 += aa[t].tot_valid;
        for (int j=0; j<g_nvent; j++) g_vent[j].exact_T += aa[t].cnt[j];
    }
    g_nnz = 0;
    for (int j=0; j<g_nvent; j++) if (g_vent[j].exact_T > 0) g_nz_idx[g_nnz++] = j;
    printf("[15a] Part 1 exact 2^32 a2 sweep in %.2fs | total valid (e10_b30 & F10) a2 = %llu | non-empty v in Span(B5) = %d\n",
           now_sec()-t0, (unsigned long long)tot_valid_a2, g_nnz);
    for (int j=0; j<g_nvent; j++) if (g_vent[j].v == V_TOP) {
        printf("[15a] Sanity check |T(0x%08x)| = %llu (expected 1,504,512)\n", V_TOP, (unsigned long long)g_vent[j].exact_T);
        if (g_vent[j].exact_T != 1504512ULL) { fprintf(stderr, "FATAL T mismatch!\n"); exit(1); }
    }

    /* Part 2: Exact 2^32 Q0 multiplicity + exact Q0-weighted same_line counts */
    double t1 = now_sec();
    g_tmpK = (uint8_t *)calloc(1ULL << 32, 1);
    g_K = (uint8_t *)malloc(1ULL << 31);
    Q0Arg qa[16];
    for (int t=0; t<nt; t++) { qa[t].tid=t; qa[t].nt=nt; pthread_create(&th[t], NULL, q0_cnt_thr, &qa[t]); }
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);
    for (u64 i=0; i<(1ULL<<31); i++) g_K[i] = (uint8_t)((g_tmpK[2*i] & 0xFu) | ((g_tmpK[2*i+1] & 0xFu) << 4));
    free(g_tmpK); g_tmpK = NULL;

    for (int t=0; t<nt; t++) { qa[t].tid=t; qa[t].nt=nt; pthread_create(&th[t], NULL, q0_sl_thr, &qa[t]); }
    for (int t=0; t<nt; t++) {
        pthread_join(th[t], NULL);
        for (int j=0; j<g_nnz; j++) {
            VEntry *ve = &g_vent[g_nz_idx[j]];
            ve->q0_full4 += qa[t].f4[j]; ve->q0_full5 += qa[t].f5[j];
            ve->q0_1r4   += qa[t].r4[j]; ve->q0_1r5   += qa[t].r5[j];
        }
    }
    printf("[15a] Part 2 exact 2^32 Q0-weighted same_line audit in %.2fs!\n", now_sec()-t1);

    /* Summarize exact numbers & threshold ablations */
    u64 threshs[4] = {0, 50000, 100000, 200000};
    double full4_all=0, r1_4_all=0, pool4_all=0;
    double full5_all=0, r1_5_all=0, pool5_all=0;
    printf("\n=== EXACT 2^32 RATIONAL MULTI-v CACHE-LINE MASS (vs single |T|=1,504,512) ===\n");
    for (int ti = 0; ti < 4; ti++) {
        u64 thr = threshs[ti];
        double u4=0, f4=0, r4=0, p4=0, s4=0;
        double u5=0, f5=0, r5=0, p5=0, s5=0;
        int n4=0, n5=0;
        for (int j=0; j<g_nvent; j++) {
            VEntry *ve = &g_vent[j];
            if (ve->exact_T < thr) continue;
            if (ve->unif4 > 0) {
                n4++; p4 += (double)ve->exact_T;
                u4 += (double)ve->exact_T * ((double)ve->unif4 / 4294967296.0);
                f4 += (double)ve->exact_T * ((double)ve->q0_full4 / 4294967296.0);
                r4 += (double)ve->exact_T * ((double)ve->q0_1r4   / 4294967296.0);
                s4 += (double)ve->unif4 / 4294967296.0;
            }
            if (ve->unif5 > 0) {
                n5++; p5 += (double)ve->exact_T;
                u5 += (double)ve->exact_T * ((double)ve->unif5 / 4294967296.0);
                f5 += (double)ve->exact_T * ((double)ve->q0_full5 / 4294967296.0);
                r5 += (double)ve->exact_T * ((double)ve->q0_1r5   / 4294967296.0);
                s5 += (double)ve->unif5 / 4294967296.0;
            }
        }
        if (ti == 0) { full4_all=f4; r1_4_all=r4; pool4_all=p4; full5_all=f5; r1_5_all=r5; pool5_all=p5; }
        printf("  [k=4, thr>=%6llu] n_v=%2d avg_slots=%5.2f/16 | unif=%.0f | Q0_EXACT_FULL=%.0f (%.3fx, %+.3fb) | Q0_1ROOT=%.0f (%.3fx, %+.3fb)\n",
               (unsigned long long)thr, n4, s4, u4, f4, f4/1504512.0, log2(f4/1504512.0), r4, r4/1504512.0, log2(r4/1504512.0));
        printf("  [k=5, thr>=%6llu] n_v=%2d avg_slots=%5.2f/32 | unif=%.0f | Q0_EXACT_FULL=%.0f (%.3fx, %+.3fb) | Q0_1ROOT=%.0f (%.3fx, %+.3fb)\n",
               (unsigned long long)thr, n5, s5, u5, f5, f5/1504512.0, log2(f5/1504512.0), r5, r5/1504512.0, log2(r5/1504512.0));
    }

    /* Part 3: Collect exact W10 pools for V4 & V5 and run 8-seed matched c101 SMC! */
    double t2 = now_sec();
    for (int j=0; j<g_nvent; j++) {
        g_in4[j] = (g_vent[j].exact_T > 0 && g_vent[j].unif4 > 0);
        g_in5[j] = (g_vent[j].exact_T > 0 && g_vent[j].unif5 > 0);
    }
    PoolArg pa[16];
    for (int t=0; t<nt; t++) { pa[t].tid=t; pa[t].nt=nt; pthread_create(&th[t], NULL, collect_pool_thr, &pa[t]); }
    for (int t=0; t<nt; t++) { pthread_join(th[t], NULL); g_npool4 += pa[t].n4; g_npool5 += pa[t].n5; }
    g_pool4 = (W10Rec *)malloc(g_npool4 * sizeof(W10Rec));
    g_pool5 = (W10Rec *)malloc(g_npool5 * sizeof(W10Rec));
    u64 o4=0, o5=0;
    for (int t=0; t<nt; t++) {
        memcpy(g_pool4 + o4, pa[t].p4, pa[t].n4 * sizeof(W10Rec)); o4 += pa[t].n4; free(pa[t].p4);
        memcpy(g_pool5 + o5, pa[t].p5, pa[t].n5 * sizeof(W10Rec)); o5 += pa[t].n5; free(pa[t].p5);
    }
    printf("\n[15a] Collected exact W10 pools in %.2fs | |pool4|=%llu | |pool5|=%llu\n",
           now_sec()-t2, (unsigned long long)g_npool4, (unsigned long long)g_npool5);

    /* Init c101 starting state & pat8/pat9 */
    memset(&g_st_start, 0, sizeof(g_st_start));
    for (int i=0; i<22; i++) { g_st_start.A[0][i]=g_A0[i]; g_st_start.A[1][i]=g_A1[i]; g_st_start.E[0][i]=g_E0[i]; g_st_start.E[1][i]=g_E1[i]; }
    for (int r=0; r<18; r++) { g_st_start.W[0][r]=g_W0[r]; g_st_start.W[1][r]=g_W1[r]; }
    const u32 M8=0xCC19E60Cu, M9=0xF9983C0Fu;
    int b8[16], nb8=0, b9[20], nb9=0;
    for (int b=0; b<32; b++) { if ((M8>>b)&1) b8[nb8++]=b; if ((M9>>b)&1) b9[nb9++]=b; }
    for (u32 m=0; m<(1u<<nb8); m++) {
        u32 w=0; for (int j=0; j<nb8; j++) if ((m>>j)&1) w|=(1u<<b8[j]);
        if (inF8(w)) pat8[n_pat8++]=w;
    }
    for (u32 m=0; m<(1u<<nb9); m++) {
        u32 w=0; for (int j=0; j<nb9; j++) if ((m>>j)&1) w|=(1u<<b9[j]);
        if (inF9(w)) pat9[n_pat9++]=w;
    }

    summarize_smc("k=4 (16-slot bits [14,15,21,24], anc=0x0fd4f117)", 4, pool4_all, full4_all, r1_4_all);
    summarize_smc("k=5 (32-slot bits [5,14,15,21,24], anc=0x0fd4f117)", 5, pool5_all, full5_all, r1_5_all);

    printf("\n[15a] Total runtime: %.2fs\n", now_sec() - t0);
    free(g_K); free(g_pool4); free(g_pool5);
    return 0;
}
