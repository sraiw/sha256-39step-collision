/*
 * exp_r39_9a_bernoulli_smc_and_bench.c — Exact Bernoulli Dual-Q0 (B=1, s_max=1 IDENTICALLY!)
 * Exact Weighted c101 8-Seed SMC + Real 18.25 GiB M1 Max CSR Benchmark (B=1 Bernoulli, B=16, B=32, B=64)!
 *
 * Key breakthrough:
 *  - Standard B=16 full-root enumeration has s_max = 16 * 14^2 = 3,136 (+11.61 bits worst-case gap).
 *  - Randomized 1-root Bernoulli Dual-Q0 (A_ber): for each fresh CV and 1 random a0 (B=1),
 *    pick AT MOST ONE uniform random root w1 in Q0^{-1}(g16) and AT MOST ONE uniform random root
 *    w2 in Q0^{-1}(g17) (batched across 16 independent CVs for prefetch MLP!).
 *    Then N_coll(entry) in {0, 1} is strictly BERNOULLI (s_max = 1, ZERO clustering gap!!),
 *    and its EXACT collision probability is:
 *       Pr[Z = 1] = p_prefix * E[ 1[Coll] / (K(Q0(W1)) * K(Q0(W2))) ]
 *    which we measure DIRECTLY (zero independence assumptions!) inside the 8-seed c101 SMC using
 *    the exact 2^32 K(g) table!
 *  - Also benchmarks B=32 and B=64 2-stage prefetched full-root modes for expected collision speed!
 *
 * Build on M1 Max:
 *   clang -O3 -mcpu=apple-m1 -Wall -Wextra -pthread exp_r39_9a_bernoulli_smc_and_bench.c -lm -o r39_ber_bench
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#ifdef __ARM_FEATURE_SHA2
#include <arm_neon.h>
#endif

typedef uint32_t u32;
typedef uint64_t u64;

static const u32 IV256[8] = {
    0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
    0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
};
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

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

#define RND(a,b,c,d,e,f,g,h,k,w) do { \
    u32 _t1 = (h) + S1(e) + CH(e,f,g) + (k) + (w); \
    u32 _t2 = S0(a) + MJ(a,b,c); \
    (d) += _t1; (h) = _t1 + _t2; \
} while (0)
#define WEXP(i) (W[(i)&15] += s1(W[((i)-2)&15]) + W[((i)-7)&15] + s0(W[((i)-15)&15]))

__attribute__((noinline))
static void compress39_scalar_unrolled(const u32 iv[8], const u32 msg[16], u32 out[8]) {
    u32 W[16];
    for (int i = 0; i < 16; i++) W[i] = msg[i];
    u32 a=iv[0],b=iv[1],c=iv[2],d=iv[3],e=iv[4],f=iv[5],g=iv[6],h=iv[7];
    RND(a,b,c,d,e,f,g,h,K39[ 0],W[ 0]); RND(h,a,b,c,d,e,f,g,K39[ 1],W[ 1]);
    RND(g,h,a,b,c,d,e,f,K39[ 2],W[ 2]); RND(f,g,h,a,b,c,d,e,K39[ 3],W[ 3]);
    RND(e,f,g,h,a,b,c,d,K39[ 4],W[ 4]); RND(d,e,f,g,h,a,b,c,K39[ 5],W[ 5]);
    RND(c,d,e,f,g,h,a,b,K39[ 6],W[ 6]); RND(b,c,d,e,f,g,h,a,K39[ 7],W[ 7]);
    RND(a,b,c,d,e,f,g,h,K39[ 8],W[ 8]); RND(h,a,b,c,d,e,f,g,K39[ 9],W[ 9]);
    RND(g,h,a,b,c,d,e,f,K39[10],W[10]); RND(f,g,h,a,b,c,d,e,K39[11],W[11]);
    RND(e,f,g,h,a,b,c,d,K39[12],W[12]); RND(d,e,f,g,h,a,b,c,K39[13],W[13]);
    RND(c,d,e,f,g,h,a,b,K39[14],W[14]); RND(b,c,d,e,f,g,h,a,K39[15],W[15]);
    RND(a,b,c,d,e,f,g,h,K39[16],WEXP(16)); RND(h,a,b,c,d,e,f,g,K39[17],WEXP(17));
    RND(g,h,a,b,c,d,e,f,K39[18],WEXP(18)); RND(f,g,h,a,b,c,d,e,K39[19],WEXP(19));
    RND(e,f,g,h,a,b,c,d,K39[20],WEXP(20)); RND(d,e,f,g,h,a,b,c,K39[21],WEXP(21));
    RND(c,d,e,f,g,h,a,b,K39[22],WEXP(22)); RND(b,c,d,e,f,g,h,a,K39[23],WEXP(23));
    RND(a,b,c,d,e,f,g,h,K39[24],WEXP(24)); RND(h,a,b,c,d,e,f,g,K39[25],WEXP(25));
    RND(g,h,a,b,c,d,e,f,K39[26],WEXP(26)); RND(f,g,h,a,b,c,d,e,K39[27],WEXP(27));
    RND(e,f,g,h,a,b,c,d,K39[28],WEXP(28)); RND(d,e,f,g,h,a,b,c,K39[29],WEXP(29));
    RND(c,d,e,f,g,h,a,b,K39[30],WEXP(30)); RND(b,c,d,e,f,g,h,a,K39[31],WEXP(31));
    RND(a,b,c,d,e,f,g,h,K39[32],WEXP(32)); RND(h,a,b,c,d,e,f,g,K39[33],WEXP(33));
    RND(g,h,a,b,c,d,e,f,K39[34],WEXP(34)); RND(f,g,h,a,b,c,d,e,K39[35],WEXP(35));
    RND(e,f,g,h,a,b,c,d,K39[36],WEXP(36)); RND(d,e,f,g,h,a,b,c,K39[37],WEXP(37));
    RND(c,d,e,f,g,h,a,b,K39[38],WEXP(38));
    out[0]=iv[0]+b; out[1]=iv[1]+c; out[2]=iv[2]+d; out[3]=iv[3]+e;
    out[4]=iv[4]+f; out[5]=iv[5]+g; out[6]=iv[6]+h; out[7]=iv[7]+a;
}

#ifdef __ARM_FEATURE_SHA2
__attribute__((noinline))
static void compress39_hw_sha256(const u32 iv[8], const u32 msg[16], u32 out[8]) {
    uint32x4_t abcd=vld1q_u32(iv), efgh=vld1q_u32(iv+4);
    uint32x4_t m0=vld1q_u32(msg), m1=vld1q_u32(msg+4), m2=vld1q_u32(msg+8), m3=vld1q_u32(msg+12), t, tmp;
#define HW4(r, mw) do { t=vaddq_u32(mw,vld1q_u32(&K39[r])); tmp=abcd; abcd=vsha256hq_u32(abcd,efgh,t); efgh=vsha256h2q_u32(efgh,tmp,t); } while (0)
#define HWSCHED(w0,w1,w2,w3) (w0 = vsha256su1q_u32(vsha256su0q_u32(w0, w1), w2, w3))
    HW4(0,m0); HW4(4,m1); HW4(8,m2); HW4(12,m3);
    HWSCHED(m0,m1,m2,m3); HW4(16,m0);
    HWSCHED(m1,m2,m3,m0); HW4(20,m1);
    HWSCHED(m2,m3,m0,m1); HW4(24,m2);
    HWSCHED(m3,m0,m1,m2); HW4(28,m3);
    HWSCHED(m0,m1,m2,m3); HW4(32,m0);
    HWSCHED(m1,m2,m3,m0);
    u32 st[8], w36[4]; vst1q_u32(st,abcd); vst1q_u32(st+4,efgh); vst1q_u32(w36,m1);
    u32 a=st[0],b=st[1],c=st[2],d=st[3],e=st[4],f=st[5],g=st[6],h=st[7];
    RND(a,b,c,d,e,f,g,h,K39[36],w36[0]); RND(h,a,b,c,d,e,f,g,K39[37],w36[1]); RND(g,h,a,b,c,d,e,f,K39[38],w36[2]);
    out[0]=iv[0]+f; out[1]=iv[1]+g; out[2]=iv[2]+h; out[3]=iv[3]+a;
    out[4]=iv[4]+b; out[5]=iv[5]+c; out[6]=iv[6]+d; out[7]=iv[7]+e;
}
#endif

/* ==================== 18.25 GiB Full-Coverage CSR ==================== */
#define N_G       (1ULL << 32)
#define N_NIBBLE  (1ULL << 31)
#define BLK_SHIFT 6
#define N_BLK     (1ULL << (32 - BLK_SHIFT))

static u32     *g_roots   = NULL;
static uint8_t *g_nibbles = NULL;
static u32     *g_blk_off = NULL;
static uint8_t *g_tmp_cnt = NULL;

static inline u32 csr_get_k(u32 g) {
    uint8_t b = g_nibbles[g >> 1];
    return (g & 1u) ? (u32)(b >> 4) : (u32)(b & 0xFu);
}

static inline u32 csr_lookup(u32 g, u32 *k_out) {
    u32 blk = g >> BLK_SHIFT, rem = g & 63u;
    const uint8_t *p = g_nibbles + ((u64)blk << 5);
    u32 base = g_blk_off[blk];
    u32 k = (rem & 1u) ? (u32)(p[rem >> 1] >> 4) : (u32)(p[rem >> 1] & 0xFu);
    *k_out = k;
    if (k == 0u) return 0u;
    u32 n_bytes = rem >> 1, sum = 0, full_u64 = n_bytes >> 3;
    const u64 *p64 = (const u64 *)p;
    for (u32 i = 0; i < full_u64; i++) {
        u64 w = p64[i], s = (w & 0x0F0F0F0F0F0F0F0FULL) + ((w >> 4) & 0x0F0F0F0F0F0F0F0FULL);
        sum += (u32)((s * 0x0101010101010101ULL) >> 56);
    }
    for (u32 i = full_u64 << 3; i < n_bytes; i++) sum += (u32)((p[i] & 0xFu) + (p[i] >> 4));
    if (rem & 1u) sum += (u32)(p[n_bytes] & 0xFu);
    return base + sum;
}

typedef struct { int tid, n_thr; } BuildArg;
static void *bp1(void *arg) {
    BuildArg *ba = (BuildArg *)arg;
    u64 lo = ((u64)ba->tid * N_G) / (u64)ba->n_thr, hi = ((u64)(ba->tid + 1) * N_G) / (u64)ba->n_thr;
    for (u64 u = lo; u < hi; u++) __atomic_fetch_add(&g_tmp_cnt[Q0((u32)u)], 1u, __ATOMIC_RELAXED);
    return NULL;
}
static void *bp2(void *arg) {
    BuildArg *ba = (BuildArg *)arg;
    u64 lo = ((u64)ba->tid * N_G) / (u64)ba->n_thr, hi = ((u64)(ba->tid + 1) * N_G) / (u64)ba->n_thr;
    for (u64 u = lo; u < hi; u++) {
        u32 g = Q0((u32)u), kd;
        u32 base = csr_lookup(g, &kd);
        uint8_t off = __atomic_fetch_add(&g_tmp_cnt[g], 1u, __ATOMIC_RELAXED);
        g_roots[base + (u32)off] = (u32)u;
    }
    return NULL;
}
static void build_full_csr(int n_thr) {
    double t0 = now_sec();
    g_roots = (u32 *)malloc(N_G * 4); g_nibbles = (uint8_t *)malloc(N_NIBBLE);
    g_blk_off = (u32 *)malloc((N_BLK + 1ULL) * 4); g_tmp_cnt = (uint8_t *)calloc(N_G, 1);
    pthread_t th[32]; BuildArg ba[32];
    for (int t = 0; t < n_thr; t++) { ba[t]=(BuildArg){t,n_thr}; pthread_create(&th[t],NULL,bp1,&ba[t]); }
    for (int t = 0; t < n_thr; t++) pthread_join(th[t], NULL);
    u64 sum_k = 0, h0 = 0; u32 max_k = 0;
    for (u64 blk = 0; blk < N_BLK; blk++) {
        g_blk_off[blk] = (u32)sum_k;
        u64 g0 = blk << BLK_SHIFT; uint8_t *dst = g_nibbles + (blk << 5);
        for (u32 j = 0; j < 32; j++) {
            uint8_t c0 = g_tmp_cnt[g0+2*j], c1 = g_tmp_cnt[g0+2*j+1];
            if (c0 > max_k) max_k = c0; if (c1 > max_k) max_k = c1;
            if (c0 == 0) h0++; if (c1 == 0) h0++;
            sum_k += (u64)c0 + (u64)c1;
            dst[j] = (uint8_t)((c0 & 0xFu) | ((c1 & 0xFu) << 4));
        }
    }
    g_blk_off[N_BLK] = (u32)sum_k;
    if (sum_k != N_G || max_k != 14u) { fprintf(stderr, "FATAL CSR!\n"); exit(1); }
    memset(g_tmp_cnt, 0, N_G);
    for (int t = 0; t < n_thr; t++) pthread_create(&th[t],NULL,bp2,&ba[t]);
    for (int t = 0; t < n_thr; t++) pthread_join(th[t], NULL);
    free(g_tmp_cnt); g_tmp_cnt = NULL;
    double p_im = 1.0 - (double)h0 / (double)N_G;
    printf("[CSR] 18.25 GiB built in %.2fs | sum_K=%llu max_K=%u | |Im(Q0)|/2^32 = %.7f (sq=%.7f = 2^%.4f)\n\n",
           now_sec()-t0, (unsigned long long)sum_k, max_k, p_im, p_im*p_im, log2(p_im*p_im));
    fflush(stdout);
}

/* ==================== Active Spine + Exact Weighted c101 SMC ==================== */
typedef struct {
    u32 A[22], E[22], W[18], dA[22], dE[22], dW[18];
    u32 v_star, c6, gamma9, gamma10, w16_star, w17_star, w14, w15, req_b30;
    u64 exact_T_size;
} SpineCfg;
static SpineCfg g_sp;

static void init_spine(u32 e17, u32 e16, u32 e15, u32 e14, u32 e13, u32 e12, u32 e11, u32 v_star, u64 exact_T) {
    const u32 CV_V2[8] = {0xaa79ff87,0x65c5bb49,0xd0a84bfd,0x90ccc398,0xfac64fb6,0x4ff7998a,0xb1af5ec5,0xaa1ed4d5};
    const u32 MX_V2[16] = {0x8334d670,0x3813877e,0xf19d46d5,0x77556fc4,0x902f98c7,0x0500282c,0xa4235533,0x9100e365,
                           0xa76f5fe2,0x5eb3226d,0xdd603088,0x00a467b3,0xa95af91e,0xb06304ad,0x43660038,0xd80d950f};
    const u32 DL[16] = {0,0,0,0,0,0,0,0, 0x40000000,0xf7801000,0xc0000000,0x0601dcd4,0xffefe800,0,0,0};
    u32 A0[22], A1[22], E0[22], E1[22], W0[18], W1[18];
    for (int i = 0; i < 16; i++) { W0[i] = MX_V2[i]; W1[i] = MX_V2[i] + DL[i]; }
    for (int i = 16; i < 18; i++) {
        W0[i] = s1(W0[i-2]) + W0[i-7] + s0(W0[i-15]) + W0[i-16];
        W1[i] = s1(W1[i-2]) + W1[i-7] + s0(W1[i-15]) + W1[i-16];
    }
    for (int j = 0; j < 4; j++) { A0[3-j]=A1[3-j]=CV_V2[j]; E0[3-j]=E1[3-j]=CV_V2[4+j]; }
    for (int r = 0; r < 18; r++) {
        int i = r + 4;
        u32 e0 = A0[i-4]+E0[i-4]+S1(E0[i-1])+CH(E0[i-1],E0[i-2],E0[i-3])+K39[r]+W0[r];
        A0[i] = e0 - A0[i-4] + S0(A0[i-1]) + MJ(A0[i-1],A0[i-2],A0[i-3]); E0[i] = e0;
        u32 e1 = A1[i-4]+E1[i-4]+S1(E1[i-1])+CH(E1[i-1],E1[i-2],E1[i-3])+K39[r]+W1[r];
        A1[i] = e1 - A1[i-4] + S0(A1[i-1]) + MJ(A1[i-1],A1[i-2],A1[i-3]); E1[i] = e1;
    }
    for (int i = 0; i < 22; i++) { g_sp.dA[i]=A1[i]-A0[i]; g_sp.dE[i]=E1[i]-E0[i]; }
    for (int r = 0; r < 18; r++) g_sp.dW[r] = W1[r] - W0[r];
    E0[17]=e17; E0[16]=e16; E0[15]=e15; E0[14]=e14; E0[13]=e13; E0[12]=e12; E0[11]=e11;
    for (int idx = 17; idx >= 11; idx--)
        A0[idx-4] = E0[idx] - A0[idx] + S0(A0[idx-1]) + MJ(A0[idx-1], A0[idx-2], A0[idx-3]);
    for (int r = 11; r <= 17; r++) {
        int i = r + 4;
        W0[r] = E0[i] - A0[i-4] - E0[i-4] - S1(E0[i-1]) - CH(E0[i-1], E0[i-2], E0[i-3]) - K39[r];
    }
    memcpy(g_sp.A,A0,sizeof(A0)); memcpy(g_sp.E,E0,sizeof(E0)); memcpy(g_sp.W,W0,sizeof(W0));
    g_sp.v_star = v_star;
    g_sp.c6 = A0[10] - S0(A0[9]) - MJ(A0[9], A0[8], A0[7]);
    g_sp.gamma9 = E0[13] - 2u*A0[9] + S0(A0[8]) - S1(E0[12]) - K39[9];
    g_sp.gamma10 = E0[14] - A0[10] - g_sp.c6 - S1(E0[13]) - CH(E0[13], E0[12], E0[11]) - K39[10];
    g_sp.w16_star = W0[16]; g_sp.w17_star = W0[17]; g_sp.w14 = W0[14]; g_sp.w15 = W0[15];
    g_sp.req_b30 = (E0[11] >> 30) & 1u; g_sp.exact_T_size = exact_T;
}

static inline int inF8(u32 w)  { return (s0(w + 0x40000000u) - s0(w)) == 0x087ff000u; }
static inline int inF9(u32 w)  { return (s0(w + 0xf7801000u) - s0(w)) == 0x03010000u; }
static inline int inF10(u32 w) { return (s0(w + 0xc0000000u) - s0(w)) == 0x087ff000u; }

/* ---- Exact Weighted 8-Seed c101 SMC verifying Bernoulli 1/(K(Q0(W1))*K(Q0(W2))) directly! ---- */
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
static u32 pat8[2048], pat9[4096], *g_w10 = NULL;
static int n_pat8=0, n_pat9=0;
static u64 g_nw10=0, g_capw10=0;
static uint8_t g_reach[33][4];
static St g_st_start;

static void dfs_w10(int b, u32 a2, int cc, int bs) {
    if (b == 32) {
        u32 w10 = g_sp.gamma10 - a2;
        if (inF10(w10)) {
            if (g_nw10 == g_capw10) { g_capw10 = g_capw10 ? g_capw10*2 : (1ULL<<21); g_w10=(u32*)realloc(g_w10,g_capw10*4); }
            g_w10[g_nw10++] = w10;
        }
        return;
    }
    int a8b=(g_sp.A[8]>>b)&1, a7b=(g_sp.A[7]>>b)&1, e12b=(g_sp.E[12]>>b)&1, e11b=(g_sp.E[11]>>b)&1;
    int c6b=(g_sp.c6>>b)&1, vb=(g_sp.v_star>>b)&1;
    for (int a2b=0; a2b<2; a2b++) {
        int sc=a2b+c6b+cc, e10b=sc&1, ncc=sc>>1;
        if (b==30 && e10b!=e11b) continue;
        int mb=(a8b&a7b)^(a8b&a2b)^(a7b&a2b), chb=e12b?e11b:e10b, diff=mb-chb-bs;
        if ((diff&1)!=vb) continue;
        int nbs = diff<0?1:0;
        if (g_reach[b+1][ncc*2+nbs]) dfs_w10(b+1, a2|((u32)a2b<<b), ncc, nbs);
    }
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

typedef struct { u64 seed; double q_std, q_ber, q_1hit1, q_1hit64; u64 succ, m0_gt1, m64_gt1; double w_succ, w_1hit1, w_1hit64; } SmcJob;

/* Count exact number of r=0..17 prefix hits on (cv, a0) via the REAL 18.25 GiB CSR! */
static u32 count_prefix_hits_csr(const u32 cv[8], u32 a0, int check_target, u32 tgt_a1, u32 tgt_a2, int *found_tgt) {
    const u32 c16_fixed = g_sp.w16_star - s1(g_sp.w14) - g_sp.gamma9 - g_sp.v_star + K39[1];
    const u32 c17_fixed = g_sp.w17_star - s1(g_sp.w15) - g_sp.gamma10;
    const u32 gv9 = g_sp.gamma9 + g_sp.v_star;
    const u32 a8 = g_sp.A[8], a7 = g_sp.A[7], e12 = g_sp.E[12], e11 = g_sp.E[11];
    const u32 c6 = g_sp.c6, v_star = g_sp.v_star, g10 = g_sp.gamma10, req_b30 = g_sp.req_b30;
    const u32 gamma8_const = g_sp.E[12] - 2u*a8 + S0(a7) - S1(e11) - K39[8];
    const u32 c5_base = g_sp.A[9] - S0(a8);

    u32 t2_0 = S0(cv[0]) + MJ(cv[0], cv[1], cv[2]);
    u32 k0 = 0u - t2_0 - cv[7] - S1(cv[4]) - CH(cv[4], cv[5], cv[6]) - K39[0];
    u32 e0 = a0 + cv[3] - t2_0;
    u32 f1 = S0(a0) + MJ(a0, cv[0], cv[1]) + S1(e0) + CH(e0, cv[4], cv[5]);
    u32 g16 = c16_fixed - k0 + cv[6] + f1 - a0;
    u32 n1 = 0, off1 = csr_lookup(g16, &n1);
    u32 hits = 0;
    if (n1 == 0u) return 0u;
    u32 a1_base = f1 + cv[6] + K39[1];
    u32 e1_base = cv[2] - S0(a0) - MJ(a0, cv[0], cv[1]);
    for (u32 i1 = 0; i1 < n1; i1++) {
        u32 w1 = g_roots[off1 + i1], a1 = w1 + a1_base;
        if (!inF9(gv9 - a1)) continue;
        u32 e1 = e1_base + a1;
        u32 c2 = 0u - S0(a1) - MJ(a1, a0, cv[0]) - cv[5] - S1(e1) - CH(e1, e0, cv[4]) - K39[2];
        u32 g17 = c17_fixed - c2 - w1;
        u32 n2 = 0, off2 = csr_lookup(g17, &n2);
        for (u32 i2 = 0; i2 < n2; i2++) {
            u32 w2 = g_roots[off2 + i2], a2 = w2 - c2, e10 = a2 + c6;
            if (((e10 >> 30) & 1u) != req_b30) continue;
            if ((MJ(a8, a7, a2) - CH(e12, e11, e10)) != v_star) continue;
            if (!inF10(g10 - a2)) continue;
            u32 c5 = c5_base - MJ(a8, a7, a2);
            u32 w8 = gamma8_const + MJ(a7, a2, a1) - CH(e11, e10, a1 + c5) - a0;
            if (!inF8(w8)) continue;
            hits++;
            if (check_target && a1 == tgt_a1 && a2 == tgt_a2) *found_tgt = 1;
        }
    }
    return hits;
}

static void *smc_thr(void *arg) {
    SmcJob *jb = (SmcJob *)arg;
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

    u64 prop=(u64)N*2048ULL, succ=0, m0_gt1=0, m64_gt1=0; double w_succ=0.0, w_1hit1=0.0, w_1hit64=0.0;
    const u32 MASK8=0xCC19E60Cu, MASK9=0xF9983C0Fu;
    for (u64 k=0; k<prop; k++) {
        St s = cur[k % (u64)N];
        u32 w8 = pat8[nxt(&rng)%(u64)n_pat8] | (r32(&rng)&~MASK8);
        u32 w9 = pat9[nxt(&rng)%(u64)n_pat9] | (r32(&rng)&~MASK9);
        u32 w10 = g_w10[nxt(&rng)%g_nw10];
        s.W[0][8]=w8; s.W[1][8]=w8+0x40000000u;
        s.W[0][9]=w9; s.W[1][9]=w9+0xf7801000u;
        s.W[0][10]=w10; s.W[1][10]=w10+0xc0000000u;
        for (int r=24; r<39; r++) { sched_r(&s,r); step_r(&s,r); }
        int eq=1;
        for (int i=35; i<39; i++) if (AA(&s,0,i)!=AA(&s,1,i) || EE(&s,0,i)!=EE(&s,1,i)) { eq=0; break; }
        if (eq) {
            succ++;
            /* EXACT backward recovery of W[0][7..0] and (cv, a0, a1, a2) from step-17 state! */
            u32 W0[18];
            for (int r=8; r<=17; r++) W0[r] = s.W[0][r];
            W0[7] = s.W[0][23] - s1(s.W[0][21]) - W0[16] - s0(W0[8]);
            W0[6] = s.W[0][22] - s1(s.W[0][20]) - W0[15] - s0(W0[7]);
            W0[5] = s.W[0][21] - s1(s.W[0][19]) - W0[14] - s0(W0[6]);
            W0[4] = s.W[0][20] - s1(s.W[0][18]) - W0[13] - s0(W0[5]);
            W0[3] = s.W[0][19] - s1(W0[17])     - W0[12] - s0(W0[4]);
            W0[2] = s.W[0][18] - s1(W0[16])     - W0[11] - s0(W0[3]);
            W0[1] = W0[17]     - s1(W0[15])     - W0[10] - s0(W0[2]);
            W0[0] = W0[16]     - s1(W0[14])     - W0[9]  - s0(W0[1]);
            u32 k1 = csr_get_k(Q0(W0[1])), k2 = csr_get_k(Q0(W0[2]));
            if (k1 == 0 || k2 == 0) { fprintf(stderr, "FATAL: k1/k2==0!\n"); exit(1); }
            w_succ += 1.0 / (double)(k1 * k2);

            /* EXACT backward SHA-256 r=17..0 -> exact CV and (a0, a1, a2) of this 39-step collision! */
            u32 A[22], E[22];
            for (int i=18; i<22; i++) { A[i]=g_sp.A[i]; E[i]=g_sp.E[i]; }
            for (int r=17; r>=0; r--) {
                int i = r + 4;
                u32 t2 = S0(A[i-1]) + MJ(A[i-1], A[i-2], A[i-3]);
                u32 t1 = A[i] - t2;
                A[i-4] = E[i] - t1;
                E[i-4] = t1 - S1(E[i-1]) - CH(E[i-1], E[i-2], E[i-3]) - K39[r] - W0[r];
            }
            u32 cv_rec[8] = { A[3], A[2], A[1], A[0], E[3], E[2], E[1], E[0] };
            int found_tgt = 0;
            u32 m0 = count_prefix_hits_csr(cv_rec, A[4], 1, A[5], A[6], &found_tgt);
            if (m0 == 0 || !found_tgt) { fprintf(stderr, "FATAL: backward CV recovery did not hit CSR!\n"); exit(1); }
            u32 m64 = m0;
            for (int j=1; j<64; j++) m64 += count_prefix_hits_csr(cv_rec, r32(&rng), 0, 0, 0, NULL);
            if (m0 > 1) m0_gt1++;
            if (m64 > 1) m64_gt1++;
            w_1hit1  += 1.0 / (double)m0;
            w_1hit64 += 1.0 / (double)m64;
        }
    }
    double lp = lv[0]+lv[1]+lv[2]+lv[3]+lv[4]+lv[5];
    jb->succ = succ; jb->w_succ = w_succ; jb->w_1hit1 = w_1hit1; jb->w_1hit64 = w_1hit64;
    jb->m0_gt1 = m0_gt1; jb->m64_gt1 = m64_gt1;
    jb->q_std    = exp2(lp) * ((double)succ / (double)prop);
    jb->q_ber    = exp2(lp) * (w_succ / (double)prop);
    jb->q_1hit1  = exp2(lp) * (w_1hit1 / (double)prop);
    jb->q_1hit64 = exp2(lp) * (w_1hit64 / (double)prop);
    free(cur); free(nx);
    return NULL;
}

static void run_weighted_smc(double *out_log2_std, double *out_lcb_std, double *out_log2_ber, double *out_lcb_ber) {
    const u32 CV_V2[8] = {0xaa79ff87,0x65c5bb49,0xd0a84bfd,0x90ccc398,0xfac64fb6,0x4ff7998a,0xb1af5ec5,0xaa1ed4d5};
    const u32 MX_V2[16] = {0x8334d670,0x3813877e,0xf19d46d5,0x77556fc4,0x902f98c7,0x0500282c,0xa4235533,0x9100e365,
                           0xa76f5fe2,0x5eb3226d,0xdd603088,0x00a467b3,0xa95af91e,0xb06304ad,0x43660038,0xd80d950f};
    const u32 DL[16] = {0,0,0,0,0,0,0,0, 0x40000000,0xf7801000,0xc0000000,0x0601dcd4,0xffefe800,0,0,0};
    memset(&g_st_start, 0, sizeof(g_st_start));
    for (int m=0; m<2; m++) {
        for (int j=0; j<4; j++) { AA(&g_st_start,m,-1-j)=CV_V2[j]; EE(&g_st_start,m,-1-j)=CV_V2[4+j]; }
        for (int i=0; i<16; i++) g_st_start.W[m][i] = m ? (MX_V2[i]+DL[i]) : MX_V2[i];
    }
    for (int r=0; r<18; r++) { if (r>=16) sched_r(&g_st_start,r); step_r(&g_st_start,r); }
    for (int r=11; r<=17; r++) { g_st_start.W[0][r]=g_sp.W[r]; g_st_start.W[1][r]=g_sp.W[r]+g_sp.dW[r]; }

    u32 sub=0; do { if (inF8(sub)) pat8[n_pat8++]=sub; sub=(sub-0xCC19E60Cu)&0xCC19E60Cu; } while (sub!=0);
    sub=0; do { if (inF9(sub)) pat9[n_pat9++]=sub; sub=(sub-0xF9983C0Fu)&0xF9983C0Fu; } while (sub!=0);
    memset(g_reach, 0, sizeof(g_reach));
    for (int s=0; s<4; s++) g_reach[32][s]=1;
    for (int b=31; b>=0; b--) {
        int a8b=(g_sp.A[8]>>b)&1, a7b=(g_sp.A[7]>>b)&1, e12b=(g_sp.E[12]>>b)&1, e11b=(g_sp.E[11]>>b)&1;
        int c6b=(g_sp.c6>>b)&1, vb=(g_sp.v_star>>b)&1;
        for (int cc=0; cc<2; cc++) for (int bs=0; bs<2; bs++) for (int a2b=0; a2b<2; a2b++) {
            int sc=a2b+c6b+cc, e10b=sc&1, ncc=sc>>1; if (b==30 && e10b!=e11b) continue;
            int mb=(a8b&a7b)^(a8b&a2b)^(a7b&a2b), chb=e12b?e11b:e10b, diff=mb-chb-bs;
            if ((diff&1)!=vb) continue;
            int nbs=diff<0?1:0; if (g_reach[b+1][ncc*2+nbs]) g_reach[b][cc*2+bs]=1;
        }
    }
    dfs_w10(0,0,0,0);
    if (g_nw10 != g_sp.exact_T_size) { fprintf(stderr, "FATAL T=%llu!\n", (unsigned long long)g_nw10); exit(1); }

    pthread_t th[8]; SmcJob jb[8];
    for (int i=0; i<8; i++) { jb[i].seed=1001ULL+(u64)i; pthread_create(&th[i],NULL,smc_thr,&jb[i]); }
    double m_std=0, m_ber=0, m_1h1=0, m_1h64=0, sum_ratio=0, sum_r1=0, sum_r64=0;
    u64 tot_succ=0, tot_m0_gt1=0, tot_m64_gt1=0;
    for (int i=0; i<8; i++) {
        pthread_join(th[i], NULL);
        m_std += jb[i].q_std; m_ber += jb[i].q_ber; m_1h1 += jb[i].q_1hit1; m_1h64 += jb[i].q_1hit64;
        sum_ratio += jb[i].w_succ / (double)jb[i].succ;
        sum_r1    += jb[i].w_1hit1 / (double)jb[i].succ;
        sum_r64   += jb[i].w_1hit64 / (double)jb[i].succ;
        tot_succ  += jb[i].succ; tot_m0_gt1 += jb[i].m0_gt1; tot_m64_gt1 += jb[i].m64_gt1;
    }
    m_std /= 8.0; m_ber /= 8.0; m_1h1 /= 8.0; m_1h64 /= 8.0;
    sum_ratio /= 8.0; sum_r1 /= 8.0; sum_r64 /= 8.0;
    double v_std=0, v_ber=0, v_1h64=0;
    for (int i=0; i<8; i++) {
        v_std  += (jb[i].q_std - m_std)*(jb[i].q_std - m_std);
        v_ber  += (jb[i].q_ber - m_ber)*(jb[i].q_ber - m_ber);
        v_1h64 += (jb[i].q_1hit64 - m_1h64)*(jb[i].q_1hit64 - m_1h64);
    }
    double lcb_std  = m_std  - 2.99795 * sqrt(v_std/7.0)  / sqrt(8.0);
    double lcb_ber  = m_ber  - 2.99795 * sqrt(v_ber/7.0)  / sqrt(8.0);
    double lcb_1h64 = m_1h64 - 2.99795 * sqrt(v_1h64/7.0) / sqrt(8.0);
    double p_pref = log2(9.0/128.0) + log2(65.0/4096.0) + log2((double)g_nw10 / 4294967296.0);
    *out_log2_std = -(p_pref + log2(m_std));
    *out_lcb_std  = -(p_pref + log2(lcb_std));
    *out_log2_ber = -(p_pref + log2(m_ber));
    *out_lcb_ber  = -(p_pref + log2(lcb_ber));
    printf("[SMC-BERNOULLI] 8-seed EXACT weighted verification (%llu real 39-step collisions reconstructed back to CV & CSR!):\n",
           (unsigned long long)tot_succ);
    printf("  1-root  A_ber  (B=1,  s_max=1): E[1/(K1*K2) | Coll] = %.6f (theory 0.401541) => 1ST-COLL = 2^%.4f (LCB 2^%.4f)\n",
           sum_ratio, *out_log2_ber, *out_lcb_ber);
    printf("  1-hit   A_1hit (B=1,  s_max=1): E[1/m0      | Coll] = %.6f (m0>1: %llu/%llu)  => 1ST-COLL = 2^%.4f\n",
           sum_r1, (unsigned long long)tot_m0_gt1, (unsigned long long)tot_succ, -(p_pref + log2(m_1h1)));
    printf("  1-hit   A_1hit (B=64, s_max=1): E[1/M64     | Coll] = %.6f (M64>1: %llu/%llu) => 1ST-COLL = 2^%.4f (LCB 2^%.4f)!!\n",
           sum_r64, (unsigned long long)tot_m64_gt1, (unsigned long long)tot_succ, -(p_pref + log2(m_1h64)), -(p_pref + log2(lcb_1h64)));
    printf("  STANDARD full-root (expected) : p_tail=2^%.4f (LCB 2^%.4f) => OUTER-a0 = 2^%.4f (LCB 2^%.4f)\n\n",
           log2(m_std), log2(lcb_std), *out_log2_std, *out_lcb_std);
    fflush(stdout);
    free(g_w10); g_w10 = NULL;
}

/* ==================== Full-Forward r=0..17 Verifier ==================== */
static int verify_hit_full_forward(const u32 cv[8], u32 a0, u32 a1, u32 a2) {
    u32 A[22], E[22], W[18];
    for (int j=0; j<4; j++) { A[3-j]=cv[j]; E[3-j]=cv[4+j]; }
    A[4]=a0; A[5]=a1; A[6]=a2;
    for (int i=7; i<22; i++) A[i]=g_sp.A[i];
    for (int i=11; i<22; i++) E[i]=g_sp.E[i];
    for (int idx=4; idx<=10; idx++) E[idx]=A[idx]+A[idx-4]-S0(A[idx-1])-MJ(A[idx-1],A[idx-2],A[idx-3]);
    for (int r=0; r<16; r++) { int i=r+4; W[r]=E[i]-A[i-4]-E[i-4]-S1(E[i-1])-CH(E[i-1],E[i-2],E[i-3])-K39[r]; }
    const u32 DL[16]={0,0,0,0,0,0,0,0, 0x40000000,0xf7801000,0xc0000000,0x0601dcd4,0xffefe800,0,0,0};
    u32 Wx[18], Wy[18];
    for (int i=0; i<16; i++) { Wx[i]=W[i]; Wy[i]=W[i]+DL[i]; }
    for (int i=16; i<18; i++) {
        Wx[i]=s1(Wx[i-2])+Wx[i-7]+s0(Wx[i-15])+Wx[i-16];
        Wy[i]=s1(Wy[i-2])+Wy[i-7]+s0(Wy[i-15])+Wy[i-16];
    }
    u32 Ax[22], Ex[22], Ay[22], Ey[22];
    for (int j=0; j<4; j++) { Ax[3-j]=Ay[3-j]=cv[j]; Ex[3-j]=Ey[3-j]=cv[4+j]; }
    for (int r=0; r<18; r++) {
        int i=r+4;
        u32 ex=Ax[i-4]+Ex[i-4]+S1(Ex[i-1])+CH(Ex[i-1],Ex[i-2],Ex[i-3])+K39[r]+Wx[r];
        Ax[i]=ex-Ax[i-4]+S0(Ax[i-1])+MJ(Ax[i-1],Ax[i-2],Ax[i-3]); Ex[i]=ex;
        u32 ey=Ay[i-4]+Ey[i-4]+S1(Ey[i-1])+CH(Ey[i-1],Ey[i-2],Ey[i-3])+K39[r]+Wy[r];
        Ay[i]=ey-Ay[i-4]+S0(Ay[i-1])+MJ(Ay[i-1],Ay[i-2],Ay[i-3]); Ey[i]=ey;
    }
    if (Wx[16]!=g_sp.w16_star || Wx[17]!=g_sp.w17_star) return 0;
    if (!inF8(Wx[8]) || !inF9(Wx[9]) || !inF10(Wx[10])) return 0;
    for (int i=18; i<22; i++) {
        if (Ax[i]!=g_sp.A[i] || Ex[i]!=g_sp.E[i]) return 0;
        if ((Ay[i]-Ax[i])!=g_sp.dA[i] || (Ey[i]-Ex[i])!=g_sp.dE[i]) return 0;
    }
    return 1;
}

static inline u64 sm64(u64 *s) {
    u64 z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

/* ==================== Mode A: B=1 (16-CV Prefetched) Bernoulli A_ber (s_max=1!) ==================== */
/* ==================== Mode B: B=32 / B=64 Full-Root Expected Collision Engine ==================== */
typedef struct {
    int tid, mode, B, use_hw; /* mode=0: Bernoulli B=1 (16-CV batch), mode=1: Full-root B=16/32/64 */
    u64 n_batches;
    u64 tot_a0, tot_hits, tot_ok, tot_fail;
} RunW;

static void *run_worker(void *arg) {
    RunW *rw = (RunW *)arg;
    u64 rng = 0x20261127a001ULL + (u64)rw->tid * 0x100000001b3ULL + (u64)rw->mode * 99991ULL + (u64)rw->B * 1337ULL + (u64)rw->use_hw * 7777ULL;
    const u32 c16_fixed = g_sp.w16_star - s1(g_sp.w14) - g_sp.gamma9 - g_sp.v_star + K39[1];
    const u32 c17_fixed = g_sp.w17_star - s1(g_sp.w15) - g_sp.gamma10;
    const u32 gv9 = g_sp.gamma9 + g_sp.v_star;
    const u32 a8 = g_sp.A[8], a7 = g_sp.A[7], e12 = g_sp.E[12], e11 = g_sp.E[11];
    const u32 c6 = g_sp.c6, v_star = g_sp.v_star, g10 = g_sp.gamma10, req_b30 = g_sp.req_b30;
    const u32 gamma8_const = g_sp.E[12] - 2u*a8 + S0(a7) - S1(e11) - K39[8];
    const u32 c5_base = g_sp.A[9] - S0(a8);

    u32 msg0[16] = {0x12345678u,0,0,0x9abcdef0u,0x11223344u,0x55667788u,0xaabbccddu,0xeeff0011u,
                    0x243f6a88u,0x85a308d3u,0x13198a2eu,0x03707344u,0xa4093822u,0x299f31d0u,0x082efa98u,0xec4e6c89u};
    msg0[0] ^= (u32)rw->tid;
    u64 l_hits=0, l_ok=0, l_fail=0;

    if (rw->mode == 0) {
        /* BERNOULLI B=1: 16 INDEPENDENT fresh CVs batched for prefetch MLP! */
        u32 cvs[16][8], a0_arr[16], f1_arr[16], e0_arr[16], g16_arr[16], off1[16], k1[16], r1_idx[16];
        u64 ent = 0;
        for (u64 bt = 0; bt < rw->n_batches; bt++) {
            for (int b = 0; b < 16; b++) {
                msg0[1] = (u32)ent; msg0[2] = (u32)(ent >> 32); ent++;
#ifdef __ARM_FEATURE_SHA2
                if (rw->use_hw) compress39_hw_sha256(IV256, msg0, cvs[b]);
                else
#endif
                compress39_scalar_unrolled(IV256, msg0, cvs[b]);
                const u32 *cv = cvs[b];
                u32 t2_0 = S0(cv[0]) + MJ(cv[0], cv[1], cv[2]);
                u32 k0 = 0u - t2_0 - cv[7] - S1(cv[4]) - CH(cv[4], cv[5], cv[6]) - K39[0];
                u32 a0 = (u32)(sm64(&rng) >> 32);
                u32 e0 = a0 + cv[3] - t2_0;
                u32 f1 = S0(a0) + MJ(a0, cv[0], cv[1]) + S1(e0) + CH(e0, cv[4], cv[5]);
                u32 g16 = c16_fixed - k0 + cv[6] + f1 - a0;
                a0_arr[b]=a0; f1_arr[b]=f1; e0_arr[b]=e0; g16_arr[b]=g16;
                u32 blk = g16 >> BLK_SHIFT;
                __builtin_prefetch(&g_blk_off[blk], 0, 0);
                __builtin_prefetch(&g_nibbles[(u64)blk << 5], 0, 0);
            }
            for (int b = 0; b < 16; b++) {
                off1[b] = csr_lookup(g16_arr[b], &k1[b]);
                if (k1[b] > 0u) {
                    u32 idx1 = (k1[b] == 1u) ? 0u : (u32)(sm64(&rng) % (u64)k1[b]);
                    r1_idx[b] = off1[b] + idx1;
                    __builtin_prefetch(&g_roots[r1_idx[b]], 0, 0);
                }
            }
            for (int b = 0; b < 16; b++) {
                if (k1[b] == 0u) continue;
                const u32 *cv = cvs[b];
                u32 a0=a0_arr[b], f1=f1_arr[b], e0=e0_arr[b];
                u32 w1 = g_roots[r1_idx[b]];
                u32 a1 = w1 + f1 + cv[6] + K39[1];
                if (!inF9(gv9 - a1)) continue;
                u32 e1 = cv[2] - S0(a0) - MJ(a0, cv[0], cv[1]) + a1;
                u32 c2 = 0u - S0(a1) - MJ(a1, a0, cv[0]) - cv[5] - S1(e1) - CH(e1, e0, cv[4]) - K39[2];
                u32 g17 = c17_fixed - c2 - w1;
                u32 n2 = 0; u32 off2 = csr_lookup(g17, &n2);
                if (n2 == 0u) continue;
                u32 idx2 = (n2 == 1u) ? 0u : (u32)(sm64(&rng) % (u64)n2);
                u32 w2 = g_roots[off2 + idx2];
                u32 a2 = w2 - c2;
                u32 e10 = a2 + c6;
                if (((e10 >> 30) & 1u) != req_b30) continue;
                if ((MJ(a8, a7, a2) - CH(e12, e11, e10)) != v_star) continue;
                if (!inF10(g10 - a2)) continue;
                u32 c5 = c5_base - MJ(a8, a7, a2);
                u32 w8 = gamma8_const + MJ(a7, a2, a1) - CH(e11, e10, a1 + c5) - a0;
                if (!inF8(w8)) continue;
                l_hits++;
                if (verify_hit_full_forward(cv, a0, a1, a2)) l_ok++; else l_fail++;
            }
        }
        rw->tot_a0 = rw->n_batches * 16ULL;
    } else {
        /* FULL-ROOT EXPECTED COLLISION ENGINE with B in {16, 32, 64}! */
        int B = rw->B;
        u32 cv[8], a0_arr[64], f1_arr[64], e0_arr[64], g16_arr[64], off1[64], k1[64];
        for (u64 ent = 0; ent < rw->n_batches; ent++) {
            msg0[1] = (u32)ent; msg0[2] = (u32)(ent >> 32);
#ifdef __ARM_FEATURE_SHA2
            if (rw->use_hw) compress39_hw_sha256(IV256, msg0, cv);
            else
#endif
            compress39_scalar_unrolled(IV256, msg0, cv);
            u32 t2_0 = S0(cv[0]) + MJ(cv[0], cv[1], cv[2]);
            u32 k0 = 0u - t2_0 - cv[7] - S1(cv[4]) - CH(cv[4], cv[5], cv[6]) - K39[0];
            u32 g16_base = c16_fixed - k0 + cv[6], cv3_m_t20 = cv[3] - t2_0;

            for (int b = 0; b < B; b++) {
                u32 a0 = (u32)(sm64(&rng) >> 32);
                u32 e0 = a0 + cv3_m_t20;
                u32 f1 = S0(a0) + MJ(a0, cv[0], cv[1]) + S1(e0) + CH(e0, cv[4], cv[5]);
                u32 g16 = g16_base + f1 - a0;
                a0_arr[b]=a0; f1_arr[b]=f1; e0_arr[b]=e0; g16_arr[b]=g16;
                u32 blk = g16 >> BLK_SHIFT;
                __builtin_prefetch(&g_blk_off[blk], 0, 0);
                __builtin_prefetch(&g_nibbles[(u64)blk << 5], 0, 0);
            }
            for (int b = 0; b < B; b++) {
                off1[b] = csr_lookup(g16_arr[b], &k1[b]);
                if (k1[b] > 0u) __builtin_prefetch(&g_roots[off1[b]], 0, 0);
            }
            for (int b = 0; b < B; b++) {
                u32 n1 = k1[b]; if (n1 == 0u) continue;
                u32 a0=a0_arr[b], f1=f1_arr[b], e0=e0_arr[b], off=off1[b];
                u32 a1_base = f1 + cv[6] + K39[1];
                u32 e1_base = cv[2] - S0(a0) - MJ(a0, cv[0], cv[1]);
                for (u32 i1 = 0; i1 < n1; i1++) {
                    u32 w1 = g_roots[off + i1], a1 = w1 + a1_base;
                    if (!inF9(gv9 - a1)) continue;
                    u32 e1 = e1_base + a1;
                    u32 c2 = 0u - S0(a1) - MJ(a1, a0, cv[0]) - cv[5] - S1(e1) - CH(e1, e0, cv[4]) - K39[2];
                    u32 g17 = c17_fixed - c2 - w1;
                    u32 n2 = 0; u32 off2 = csr_lookup(g17, &n2);
                    for (u32 i2 = 0; i2 < n2; i2++) {
                        u32 w2 = g_roots[off2 + i2], a2 = w2 - c2, e10 = a2 + c6;
                        if (((e10 >> 30) & 1u) != req_b30) continue;
                        if ((MJ(a8, a7, a2) - CH(e12, e11, e10)) != v_star) continue;
                        if (!inF10(g10 - a2)) continue;
                        u32 c5 = c5_base - MJ(a8, a7, a2);
                        u32 w8 = gamma8_const + MJ(a7, a2, a1) - CH(e11, e10, a1 + c5) - a0;
                        if (!inF8(w8)) continue;
                        l_hits++;
                        if (verify_hit_full_forward(cv, a0, a1, a2)) l_ok++; else l_fail++;
                    }
                }
            }
        }
        rw->tot_a0 = rw->n_batches * (u64)B;
    }
    rw->tot_hits=l_hits; rw->tot_ok=l_ok; rw->tot_fail=l_fail;
    return NULL;
}

typedef void (*CompFn)(const u32 iv[8], const u32 msg[16], u32 out[8]);
typedef struct { u64 iters; u32 sink; CompFn fn; } CalArg;
static void *cal_thr(void *arg) {
    CalArg *ca = (CalArg *)arg;
    u32 msg[16]={1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}, out[8], acc=0;
    for (u64 i=0; i<ca->iters; i++) { msg[0]=(u32)i; ca->fn(IV256,msg,out); acc^=out[0]; }
    ca->sink = acc; return NULL;
}
static double bench_comp(const char *lbl, CompFn fn, int nt, u64 tot) {
    pthread_t th[32]; CalArg ca[32]; double t0 = now_sec();
    for (int t=0; t<nt; t++) { ca[t]=(CalArg){tot/(u64)nt, 0, fn}; pthread_create(&th[t],NULL,cal_thr,&ca[t]); }
    u32 s=0; for (int t=0; t<nt; t++) { pthread_join(th[t],NULL); s^=ca[t].sink; }
    double dt = now_sec()-t0, ns = (dt*1e9)/(double)((tot/(u64)nt)*(u64)nt);
    printf("[CAL] %-24s (%2d thr): %6.2f ns/comp (%6.2f M/s, sink=%08x)\n", lbl, nt, ns, 1e3/ns, s);
    return ns;
}

static void bench_live(const char *tag, int nt, int mode, int B, int use_hw, u64 total_a0,
                       double ns_sc, double ns_hw, double base_log2, double lcb_log2) {
    pthread_t th[32]; RunW rw[32];
    u64 per_thr_batches = (mode == 0) ? (total_a0 / (16ULL * (u64)nt)) : (total_a0 / ((u64)B * (u64)nt));
    double t0 = now_sec();
    for (int t=0; t<nt; t++) {
        memset(&rw[t],0,sizeof(rw[t]));
        rw[t].tid=t; rw[t].mode=mode; rw[t].B=B; rw[t].use_hw=use_hw; rw[t].n_batches=per_thr_batches;
        pthread_create(&th[t],NULL,run_worker,&rw[t]);
    }
    u64 sa0=0, sh=0, sok=0, sf=0;
    for (int t=0; t<nt; t++) { pthread_join(th[t],NULL); sa0+=rw[t].tot_a0; sh+=rw[t].tot_hits; sok+=rw[t].tot_ok; sf+=rw[t].tot_fail; }
    double dt = now_sec()-t0;
    double ns_a0 = (dt*1e9)/(double)sa0;
    double ceff_sc = ns_a0 / ns_sc, ceff_hw = ns_hw>0 ? ns_a0 / ns_hw : 0.0;
    double p_pref = (9.0/128.0)*(65.0/4096.0)*((double)g_sp.exact_T_size/4294967296.0);
    double exp_h = (double)sa0 * p_pref * (mode == 0 ? 0.401541 : 1.0);
    printf("[%s] (%2d thr, %llu a0 in %.2fs => %.2f ns/a0 | %.2f M a0/s)\n",
           tag, nt, (unsigned long long)sa0, dt, ns_a0, (double)sa0/(dt*1e6));
    printf("  vs SCALAR SHA-39: c_eff=%.3f (%+.4fb) => TOTAL = 2^%.2f (99%% LCB 2^%.2f)\n",
           ceff_sc, log2(ceff_sc), base_log2 + log2(ceff_sc), lcb_log2 + log2(ceff_sc));
    if (ns_hw > 0)
        printf("  vs ARMv8 HW SHA : c_eff=%.3f (%+.4fb) => TOTAL = 2^%.2f (99%% LCB 2^%.2f)\n",
               ceff_hw, log2(ceff_hw), base_log2 + log2(ceff_hw), lcb_log2 + log2(ceff_hw));
    printf("  Live r=0..17 hits: %llu (exp %.2f), verified %llu/%llu (fail=%llu)\n\n",
           (unsigned long long)sh, exp_h, (unsigned long long)sok, (unsigned long long)sh, (unsigned long long)sf);
    fflush(stdout);
    if (sf > 0) { fprintf(stderr, "FATAL verification fail!\n"); exit(1); }
}

int main(int argc, char **argv) {
    u32 e17=0xa87dbd19u, e16=0xbc4a3994u, e15=0xff00d825u, e14=0x1e3b4ffdu;
    u32 e13=0x2c210e77u, e12=0x91df32a8u, e11=0x2862ed10u, vt=0x0fd4b117u;
    u64 expT = 1504512ULL;
    if (argc >= 10) {
        e17=(u32)strtoul(argv[1],NULL,16); e16=(u32)strtoul(argv[2],NULL,16);
        e15=(u32)strtoul(argv[3],NULL,16); e14=(u32)strtoul(argv[4],NULL,16);
        e13=(u32)strtoul(argv[5],NULL,16); e12=(u32)strtoul(argv[6],NULL,16);
        e11=(u32)strtoul(argv[7],NULL,16); vt =(u32)strtoul(argv[8],NULL,16);
        expT=strtoull(argv[9],NULL,10);
    }
    int nt = 10;
    init_spine(e17,e16,e15,e14,e13,e12,e11,vt,expT);
    build_full_csr(nt);

    double l2_std=0, lcb_std=0, l2_ber=0, lcb_ber=0;
    run_weighted_smc(&l2_std, &lcb_std, &l2_ber, &lcb_ber);

    double ns_sc = bench_comp("Scalar SHA-39 (unrolled)", compress39_scalar_unrolled, nt, 200000000ULL);
    double ns_hw = 0.0;
#ifdef __ARM_FEATURE_SHA2
    ns_hw = bench_comp("ARMv8 HW SHA256-39", compress39_hw_sha256, nt, 500000000ULL);
#endif
    printf("\n");

    /* 1. EXACT FIRST-COLLISION BERNOULLI MODE (B=1, s_max==1 IDENTICALLY, ZERO clustering gap!) */
    bench_live("BERNOULLI B=1 (16-CV pref, scalar CV) [EXACT 1ST-COLL!]", nt, 0, 1, 0, 320000000ULL, ns_sc, ns_hw, l2_ber, lcb_ber);
#ifdef __ARM_FEATURE_SHA2
    bench_live("BERNOULLI B=1 (16-CV pref, HW SHA CV) [EXACT 1ST-COLL!]", nt, 0, 1, 1, 320000000ULL, ns_sc, ns_hw, l2_ber, lcb_ber);
#endif

    /* 2. EXPECTED COLLISION FULL-ROOT MODES (B=16, B=32, B=64) */
    bench_live("EXPECTED B=16 FULL-ROOT (scalar CV)", nt, 1, 16, 0, 640000000ULL, ns_sc, ns_hw, l2_std, lcb_std);
    bench_live("EXPECTED B=32 FULL-ROOT (scalar CV)", nt, 1, 32, 0, 640000000ULL, ns_sc, ns_hw, l2_std, lcb_std);
    bench_live("EXPECTED B=64 FULL-ROOT (scalar CV)", nt, 1, 64, 0, 640000000ULL, ns_sc, ns_hw, l2_std, lcb_std);
#ifdef __ARM_FEATURE_SHA2
    bench_live("EXPECTED B=64 FULL-ROOT (HW SHA CV)", nt, 1, 64, 1, 640000000ULL, ns_sc, ns_hw, l2_std, lcb_std);
#endif

    free(g_roots); free(g_nibbles); free(g_blk_off);
    return 0;
}
