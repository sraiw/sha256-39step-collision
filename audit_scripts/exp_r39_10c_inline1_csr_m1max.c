/*
 * exp_r39_10c_inline1_csr_m1max.c — Experiment A2 Upgrade: 25.58 GiB INLINE-1 128B-Aligned CSR!
 *
 * Breakthrough cache-line layout for Apple Silicon (128-byte cache lines, 64 GiB RAM):
 *   - Packs 26 Q0 buckets into ONE exact 128-byte cache line:
 *       u32     r0[26];     (104 B — FIRST root stored INLINE! 0 extra DRAM reads for k=0 and k=1!)
 *       u32     ovf_base;   (  4 B — base offset into g_ovf for buckets with k >= 2)
 *       uint8_t nib[13];    ( 13 B — 26 packed 4-bit exact counts k[0..25], max 14)
 *       uint8_t csum_half;  (  1 B — sum_{j=0..12} max(0, k[j]-1), <= 169)
 *       uint8_t pad[6];     (  6 B — exact 128-byte cache line!)
 *   - Persistent RSS: 19.692 GiB (g_blks) + 5.886 GiB (g_ovf) = 25.578 GiB (100% FULL 2^32 COVERAGE!)
 *   - Random DRAM reads per outer a0:
 *       * Full-root: 1.000 (Blk128) + 0.264 (g_ovf when k>=2) = 1.264 reads/a0! (down from 2.632 & 1.632!)
 *       * Bernoulli A_ber (B=1): 1.000 + ~0.140 = 1.140 reads/a0!
 *   - Eliminates M1 Max 8P+2E straggler stall via atomic dynamic work-stealing on BOTH SHA-39 baseline
 *     calibrations AND CSR benchmarks (100% apples-to-apples!).
 *   - Benchmarks Full-root (B=64, B=256), A_1hit (B=256, s_max=1), and A_ber (B=1, s_max=1), verifying
 *     1,000,002 random+edge Q0^{-1} lookups AND 100% of live standard-IV r=0..17 hits bit-for-bit!
 *
 * Build on M1 Max:
 *   clang -O3 -mcpu=apple-m1 -march=armv8.2-a+sha2 -Wall -Wextra -pthread \
 *         exp_r39_10c_inline1_csr_m1max.c -lm -o r39_inline1
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#ifdef __ARM_FEATURE_SHA2
#include <arm_neon.h>
#endif

typedef uint32_t u32;
typedef uint64_t u64;

static const u32 IV256[8] = {
    0x6a09e667u,0xbb67ae85u,0x3c6ef372u,0xa54ff53au,
    0x510e527fu,0x9b05688cu,0x1f83d9abu,0x5be0cd19u
};
static const u32 K39[39] = {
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
static inline u32 s1(u32 x) { return ror(x, 17) ^ ror(x, 19) ^ (x >> 10); }
static inline u32 CH(u32 x, u32 y, u32 z) { return (x & y) ^ (~x & z); }
static inline u32 MJ(u32 x, u32 y, u32 z) { return (x & y) ^ (x & z) ^ (y & z); }
static inline u32 Q0(u32 u) { return s0(u) - u; }

static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

/* ==================== Optimal Unrolled Scalar + ARMv8 HW SHA-256 (39 Steps) ==================== */
#define R_SC(a,b,c,d,e,f,g,h,w,k) do { \
    u32 _t1 = (h) + S1(e) + CH(e,f,g) + (k) + (w); \
    u32 _t2 = S0(a) + MJ(a,b,c); \
    (d) += _t1; (h) = _t1 + _t2; \
} while (0)
#define W_UP(i) (W[(i)&15] = s1(W[((i)-2)&15]) + W[((i)-7)&15] + s0(W[((i)-15)&15]) + W[(i)&15])

static void compress39_scalar_unrolled(const u32 iv[8], const u32 msg[16], u32 out[8]) {
    u32 W[16]; memcpy(W, msg, 64);
    u32 a=iv[0],b=iv[1],c=iv[2],d=iv[3],e=iv[4],f=iv[5],g=iv[6],h=iv[7];
    R_SC(a,b,c,d,e,f,g,h,W[0],K39[0]);   R_SC(h,a,b,c,d,e,f,g,W[1],K39[1]);
    R_SC(g,h,a,b,c,d,e,f,W[2],K39[2]);   R_SC(f,g,h,a,b,c,d,e,W[3],K39[3]);
    R_SC(e,f,g,h,a,b,c,d,W[4],K39[4]);   R_SC(d,e,f,g,h,a,b,c,W[5],K39[5]);
    R_SC(c,d,e,f,g,h,a,b,W[6],K39[6]);   R_SC(b,c,d,e,f,g,h,a,W[7],K39[7]);
    R_SC(a,b,c,d,e,f,g,h,W[8],K39[8]);   R_SC(h,a,b,c,d,e,f,g,W[9],K39[9]);
    R_SC(g,h,a,b,c,d,e,f,W[10],K39[10]); R_SC(f,g,h,a,b,c,d,e,W[11],K39[11]);
    R_SC(e,f,g,h,a,b,c,d,W[12],K39[12]); R_SC(d,e,f,g,h,a,b,c,W[13],K39[13]);
    R_SC(c,d,e,f,g,h,a,b,W[14],K39[14]); R_SC(b,c,d,e,f,g,h,a,W[15],K39[15]);
    R_SC(a,b,c,d,e,f,g,h,W_UP(16),K39[16]); R_SC(h,a,b,c,d,e,f,g,W_UP(17),K39[17]);
    R_SC(g,h,a,b,c,d,e,f,W_UP(18),K39[18]); R_SC(f,g,h,a,b,c,d,e,W_UP(19),K39[19]);
    R_SC(e,f,g,h,a,b,c,d,W_UP(20),K39[20]); R_SC(d,e,f,g,h,a,b,c,W_UP(21),K39[21]);
    R_SC(c,d,e,f,g,h,a,b,W_UP(22),K39[22]); R_SC(b,c,d,e,f,g,h,a,W_UP(23),K39[23]);
    R_SC(a,b,c,d,e,f,g,h,W_UP(24),K39[24]); R_SC(h,a,b,c,d,e,f,g,W_UP(25),K39[25]);
    R_SC(g,h,a,b,c,d,e,f,W_UP(26),K39[26]); R_SC(f,g,h,a,b,c,d,e,W_UP(27),K39[27]);
    R_SC(e,f,g,h,a,b,c,d,W_UP(28),K39[28]); R_SC(d,e,f,g,h,a,b,c,W_UP(29),K39[29]);
    R_SC(c,d,e,f,g,h,a,b,W_UP(30),K39[30]); R_SC(b,c,d,e,f,g,h,a,W_UP(31),K39[31]);
    R_SC(a,b,c,d,e,f,g,h,W_UP(32),K39[32]); R_SC(h,a,b,c,d,e,f,g,W_UP(33),K39[33]);
    R_SC(g,h,a,b,c,d,e,f,W_UP(34),K39[34]); R_SC(f,g,h,a,b,c,d,e,W_UP(35),K39[35]);
    R_SC(e,f,g,h,a,b,c,d,W_UP(36),K39[36]); R_SC(d,e,f,g,h,a,b,c,W_UP(37),K39[37]);
    R_SC(c,d,e,f,g,h,a,b,W_UP(38),K39[38]);
    out[0]=b+iv[0]; out[1]=c+iv[1]; out[2]=d+iv[2]; out[3]=e+iv[3];
    out[4]=f+iv[4]; out[5]=g+iv[5]; out[6]=h+iv[6]; out[7]=a+iv[7];
}

#ifdef __ARM_FEATURE_SHA2
static inline void compress39_hw_sha256(const u32 iv[8], const u32 msg[16], u32 out[8]) {
    uint32x4_t abcd = vld1q_u32(iv), efgh = vld1q_u32(iv + 4);
    uint32x4_t abcd0 = abcd, efgh0 = efgh;
    uint32x4_t w0 = vld1q_u32(msg), w1 = vld1q_u32(msg+4), w2 = vld1q_u32(msg+8), w3 = vld1q_u32(msg+12);
    uint32x4_t t, tmp;
#define HW4(W, KOFF) do { \
    t = vaddq_u32(W, vld1q_u32(K39 + (KOFF))); tmp = abcd; \
    abcd = vsha256hq_u32(abcd, efgh, t); efgh = vsha256h2q_u32(efgh, tmp, t); \
} while (0)
#define SU(A,B,C,D) (A = vsha256su1q_u32(vsha256su0q_u32(A, B), C, D))
    HW4(w0, 0);  SU(w0, w1, w2, w3);
    HW4(w1, 4);  SU(w1, w2, w3, w0);
    HW4(w2, 8);  SU(w2, w3, w0, w1);
    HW4(w3, 12); SU(w3, w0, w1, w2);
    HW4(w0, 16); SU(w0, w1, w2, w3);
    HW4(w1, 20); SU(w1, w2, w3, w0);
    HW4(w2, 24); SU(w2, w3, w0, w1);
    HW4(w3, 28); SU(w3, w0, w1, w2);
    HW4(w0, 32); SU(w0, w1, w2, w3);
    u32 st[8], w36[4]; vst1q_u32(st, abcd); vst1q_u32(st+4, efgh); vst1q_u32(w36, w1);
    u32 a=st[0],b=st[1],c=st[2],d=st[3],e=st[4],f=st[5],g=st[6],h=st[7];
    R_SC(a,b,c,d,e,f,g,h,w36[0],K39[36]);
    R_SC(h,a,b,c,d,e,f,g,w36[1],K39[37]);
    R_SC(g,h,a,b,c,d,e,f,w36[2],K39[38]);
    u32 fin[8]={f,g,h,a,b,c,d,e};
    vst1q_u32(out, vaddq_u32(vld1q_u32(fin), abcd0));
    vst1q_u32(out+4, vaddq_u32(vld1q_u32(fin+4), efgh0));
}
#endif

/* ==================== 25.58 GiB INLINE-1 128B-Aligned CSR ==================== */
#define N_G (1ULL << 32)
#define GRP 26u
#define N_BLK26 ((N_G + GRP - 1ULL) / GRP) /* 165,191,050 blocks -> 19.692 GiB */

typedef struct __attribute__((aligned(128))) {
    u32     r0[26];     /* 104 B: FIRST root inline! */
    u32     ovf_base;   /*   4 B: base index in g_ovf for extra roots (k >= 2) */
    uint8_t nib[13];    /*  13 B: 26 packed 4-bit exact counts k[0..25] */
    uint8_t csum_half;  /*   1 B: sum_{j=0..12} max(0, k[j]-1) */
    uint8_t pad[6];     /*   6 B */
} Inline1Blk128;
_Static_assert(sizeof(Inline1Blk128) == 128, "Inline1Blk128 must be exactly 128 bytes");

static Inline1Blk128 *g_blks = NULL;
static u32 *g_ovf = NULL;
static u64 g_n_ovf = 0;
static uint8_t *g_cnt = NULL;

/* Exact division by 26 for all u32 g in [0, 2^32-1]: ceil(2^35 / 26) = 0x4EC4EC4F */
static inline u32 div26(u32 g) { return (u32)(((u64)g * 0x4EC4EC4FULL) >> 35); }

/* Compute exact overflow index in g_ovf for (B, rem), called ONLY when k >= 2 (26.4% of lookups!) */
static inline u32 inline1_ovf_off(const Inline1Blk128 *B, u32 rem) {
    u32 sum = B->ovf_base;
    u32 j = 0u;
    if (rem >= 13u) { sum += (u32)B->csum_half; j = 13u; }
    for (; j < rem; j++) {
        u32 kj = (B->nib[j >> 1] >> ((j & 1u) << 2)) & 0xFu;
        sum += (kj > 1u) ? (kj - 1u) : 0u;
    }
    return sum;
}

typedef struct { int tid, nt; } BArg;
static void *bp1(void *arg) {
    BArg *ba = (BArg *)arg;
    u64 lo = ((u64)ba->tid * N_G) / (u64)ba->nt, hi = ((u64)(ba->tid + 1) * N_G) / (u64)ba->nt;
    for (u64 u = lo; u < hi; u++) __atomic_fetch_add(&g_cnt[Q0((u32)u)], 1u, __ATOMIC_RELAXED);
    return NULL;
}
static void *bp2(void *arg) {
    BArg *ba = (BArg *)arg;
    u64 lo = ((u64)ba->tid * N_G) / (u64)ba->nt, hi = ((u64)(ba->tid + 1) * N_G) / (u64)ba->nt;
    for (u64 u = lo; u < hi; u++) {
        u32 g = Q0((u32)u);
        u32 blk = div26(g), rem = g - blk * GRP;
        uint8_t pos = __atomic_fetch_add(&g_cnt[g], 1u, __ATOMIC_RELAXED);
        if (pos == 0u) {
            g_blks[blk].r0[rem] = (u32)u;
        } else {
            u32 off = inline1_ovf_off(&g_blks[blk], rem);
            g_ovf[off + (u32)(pos - 1u)] = (u32)u;
        }
    }
    return NULL;
}

static void build_inline1(int nt) {
    double t0 = now_sec();
    for (u64 t = 0; t < 2000; t++) {
        u32 g1 = (u32)t, g2 = (u32)(0xFFFFFFFFu - t), g3 = (u32)(t * 2147483u);
        if (div26(g1)!=g1/26u || div26(g2)!=g2/26u || div26(g3)!=g3/26u) { fprintf(stderr, "FATAL div26!\n"); exit(1); }
    }
    if (posix_memalign((void **)&g_blks, 128, N_BLK26 * sizeof(Inline1Blk128)) != 0) { fprintf(stderr, "FATAL align!\n"); exit(1); }
    g_cnt = (uint8_t *)calloc(N_G, 1);
    if (!g_cnt) { fprintf(stderr, "FATAL g_cnt!\n"); exit(1); }

    pthread_t th[32]; BArg ba[32];
    for (int t = 0; t < nt; t++) { ba[t] = (BArg){t, nt}; pthread_create(&th[t], NULL, bp1, &ba[t]); }
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);

    u64 sum_k = 0, sum_ovf = 0; u32 max_k = 0, max_half = 0;
    for (u64 b = 0; b < N_BLK26; b++) {
        Inline1Blk128 *B = &g_blks[b];
        B->ovf_base = (u32)sum_ovf;
        u64 g0 = b * (u64)GRP;
        u32 half = 0;
        for (u32 j = 0; j < 13u; j++) {
            u64 i0 = g0 + 2*j, i1 = i0 + 1;
            uint8_t c0 = (i0 < N_G) ? g_cnt[i0] : 0;
            uint8_t c1 = (i1 < N_G) ? g_cnt[i1] : 0;
            if (c0 > max_k) max_k = c0; if (c1 > max_k) max_k = c1;
            sum_k += (u64)c0 + (u64)c1;
            u32 o0 = (c0 > 1u) ? (u32)(c0 - 1u) : 0u;
            u32 o1 = (c1 > 1u) ? (u32)(c1 - 1u) : 0u;
            sum_ovf += (u64)o0 + (u64)o1;
            if (2*j < 13u) half += o0;
            if (2*j + 1u < 13u) half += o1;
            B->nib[j] = (uint8_t)((c0 & 0xFu) | ((c1 & 0xFu) << 4));
        }
        if (half > 255u) { fprintf(stderr, "FATAL half overflow!\n"); exit(1); }
        if (half > max_half) max_half = half;
        B->csum_half = (uint8_t)half;
    }
    if (sum_k != N_G || max_k != 14u) { fprintf(stderr, "FATAL sum_k=%llu max_k=%u\n", (unsigned long long)sum_k, max_k); exit(1); }
    g_n_ovf = sum_ovf;
    g_ovf = (u32 *)malloc(g_n_ovf * 4ULL);
    if (!g_ovf) { fprintf(stderr, "FATAL g_ovf!\n"); exit(1); }
    memset(g_cnt, 0, N_G);

    for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, bp2, &ba[t]);
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
    free(g_cnt); g_cnt = NULL;

    /* Self-test 1,000,002 roots incl. u=0 and 0xffffffff */
    u64 rs = 0x20261127cafeULL;
    for (int i = 0; i < 1000002; i++) {
        u32 u;
        if (i == 0) u = 0u;
        else if (i == 1) u = 0xFFFFFFFFu;
        else { rs += 0x9e3779b97f4a7c15ULL; u = (u32)(((rs ^ (rs >> 30)) * 0xbf58476d1ce4e5b9ULL) >> 32); }
        u32 g = Q0(u), blk = div26(g), rem = g - blk * GRP;
        const Inline1Blk128 *B = &g_blks[blk];
        u32 k = (B->nib[rem >> 1] >> ((rem & 1u) << 2)) & 0xFu;
        int fnd = 0;
        if (k >= 1u) {
            if (Q0(B->r0[rem]) != g) { fprintf(stderr, "FATAL r0!\n"); exit(1); }
            if (B->r0[rem] == u) fnd = 1;
        }
        if (k >= 2u) {
            u32 off = inline1_ovf_off(B, rem);
            for (u32 j = 0; j < k - 1u; j++) {
                if (Q0(g_ovf[off + j]) != g) { fprintf(stderr, "FATAL ovf!\n"); exit(1); }
                if (g_ovf[off + j] == u) fnd = 1;
            }
        }
        if (!fnd) { fprintf(stderr, "FATAL missing u=%08x!\n", u); exit(1); }
    }
    double gb_blk = (double)(N_BLK26 * sizeof(Inline1Blk128)) / (1024.0*1024.0*1024.0);
    double gb_ovf = (double)(g_n_ovf * 4ULL) / (1024.0*1024.0*1024.0);
    printf("[INLINE-1 CSR] Built in %.2fs | Persistent RSS = %.3f GiB (blks=%.3f + ovf=%.3f) | ovf=%.2f%% | max_half=%u | 1,000,002/1,000,002 PASS!\n\n",
           now_sec() - t0, gb_blk + gb_ovf, gb_blk, gb_ovf, 100.0*(double)g_n_ovf/(double)N_G, max_half);
    fflush(stdout);
}

/* ==================== Active |T|=1,504,512 Champion ==================== */
typedef struct {
    u32 A[22], E[22], W[18], dA[22], dE[22], dW[18];
    u32 v_star, c6, gamma9, gamma10, w16_star, w17_star, w14, w15, req_b30;
} SpineCfg;
static SpineCfg g_sp;

static void init_spine(void) {
    const u32 CV_V2[8]={0xaa79ff87u,0x65c5bb49u,0xd0a84bfdu,0x90ccc398u,0xfac64fb6u,0x4ff7998au,0xb1af5ec5u,0xaa1ed4d5u};
    const u32 MX_V2[16]={0x8334d670u,0x3813877eu,0xf19d46d5u,0x77556fc4u,0x902f98c7u,0x0500282cu,0xa4235533u,0x9100e365u,
                         0xa76f5fe2u,0x5eb3226du,0xdd603088u,0x00a467b3u,0xa95af91eu,0xb06304adu,0x43660038u,0xd80d950fu};
    const u32 DL[16]={0,0,0,0,0,0,0,0, 0x40000000u,0xf7801000u,0xc0000000u,0x0601dcd4u,0xffefe800u,0,0,0};
    u32 A0[22], A1[22], E0[22], E1[22], W0[18], W1[18];
    for (int i=0; i<16; i++) { W0[i]=MX_V2[i]; W1[i]=MX_V2[i]+DL[i]; }
    for (int i=16; i<18; i++) { W0[i]=s1(W0[i-2])+W0[i-7]+s0(W0[i-15])+W0[i-16]; W1[i]=s1(W1[i-2])+W1[i-7]+s0(W1[i-15])+W1[i-16]; }
    for (int j=0; j<4; j++) { A0[3-j]=A1[3-j]=CV_V2[j]; E0[3-j]=E1[3-j]=CV_V2[4+j]; }
    for (int r=0; r<18; r++) {
        int i=r+4;
        u32 e0=A0[i-4]+E0[i-4]+S1(E0[i-1])+CH(E0[i-1],E0[i-2],E0[i-3])+K39[r]+W0[r];
        A0[i]=e0-A0[i-4]+S0(A0[i-1])+MJ(A0[i-1],A0[i-2],A0[i-3]); E0[i]=e0;
        u32 e1=A1[i-4]+E1[i-4]+S1(E1[i-1])+CH(E1[i-1],E1[i-2],E1[i-3])+K39[r]+W1[r];
        A1[i]=e1-A1[i-4]+S0(A1[i-1])+MJ(A1[i-1],A1[i-2],A1[i-3]); E1[i]=e1;
    }
    for (int i=0; i<22; i++) { g_sp.dA[i]=A1[i]-A0[i]; g_sp.dE[i]=E1[i]-E0[i]; }
    for (int r=0; r<18; r++) g_sp.dW[r]=W1[r]-W0[r];
    E0[17]=0xa87dbd19u; E0[16]=0xbc4a3994u; E0[15]=0xff00d825u; E0[14]=0x1e3b4ffdu;
    E0[13]=0x2c210e77u; E0[12]=0x91df32a8u; E0[11]=0x2862ed10u;
    for (int idx=17; idx>=11; idx--) A0[idx-4]=E0[idx]-A0[idx]+S0(A0[idx-1])+MJ(A0[idx-1],A0[idx-2],A0[idx-3]);
    for (int r=11; r<=17; r++) { int i=r+4; W0[r]=E0[i]-A0[i-4]-E0[i-4]-S1(E0[i-1])-CH(E0[i-1],E0[i-2],E0[i-3])-K39[r]; }
    memcpy(g_sp.A,A0,sizeof(A0)); memcpy(g_sp.E,E0,sizeof(E0)); memcpy(g_sp.W,W0,sizeof(W0));
    g_sp.v_star=0x0fd4b117u; g_sp.c6=A0[10]-S0(A0[9])-MJ(A0[9],A0[8],A0[7]);
    g_sp.gamma9=E0[13]-2u*A0[9]+S0(A0[8])-S1(E0[12])-K39[9];
    g_sp.gamma10=E0[14]-A0[10]-g_sp.c6-S1(E0[13])-CH(E0[13],E0[12],E0[11])-K39[10];
    g_sp.w16_star=W0[16]; g_sp.w17_star=W0[17]; g_sp.w14=W0[14]; g_sp.w15=W0[15];
    g_sp.req_b30=(E0[11]>>30)&1u;
}

static inline int inF8(u32 w)  { return (s0(w + 0x40000000u) - s0(w)) == 0x087ff000u; }
static inline int inF9(u32 w)  { return (s0(w + 0xf7801000u) - s0(w)) == 0x03010000u; }
static inline int inF10(u32 w) { return (s0(w + 0xc0000000u) - s0(w)) == 0x087ff000u; }

static int verify_hit_full_forward(const u32 cv[8], u32 a0, u32 a1, u32 a2) {
    u32 A[22], E[22], W[18];
    for (int j=0; j<4; j++) { A[3-j]=cv[j]; E[3-j]=cv[4+j]; }
    A[4]=a0; A[5]=a1; A[6]=a2;
    for (int i=7; i<22; i++) A[i]=g_sp.A[i]; for (int i=11; i<22; i++) E[i]=g_sp.E[i];
    for (int idx=4; idx<=10; idx++) E[idx]=A[idx]+A[idx-4]-S0(A[idx-1])-MJ(A[idx-1],A[idx-2],A[idx-3]);
    for (int r=0; r<16; r++) { int i=r+4; W[r]=E[i]-A[i-4]-E[i-4]-S1(E[i-1])-CH(E[i-1],E[i-2],E[i-3])-K39[r]; }
    const u32 DL[16]={0,0,0,0,0,0,0,0, 0x40000000u,0xf7801000u,0xc0000000u,0x0601dcd4u,0xffefe800u,0,0,0};
    u32 Wx[18], Wy[18];
    for (int i=0; i<16; i++) { Wx[i]=W[i]; Wy[i]=W[i]+DL[i]; }
    for (int i=16; i<18; i++) { Wx[i]=s1(Wx[i-2])+Wx[i-7]+s0(Wx[i-15])+Wx[i-16]; Wy[i]=s1(Wy[i-2])+Wy[i-7]+s0(Wy[i-15])+Wy[i-16]; }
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
    for (int i=18; i<22; i++) if (Ax[i]!=g_sp.A[i]||Ex[i]!=g_sp.E[i]||(Ay[i]-Ax[i])!=g_sp.dA[i]||(Ey[i]-Ex[i])!=g_sp.dE[i]) return 0;
    return 1;
}

static inline u64 sm64(u64 *s) {
    u64 z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

/* Helper to test a single w1 root after passing inF9 */
static inline void test_w1_hit(const u32 cv[8], u32 a0, u32 e0, u32 w1, u32 a1,
                               u32 c17_fixed, u32 a8, u32 a7, u32 e12, u32 e11, u32 c6,
                               u32 v_star, u32 g10, u32 req_b30, u32 gamma8_const, u32 c5_base,
                               int ber_mode, u64 *rng, u64 *lh, u64 *lok, u64 *lf, int *hit_flag) {
    u32 e1 = cv[2] - S0(a0) - MJ(a0, cv[0], cv[1]) + a1;
    u32 c2 = 0u - S0(a1) - MJ(a1, a0, cv[0]) - cv[5] - S1(e1) - CH(e1, e0, cv[4]) - K39[2];
    u32 g17 = c17_fixed - c2 - w1;
    u32 blk2 = div26(g17), rem2 = g17 - blk2 * GRP;
    const Inline1Blk128 *B2 = &g_blks[blk2];
    u32 n2 = (B2->nib[rem2 >> 1] >> ((rem2 & 1u) << 2)) & 0xFu;
    if (n2 == 0u) return;

    u32 w2_list[16];
    if (ber_mode) {
        u32 idx = (n2 == 1u) ? 0u : (u32)(sm64(rng) % (u64)n2);
        w2_list[0] = (idx == 0u) ? B2->r0[rem2] : g_ovf[inline1_ovf_off(B2, rem2) + (idx - 1u)];
        n2 = 1u;
    } else {
        w2_list[0] = B2->r0[rem2];
        if (n2 >= 2u) {
            u32 off2 = inline1_ovf_off(B2, rem2);
            for (u32 j = 0; j < n2 - 1u; j++) w2_list[1u + j] = g_ovf[off2 + j];
        }
    }
    for (u32 i2 = 0; i2 < n2; i2++) {
        u32 a2 = w2_list[i2] - c2, e10 = a2 + c6;
        if (((e10 >> 30) & 1u) != req_b30) continue;
        if ((MJ(a8, a7, a2) - CH(e12, e11, e10)) != v_star) continue;
        if (!inF10(g10 - a2)) continue;
        u32 c5 = c5_base - MJ(a8, a7, a2);
        u32 w8 = gamma8_const + MJ(a7, a2, a1) - CH(e11, e10, a1 + c5) - a0;
        if (!inF8(w8)) continue;
        (*lh)++;
        if (verify_hit_full_forward(cv, a0, a1, a2)) (*lok)++; else (*lf)++;
        if (hit_flag) *hit_flag = 1;
    }
}

/* Dynamic atomic work-stealing counters (eliminates 8P+2E straggler stall!) */
static u64 g_dyn_next = 0, g_dyn_total = 0;
typedef void (*CompFn)(const u32 iv[8], const u32 msg[16], u32 out[8]);
typedef struct { u32 sink; CompFn fn; u64 done; } CalArg;

static void *cal_thr(void *arg) {
    CalArg *ca = (CalArg *)arg;
    u32 msg[16]={1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}, out[8], acc=0;
    const u64 CHUNK = 65536ULL;
    u64 done = 0;
    for (;;) {
        u64 s = __atomic_fetch_add(&g_dyn_next, CHUNK, __ATOMIC_RELAXED);
        if (s >= g_dyn_total) break;
        u64 e = s + CHUNK; if (e > g_dyn_total) e = g_dyn_total;
        for (u64 i = s; i < e; i++) { msg[0] = (u32)i; ca->fn(IV256, msg, out); acc ^= out[0]; }
        done += (e - s);
    }
    ca->sink = acc; ca->done = done;
    return NULL;
}

static double bench_comp(const char *lbl, CompFn fn, int nt, u64 tot) {
    pthread_t th[32]; CalArg ca[32];
    g_dyn_next = 0; g_dyn_total = tot;
    double t0 = now_sec();
    for (int t = 0; t < nt; t++) { ca[t] = (CalArg){0, fn, 0}; pthread_create(&th[t], NULL, cal_thr, &ca[t]); }
    u32 s = 0; u64 sum_d = 0;
    for (int t = 0; t < nt; t++) { pthread_join(th[t], NULL); s ^= ca[t].sink; sum_d += ca[t].done; }
    double dt = now_sec() - t0, ns = (dt * 1e9) / (double)sum_d;
    printf("[CAL] %-24s (%2d thr, dyn): %6.2f ns/comp (%6.2f M/s) [sink=%08x]\n", lbl, nt, ns, 1e3/ns, s);
    return ns;
}

typedef struct { int tid, mode, B, use_hw; u64 tot_a0, tot_hits, tot_ok, tot_fail; } RunW;

static void *run_worker(void *arg) {
    RunW *rw = (RunW *)arg;
    u64 rng = 0x20261127e001ULL + (u64)rw->tid * 0x100000001b3ULL + (u64)rw->B * 1337ULL + (u64)rw->mode * 77777ULL;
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
    u64 lh=0, lok=0, lf=0, done_a0=0;
    const u64 CHUNK = 512ULL; /* batches per atomic claim */

    if (rw->mode == 0 || rw->mode == 2) {
        /* mode=0: Full-root (B=64 or 256 in 64-item L1d sub-batches)
         * mode=2: A_1hit (B=256, stops CV after first verified prefix hit -> s_max=1 identically!) */
        int B = rw->B, stop_on_hit = (rw->mode == 2);
        u32 cv[8], a0_arr[64], f1_arr[64], e0_arr[64], g16_arr[64], r0_arr[64], off1[64], k1[64];
        for (;;) {
            u64 s = __atomic_fetch_add(&g_dyn_next, CHUNK, __ATOMIC_RELAXED);
            if (s >= g_dyn_total) break;
            u64 e = s + CHUNK; if (e > g_dyn_total) e = g_dyn_total;
            for (u64 ent = s; ent < e; ent++) {
                msg0[1] = (u32)ent; msg0[2] = (u32)(ent >> 32);
#ifdef __ARM_FEATURE_SHA2
                if (rw->use_hw) compress39_hw_sha256(IV256, msg0, cv); else
#endif
                compress39_scalar_unrolled(IV256, msg0, cv);
                u32 t2_0 = S0(cv[0]) + MJ(cv[0], cv[1], cv[2]);
                u32 k0 = 0u - t2_0 - cv[7] - S1(cv[4]) - CH(cv[4], cv[5], cv[6]) - K39[0];
                u32 g16_base = c16_fixed - k0 + cv[6], cv3_m_t20 = cv[3] - t2_0;

                int cv_hit = 0;
                for (int base_b = 0; base_b < B && !cv_hit; base_b += 64) {
                    int nsub = (B - base_b < 64) ? (B - base_b) : 64;
                    /* Pass 1: single 128B cache-line prefetch per a0! */
                    for (int b = 0; b < nsub; b++) {
                        u32 a0 = (u32)(sm64(&rng) >> 32), e0 = a0 + cv3_m_t20;
                        u32 f1 = S0(a0) + MJ(a0, cv[0], cv[1]) + S1(e0) + CH(e0, cv[4], cv[5]);
                        u32 g16 = g16_base + f1 - a0;
                        a0_arr[b]=a0; f1_arr[b]=f1; e0_arr[b]=e0; g16_arr[b]=g16;
                        __builtin_prefetch(&g_blks[div26(g16)], 0, 0);
                    }
                    /* Pass 2: read INLINE r0 (ZERO 2nd read for k=0 & k=1 = 73.6%!!); prefetch g_ovf ONLY for k>=2 (26.4%) */
                    for (int b = 0; b < nsub; b++) {
                        u32 g = g16_arr[b], blk = div26(g), rem = g - blk * GRP;
                        const Inline1Blk128 *B1 = &g_blks[blk];
                        u32 k = (B1->nib[rem >> 1] >> ((rem & 1u) << 2)) & 0xFu;
                        k1[b] = k;
                        if (k >= 1u) {
                            r0_arr[b] = B1->r0[rem];
                            if (k >= 2u) {
                                off1[b] = inline1_ovf_off(B1, rem);
                                __builtin_prefetch(&g_ovf[off1[b]], 0, 0);
                            }
                        }
                    }
                    /* Pass 3: test inline r0 + overflow roots (if k>=2) */
                    for (int b = 0; b < nsub; b++) {
                        u32 n1 = k1[b]; if (n1 == 0u) continue;
                        u32 a0=a0_arr[b], f1=f1_arr[b], e0=e0_arr[b], a1_base=f1+cv[6]+K39[1];
                        u32 w1_0 = r0_arr[b], a1_0 = w1_0 + a1_base;
                        if (inF9(gv9 - a1_0)) {
                            test_w1_hit(cv, a0, e0, w1_0, a1_0, c17_fixed, a8, a7, e12, e11, c6,
                                        v_star, g10, req_b30, gamma8_const, c5_base, 0, &rng, &lh, &lok, &lf,
                                        stop_on_hit ? &cv_hit : NULL);
                            if (cv_hit) break;
                        }
                        if (n1 >= 2u) {
                            u32 off = off1[b];
                            for (u32 i1 = 0; i1 < n1 - 1u; i1++) {
                                u32 w1 = g_ovf[off + i1], a1 = w1 + a1_base;
                                if (!inF9(gv9 - a1)) continue;
                                test_w1_hit(cv, a0, e0, w1, a1, c17_fixed, a8, a7, e12, e11, c6,
                                            v_star, g10, req_b30, gamma8_const, c5_base, 0, &rng, &lh, &lok, &lf,
                                            stop_on_hit ? &cv_hit : NULL);
                                if (cv_hit) break;
                            }
                            if (cv_hit) break;
                        }
                    }
                    done_a0 += (u64)nsub;
                }
            }
        }
    } else {
        /* mode=1: Bernoulli A_ber (B=1, 32-CV prefetched, s_max=1 -> ONLY 1.14 random DRAM reads/a0!!) */
        u32 cvs[32][8], a0_arr[32], f1_arr[32], e0_arr[32], g16_arr[32], w1_arr[32], ovf_idx[32];
        uint8_t state[32]; /* 0=empty, 1=ready inline r0, 2=need g_ovf[ovf_idx] */
        for (;;) {
            u64 s = __atomic_fetch_add(&g_dyn_next, CHUNK, __ATOMIC_RELAXED);
            if (s >= g_dyn_total) break;
            u64 e = s + CHUNK; if (e > g_dyn_total) e = g_dyn_total;
            for (u64 bt = s; bt < e; bt++) {
                u64 ent0 = bt * 32ULL;
                for (int b = 0; b < 32; b++) {
                    u64 ent = ent0 + (u64)b;
                    msg0[1] = (u32)ent; msg0[2] = (u32)(ent >> 32);
#ifdef __ARM_FEATURE_SHA2
                    if (rw->use_hw) compress39_hw_sha256(IV256, msg0, cvs[b]); else
#endif
                    compress39_scalar_unrolled(IV256, msg0, cvs[b]);
                    const u32 *cv = cvs[b];
                    u32 t2_0 = S0(cv[0]) + MJ(cv[0], cv[1], cv[2]);
                    u32 k0 = 0u - t2_0 - cv[7] - S1(cv[4]) - CH(cv[4], cv[5], cv[6]) - K39[0];
                    u32 a0 = (u32)(sm64(&rng) >> 32), e0 = a0 + cv[3] - t2_0;
                    u32 f1 = S0(a0) + MJ(a0, cv[0], cv[1]) + S1(e0) + CH(e0, cv[4], cv[5]);
                    u32 g16 = c16_fixed - k0 + cv[6] + f1 - a0;
                    a0_arr[b]=a0; f1_arr[b]=f1; e0_arr[b]=e0; g16_arr[b]=g16;
                    __builtin_prefetch(&g_blks[div26(g16)], 0, 0);
                }
                for (int b = 0; b < 32; b++) {
                    u32 g = g16_arr[b], blk = div26(g), rem = g - blk * GRP;
                    const Inline1Blk128 *B1 = &g_blks[blk];
                    u32 k = (B1->nib[rem >> 1] >> ((rem & 1u) << 2)) & 0xFu;
                    if (k == 0u) { state[b] = 0; continue; }
                    u32 pick = (k == 1u) ? 0u : (u32)(sm64(&rng) % (u64)k);
                    if (pick == 0u) {
                        w1_arr[b] = B1->r0[rem]; state[b] = 1;
                    } else {
                        ovf_idx[b] = inline1_ovf_off(B1, rem) + (pick - 1u);
                        __builtin_prefetch(&g_ovf[ovf_idx[b]], 0, 0);
                        state[b] = 2;
                    }
                }
                for (int b = 0; b < 32; b++) {
                    if (state[b] == 0) continue;
                    u32 w1 = (state[b] == 1) ? w1_arr[b] : g_ovf[ovf_idx[b]];
                    const u32 *cv = cvs[b];
                    u32 a0=a0_arr[b], f1=f1_arr[b], e0=e0_arr[b], a1=w1+f1+cv[6]+K39[1];
                    if (!inF9(gv9 - a1)) continue;
                    test_w1_hit(cv, a0, e0, w1, a1, c17_fixed, a8, a7, e12, e11, c6,
                                v_star, g10, req_b30, gamma8_const, c5_base, 1, &rng, &lh, &lok, &lf, NULL);
                }
                done_a0 += 32ULL;
            }
        }
    }
    rw->tot_a0 = done_a0; rw->tot_hits = lh; rw->tot_ok = lok; rw->tot_fail = lf;
    return NULL;
}

static void run_bench(const char *tag, int nt, int mode, int B, int use_hw, u64 tot_a0,
                      double ns_sc, double ns_hw, double l2_base, double l2_lcb) {
    pthread_t th[32]; RunW rw[32];
    g_dyn_next = 0;
    g_dyn_total = (mode == 1) ? (tot_a0 / 32ULL) : (tot_a0 / (u64)B);
    double t0 = now_sec();
    for (int t = 0; t < nt; t++) {
        memset(&rw[t], 0, sizeof(rw[t]));
        rw[t].tid=t; rw[t].mode=mode; rw[t].B=B; rw[t].use_hw=use_hw;
        pthread_create(&th[t], NULL, run_worker, &rw[t]);
    }
    u64 sa0=0, sh=0, sok=0, sf=0;
    for (int t = 0; t < nt; t++) { pthread_join(th[t], NULL); sa0+=rw[t].tot_a0; sh+=rw[t].tot_hits; sok+=rw[t].tot_ok; sf+=rw[t].tot_fail; }
    double dt = now_sec() - t0, ns_a0 = (dt * 1e9) / (double)sa0;
    double ce_sc = ns_a0 / ns_sc, ce_hw = ns_hw > 0 ? ns_a0 / ns_hw : 0.0;
    printf("[%s] (%.2f ns/a0 | %.2f M a0/s)\n", tag, ns_a0, (double)sa0 / (dt * 1e6));
    printf("  vs SCALAR SHA-39: c_eff=%.3f (%+.4fb) => TOTAL = 2^%.2f (99%% LCB 2^%.2f)\n",
           ce_sc, log2(ce_sc), l2_base + log2(ce_sc), l2_lcb + log2(ce_sc));
    if (ns_hw > 0)
        printf("  vs ARMv8 HW SHA : c_eff=%.3f (%+.4fb) => TOTAL = 2^%.2f (99%% LCB 2^%.2f)\n",
               ce_hw, log2(ce_hw), l2_base + log2(ce_hw), l2_lcb + log2(ce_hw));
    printf("  Live r=0..17 hits: %llu verified %llu/%llu (fail=%llu)\n\n",
           (unsigned long long)sh, (unsigned long long)sok, (unsigned long long)sh, (unsigned long long)sf);
    fflush(stdout);
    if (sf > 0) exit(1);
}

int main(void) {
    int nt = 10;
    init_spine();
    build_inline1(nt);
    double ns_sc = bench_comp("Scalar SHA-39 (unrolled)", compress39_scalar_unrolled, nt, 300000000ULL);
    double ns_hw = 0.0;
#ifdef __ARM_FEATURE_SHA2
    ns_hw = bench_comp("ARMv8 HW SHA256-39", compress39_hw_sha256, nt, 800000000ULL);
#endif
    printf("\n");
    const double L2_EXP = 95.6007, LCB_EXP = 95.7979;
    const double L2_BER = 96.9098, LCB_BER = 97.1144;

    run_bench("INLINE-1 FULL-ROOT B=64  (scalar CV)", nt, 0,  64, 0, 1280000000ULL, ns_sc, ns_hw, L2_EXP, LCB_EXP);
    run_bench("INLINE-1 FULL-ROOT B=256 (scalar CV)", nt, 0, 256, 0, 1280000000ULL, ns_sc, ns_hw, L2_EXP, LCB_EXP);
#ifdef __ARM_FEATURE_SHA2
    run_bench("INLINE-1 FULL-ROOT B=256 (HW SHA CV)", nt, 0, 256, 1, 1280000000ULL, ns_sc, ns_hw, L2_EXP, LCB_EXP);
#endif
    run_bench("INLINE-1 A_1hit    B=256 (scalar CV)", nt, 2, 256, 0, 1280000000ULL, ns_sc, ns_hw, L2_EXP, LCB_EXP);
    run_bench("INLINE-1 BERNOULLI B=1   (scalar CV)", nt, 1,   1, 0,  640000000ULL, ns_sc, ns_hw, L2_BER, LCB_BER);
#ifdef __ARM_FEATURE_SHA2
    run_bench("INLINE-1 BERNOULLI B=1   (HW SHA CV)", nt, 1,   1, 1,  640000000ULL, ns_sc, ns_hw, L2_BER, LCB_BER);
#endif

    free(g_ovf); free(g_blks);
    return 0;
}
