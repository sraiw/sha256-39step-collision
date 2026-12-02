/*
 * exp_r39_7_full_csr_m1max.c — Real 18.25 GiB Full-Coverage CSR Q0^{-1} Engine,
 * Referee-Hardened Complete-Entry c_16 Hardware Calibration (Unrolled Scalar + ARMv8 SHA256 HW),
 * Prefetched vs Unprefetched Ablation, & Live Full-Forward (r=0..17) Verifier on 64 GiB Apple M1 Max!
 *
 * Persistent CSR Payload = EXACTLY 18.25 GiB (19,595,788,288 bytes):
 *   - roots[2^32]         = 16.00 GiB (ALL 2^32 u in [0, 2^32), including u=0, ZERO truncation!)
 *   - nibbles[2^31]       =  2.00 GiB (exact 4-bit multiplicity K(g) in [0..14] per g)
 *   - blk_off[2^26 + 1]   =  0.25 GiB (exact 32-bit prefix offset per 64-entry block)
 *
 * Build on M1 Max:
 *   clang -O3 -mcpu=apple-m1 -Wall -Wextra -pthread exp_r39_7_full_csr_m1max.c -lm -o r39_full_csr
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

/* ==================== 1. Fully-Unrolled Optimal Scalar 39-Step SHA-256 ==================== */
#define RND(a,b,c,d,e,f,g,h,k,w) do { \
    u32 _t1 = (h) + S1(e) + CH(e,f,g) + (k) + (w); \
    u32 _t2 = S0(a) + MJ(a,b,c); \
    (d) += _t1; \
    (h) = _t1 + _t2; \
} while (0)

#define WEXP(i) (W[(i)&15] += s1(W[((i)-2)&15]) + W[((i)-7)&15] + s0(W[((i)-15)&15]))

__attribute__((noinline))
static void compress39_scalar_unrolled(const u32 iv[8], const u32 msg[16], u32 out[8]) {
    u32 W[16];
    for (int i = 0; i < 16; i++) W[i] = msg[i];
    u32 a = iv[0], b = iv[1], c = iv[2], d = iv[3];
    u32 e = iv[4], f = iv[5], g = iv[6], h = iv[7];

    RND(a,b,c,d,e,f,g,h, K39[ 0], W[ 0]); RND(h,a,b,c,d,e,f,g, K39[ 1], W[ 1]);
    RND(g,h,a,b,c,d,e,f, K39[ 2], W[ 2]); RND(f,g,h,a,b,c,d,e, K39[ 3], W[ 3]);
    RND(e,f,g,h,a,b,c,d, K39[ 4], W[ 4]); RND(d,e,f,g,h,a,b,c, K39[ 5], W[ 5]);
    RND(c,d,e,f,g,h,a,b, K39[ 6], W[ 6]); RND(b,c,d,e,f,g,h,a, K39[ 7], W[ 7]);
    RND(a,b,c,d,e,f,g,h, K39[ 8], W[ 8]); RND(h,a,b,c,d,e,f,g, K39[ 9], W[ 9]);
    RND(g,h,a,b,c,d,e,f, K39[10], W[10]); RND(f,g,h,a,b,c,d,e, K39[11], W[11]);
    RND(e,f,g,h,a,b,c,d, K39[12], W[12]); RND(d,e,f,g,h,a,b,c, K39[13], W[13]);
    RND(c,d,e,f,g,h,a,b, K39[14], W[14]); RND(b,c,d,e,f,g,h,a, K39[15], W[15]);

    RND(a,b,c,d,e,f,g,h, K39[16], WEXP(16)); RND(h,a,b,c,d,e,f,g, K39[17], WEXP(17));
    RND(g,h,a,b,c,d,e,f, K39[18], WEXP(18)); RND(f,g,h,a,b,c,d,e, K39[19], WEXP(19));
    RND(e,f,g,h,a,b,c,d, K39[20], WEXP(20)); RND(d,e,f,g,h,a,b,c, K39[21], WEXP(21));
    RND(c,d,e,f,g,h,a,b, K39[22], WEXP(22)); RND(b,c,d,e,f,g,h,a, K39[23], WEXP(23));
    RND(a,b,c,d,e,f,g,h, K39[24], WEXP(24)); RND(h,a,b,c,d,e,f,g, K39[25], WEXP(25));
    RND(g,h,a,b,c,d,e,f, K39[26], WEXP(26)); RND(f,g,h,a,b,c,d,e, K39[27], WEXP(27));
    RND(e,f,g,h,a,b,c,d, K39[28], WEXP(28)); RND(d,e,f,g,h,a,b,c, K39[29], WEXP(29));
    RND(c,d,e,f,g,h,a,b, K39[30], WEXP(30)); RND(b,c,d,e,f,g,h,a, K39[31], WEXP(31));

    RND(a,b,c,d,e,f,g,h, K39[32], WEXP(32)); RND(h,a,b,c,d,e,f,g, K39[33], WEXP(33));
    RND(g,h,a,b,c,d,e,f, K39[34], WEXP(34)); RND(f,g,h,a,b,c,d,e, K39[35], WEXP(35));
    RND(e,f,g,h,a,b,c,d, K39[36], WEXP(36)); RND(d,e,f,g,h,a,b,c, K39[37], WEXP(37));
    RND(c,d,e,f,g,h,a,b, K39[38], WEXP(38));

    /* After 39 rounds (39 % 8 == 7), rotated state is (b,c,d,e,f,g,h,a) */
    out[0] = iv[0] + b; out[1] = iv[1] + c; out[2] = iv[2] + d; out[3] = iv[3] + e;
    out[4] = iv[4] + f; out[5] = iv[5] + g; out[6] = iv[6] + h; out[7] = iv[7] + a;
}

/* Reference loop scalar SHA-39 (for cross-check & comparison) */
__attribute__((noinline))
static void compress39_scalar_loop(const u32 iv[8], const u32 msg[16], u32 out[8]) {
    u32 W[39];
    for (int i = 0; i < 16; i++) W[i] = msg[i];
    for (int i = 16; i < 39; i++) W[i] = s1(W[i-2]) + W[i-7] + s0(W[i-15]) + W[i-16];
    u32 a = iv[0], b = iv[1], c = iv[2], d = iv[3];
    u32 e = iv[4], f = iv[5], g = iv[6], h = iv[7];
    for (int i = 0; i < 39; i++) {
        u32 t1 = h + S1(e) + CH(e, f, g) + K39[i] + W[i];
        u32 t2 = S0(a) + MJ(a, b, c);
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    out[0] = iv[0] + a; out[1] = iv[1] + b; out[2] = iv[2] + c; out[3] = iv[3] + d;
    out[4] = iv[4] + e; out[5] = iv[5] + f; out[6] = iv[6] + g; out[7] = iv[7] + h;
}

#ifdef __ARM_FEATURE_SHA2
/* ARMv8.2-A Hardware SHA-256 (36 HW rounds via SHA256H/H2 + final 3 scalar rounds = EXACT 39-step!) */
__attribute__((noinline))
static void compress39_hw_sha256(const u32 iv[8], const u32 msg[16], u32 out[8]) {
    uint32x4_t abcd = vld1q_u32(iv);
    uint32x4_t efgh = vld1q_u32(iv + 4);
    uint32x4_t m0 = vld1q_u32(msg + 0);
    uint32x4_t m1 = vld1q_u32(msg + 4);
    uint32x4_t m2 = vld1q_u32(msg + 8);
    uint32x4_t m3 = vld1q_u32(msg + 12);
    uint32x4_t t, tmp;

#define HW4(r, mw) do { \
    t = vaddq_u32(mw, vld1q_u32(&K39[r])); \
    tmp = abcd; \
    abcd = vsha256hq_u32(abcd, efgh, t); \
    efgh = vsha256h2q_u32(efgh, tmp, t); \
} while (0)
#define HWSCHED(w0,w1,w2,w3) (w0 = vsha256su1q_u32(vsha256su0q_u32(w0, w1), w2, w3))

    HW4( 0, m0); HW4( 4, m1); HW4( 8, m2); HW4(12, m3);
    HWSCHED(m0, m1, m2, m3); HW4(16, m0);
    HWSCHED(m1, m2, m3, m0); HW4(20, m1);
    HWSCHED(m2, m3, m0, m1); HW4(24, m2);
    HWSCHED(m3, m0, m1, m2); HW4(28, m3);
    HWSCHED(m0, m1, m2, m3); HW4(32, m0);
    HWSCHED(m1, m2, m3, m0);

    u32 st[8], w36[4];
    vst1q_u32(st, abcd);
    vst1q_u32(st + 4, efgh);
    vst1q_u32(w36, m1);
    u32 a = st[0], b = st[1], c = st[2], d = st[3];
    u32 e = st[4], f = st[5], g = st[6], h = st[7];
    RND(a,b,c,d,e,f,g,h, K39[36], w36[0]);
    RND(h,a,b,c,d,e,f,g, K39[37], w36[1]);
    RND(g,h,a,b,c,d,e,f, K39[38], w36[2]);
    out[0] = iv[0] + f; out[1] = iv[1] + g; out[2] = iv[2] + h; out[3] = iv[3] + a;
    out[4] = iv[4] + b; out[5] = iv[5] + c; out[6] = iv[6] + d; out[7] = iv[7] + e;
}
#endif

/* ==================== Exact 18.25 GiB Full-Coverage CSR ==================== */
#define N_G       (1ULL << 32)
#define N_NIBBLE  (1ULL << 31)
#define BLK_SHIFT 6
#define N_BLK     (1ULL << (32 - BLK_SHIFT))

static u32     *g_roots   = NULL; /* 16.00 GiB */
static uint8_t *g_nibbles = NULL; /*  2.00 GiB */
static u32     *g_blk_off = NULL; /*  0.25 GiB (+ 1 sentinel) */
static uint8_t *g_tmp_cnt = NULL; /*  4.00 GiB temporary during build only */

static inline u32 csr_lookup(u32 g, u32 *k_out) {
    u32 blk = g >> BLK_SHIFT;
    u32 rem = g & 63u;
    const uint8_t *p = g_nibbles + ((u64)blk << 5);
    u32 base = g_blk_off[blk];
    u32 k = (rem & 1u) ? (u32)(p[rem >> 1] >> 4) : (u32)(p[rem >> 1] & 0xFu);
    *k_out = k;
    if (k == 0u) return 0u;

    u32 n_bytes = rem >> 1;
    u32 sum = 0;
    u32 full_u64 = n_bytes >> 3;
    const u64 *p64 = (const u64 *)p;
    for (u32 i = 0; i < full_u64; i++) {
        u64 w = p64[i];
        u64 lo = w & 0x0F0F0F0F0F0F0F0FULL;
        u64 hi = (w >> 4) & 0x0F0F0F0F0F0F0F0FULL;
        u64 s = lo + hi;
        sum += (u32)((s * 0x0101010101010101ULL) >> 56);
    }
    for (u32 i = full_u64 << 3; i < n_bytes; i++) {
        uint8_t b = p[i];
        sum += (u32)((b & 0xFu) + (b >> 4));
    }
    if (rem & 1u) sum += (u32)(p[n_bytes] & 0xFu);
    return base + sum;
}

typedef struct { int tid, n_thr; } BuildArg;

static void *build_pass1_thr(void *arg) {
    BuildArg *ba = (BuildArg *)arg;
    u64 u_lo = ((u64)ba->tid * N_G) / (u64)ba->n_thr;
    u64 u_hi = ((u64)(ba->tid + 1) * N_G) / (u64)ba->n_thr;
    uint8_t *cnt = g_tmp_cnt;
    for (u64 u = u_lo; u < u_hi; u++) {
        u32 g = Q0((u32)u);
        __atomic_fetch_add(&cnt[g], 1u, __ATOMIC_RELAXED);
    }
    return NULL;
}

static void *build_pass2_thr(void *arg) {
    BuildArg *ba = (BuildArg *)arg;
    u64 u_lo = ((u64)ba->tid * N_G) / (u64)ba->n_thr;
    u64 u_hi = ((u64)(ba->tid + 1) * N_G) / (u64)ba->n_thr;
    uint8_t *wpos = g_tmp_cnt;
    u32 *roots = g_roots;
    for (u64 u = u_lo; u < u_hi; u++) {
        u32 g = Q0((u32)u);
        u32 k_dummy;
        u32 base = csr_lookup(g, &k_dummy);
        uint8_t off = __atomic_fetch_add(&wpos[g], 1u, __ATOMIC_RELAXED);
        roots[base + (u32)off] = (u32)u;
    }
    return NULL;
}

static void build_full_csr(int n_thr) {
    double t0 = now_sec();
    g_roots   = (u32 *)malloc(N_G * sizeof(u32));
    g_nibbles = (uint8_t *)malloc(N_NIBBLE);
    g_blk_off = (u32 *)malloc((N_BLK + 1ULL) * sizeof(u32));
    g_tmp_cnt = (uint8_t *)calloc(N_G, 1);
    if (!g_roots || !g_nibbles || !g_blk_off || !g_tmp_cnt) {
        fprintf(stderr, "FATAL: malloc failed!\n"); exit(1);
    }
    pthread_t th[32];
    BuildArg args[32];
    for (int t = 0; t < n_thr; t++) { args[t] = (BuildArg){t, n_thr}; pthread_create(&th[t], NULL, build_pass1_thr, &args[t]); }
    for (int t = 0; t < n_thr; t++) pthread_join(th[t], NULL);

    u64 sum_k = 0; u32 max_k = 0;
    for (u64 blk = 0; blk < N_BLK; blk++) {
        g_blk_off[blk] = (u32)sum_k;
        u64 g0 = blk << BLK_SHIFT;
        uint8_t *dst = g_nibbles + (blk << 5);
        for (u32 j = 0; j < 32; j++) {
            uint8_t c0 = g_tmp_cnt[g0 + 2*j], c1 = g_tmp_cnt[g0 + 2*j + 1];
            if (c0 > max_k) max_k = c0;
            if (c1 > max_k) max_k = c1;
            sum_k += (u64)c0 + (u64)c1;
            dst[j] = (uint8_t)((c0 & 0xFu) | ((c1 & 0xFu) << 4));
        }
    }
    g_blk_off[N_BLK] = (u32)sum_k;
    if (sum_k != N_G || max_k != 14u) { fprintf(stderr, "FATAL: CSR checksum failed!\n"); exit(1); }

    memset(g_tmp_cnt, 0, N_G);
    for (int t = 0; t < n_thr; t++) pthread_create(&th[t], NULL, build_pass2_thr, &args[t]);
    for (int t = 0; t < n_thr; t++) pthread_join(th[t], NULL);
    free(g_tmp_cnt); g_tmp_cnt = NULL;
    printf("[CSR] Full 18.25 GiB CSR built in %.2fs | sum_K=%llu max_K=%u (persistent RSS = 18.25 GiB)\n",
           now_sec() - t0, (unsigned long long)sum_k, max_k);
    fflush(stdout);
}

/* ==================== Active R=39 Spine Configuration ==================== */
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
    for (int i = 0; i < 22; i++) { g_sp.dA[i] = A1[i] - A0[i]; g_sp.dE[i] = E1[i] - E0[i]; }
    for (int r = 0; r < 18; r++) g_sp.dW[r] = W1[r] - W0[r];

    E0[17]=e17; E0[16]=e16; E0[15]=e15; E0[14]=e14; E0[13]=e13; E0[12]=e12; E0[11]=e11;
    for (int idx = 17; idx >= 11; idx--)
        A0[idx-4] = E0[idx] - A0[idx] + S0(A0[idx-1]) + MJ(A0[idx-1], A0[idx-2], A0[idx-3]);
    for (int r = 11; r <= 17; r++) {
        int i = r + 4;
        W0[r] = E0[i] - A0[i-4] - E0[i-4] - S1(E0[i-1]) - CH(E0[i-1], E0[i-2], E0[i-3]) - K39[r];
    }
    memcpy(g_sp.A, A0, sizeof(A0)); memcpy(g_sp.E, E0, sizeof(E0)); memcpy(g_sp.W, W0, sizeof(W0));
    g_sp.v_star = v_star;
    g_sp.c6 = A0[10] - S0(A0[9]) - MJ(A0[9], A0[8], A0[7]);
    g_sp.gamma9 = E0[13] - 2u*A0[9] + S0(A0[8]) - S1(E0[12]) - K39[9];
    g_sp.gamma10 = E0[14] - A0[10] - g_sp.c6 - S1(E0[13]) - CH(E0[13], E0[12], E0[11]) - K39[10];
    g_sp.w16_star = W0[16]; g_sp.w17_star = W0[17];
    g_sp.w14 = W0[14]; g_sp.w15 = W0[15];
    g_sp.req_b30 = (E0[11] >> 30) & 1u;
    g_sp.exact_T_size = exact_T;
}

static inline int inF8(u32 w)  { return (s0(w + 0x40000000u) - s0(w)) == 0x087ff000u; }
static inline int inF9(u32 w)  { return (s0(w + 0xf7801000u) - s0(w)) == 0x03010000u; }
static inline int inF10(u32 w) { return (s0(w + 0xc0000000u) - s0(w)) == 0x087ff000u; }

static int verify_hit_full_forward(const u32 cv[8], u32 a0, u32 a1, u32 a2) {
    u32 A[22], E[22], W[18];
    for (int j = 0; j < 4; j++) { A[3-j] = cv[j]; E[3-j] = cv[4+j]; }
    A[4] = a0; A[5] = a1; A[6] = a2;
    for (int i = 7; i < 22; i++) A[i] = g_sp.A[i];
    for (int i = 11; i < 22; i++) E[i] = g_sp.E[i];
    for (int idx = 4; idx <= 10; idx++)
        E[idx] = A[idx] + A[idx-4] - S0(A[idx-1]) - MJ(A[idx-1], A[idx-2], A[idx-3]);
    for (int r = 0; r < 16; r++) {
        int i = r + 4;
        W[r] = E[i] - A[i-4] - E[i-4] - S1(E[i-1]) - CH(E[i-1], E[i-2], E[i-3]) - K39[r];
    }
    const u32 DL[16] = {0,0,0,0,0,0,0,0, 0x40000000,0xf7801000,0xc0000000,0x0601dcd4,0xffefe800,0,0,0};
    u32 Wx[18], Wy[18];
    for (int i = 0; i < 16; i++) { Wx[i] = W[i]; Wy[i] = W[i] + DL[i]; }
    for (int i = 16; i < 18; i++) {
        Wx[i] = s1(Wx[i-2]) + Wx[i-7] + s0(Wx[i-15]) + Wx[i-16];
        Wy[i] = s1(Wy[i-2]) + Wy[i-7] + s0(Wy[i-15]) + Wy[i-16];
    }
    u32 Ax[22], Ex[22], Ay[22], Ey[22];
    for (int j = 0; j < 4; j++) { Ax[3-j]=Ay[3-j]=cv[j]; Ex[3-j]=Ey[3-j]=cv[4+j]; }
    for (int r = 0; r < 18; r++) {
        int i = r + 4;
        u32 ex = Ax[i-4]+Ex[i-4]+S1(Ex[i-1])+CH(Ex[i-1],Ex[i-2],Ex[i-3])+K39[r]+Wx[r];
        Ax[i] = ex - Ax[i-4] + S0(Ax[i-1]) + MJ(Ax[i-1],Ax[i-2],Ax[i-3]); Ex[i] = ex;
        u32 ey = Ay[i-4]+Ey[i-4]+S1(Ey[i-1])+CH(Ey[i-1],Ey[i-2],Ey[i-3])+K39[r]+Wy[r];
        Ay[i] = ey - Ay[i-4] + S0(Ay[i-1]) + MJ(Ay[i-1],Ay[i-2],Ay[i-3]); Ey[i] = ey;
    }
    if (Wx[16] != g_sp.w16_star || Wx[17] != g_sp.w17_star) return 0;
    if (!inF8(Wx[8]) || !inF9(Wx[9]) || !inF10(Wx[10])) return 0;
    for (int i = 18; i < 22; i++) {
        if (Ax[i] != g_sp.A[i] || Ex[i] != g_sp.E[i]) return 0;
        if ((Ay[i] - Ax[i]) != g_sp.dA[i] || (Ey[i] - Ex[i]) != g_sp.dE[i]) return 0;
    }
    return 1;
}

typedef struct {
    int tid;
    u64 n_entries;
    int use_prefetch;
    int use_hw_cv;
    u64 tot_a0, tot_k1, tot_f9, tot_k2, tot_hits, tot_fwd_ok, tot_fwd_fail;
    int got_wit;
    u32 wit_msg0[16], wit_cv[8], wit_a0, wit_a1, wit_a2;
} BenchWorker;

static inline u64 splitmix64(u64 *s) {
    u64 z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void *bench_dualq0_thr(void *arg) {
    BenchWorker *bw = (BenchWorker *)arg;
    u64 rng = 0x20261127f001ULL + (u64)bw->tid * 0x100000001b3ULL + (u64)bw->use_prefetch * 77ULL + (u64)bw->use_hw_cv * 31337ULL;
    const u32 c16_fixed = g_sp.w16_star - s1(g_sp.w14) - g_sp.gamma9 - g_sp.v_star + K39[1];
    const u32 c17_fixed = g_sp.w17_star - s1(g_sp.w15) - g_sp.gamma10;
    const u32 gv9 = g_sp.gamma9 + g_sp.v_star;
    const u32 a8 = g_sp.A[8], a7 = g_sp.A[7], e12 = g_sp.E[12], e11 = g_sp.E[11];
    const u32 c6 = g_sp.c6, v_star = g_sp.v_star, g10 = g_sp.gamma10, req_b30 = g_sp.req_b30;
    const u32 gamma8_const = g_sp.E[12] - 2u*a8 + S0(a7) - S1(e11) - K39[8];
    const u32 c5_base = g_sp.A[9] - S0(a8);

    u32 msg0[16] = {0x12345678u, 0, 0, 0x9abcdef0u, 0x11223344u, 0x55667788u, 0xaabbccddu, 0xeeff0011u,
                    0x243f6a88u, 0x85a308d3u, 0x13198a2eu, 0x03707344u, 0xa4093822u, 0x299f31d0u, 0x082efa98u, 0xec4e6c89u};
    msg0[0] ^= (u32)bw->tid;
    u32 cv[8];
    u32 a0_arr[16], f1_arr[16], e0_arr[16], g16_arr[16], off1[16], k1[16];
    u64 l_k1 = 0, l_f9 = 0, l_k2 = 0, l_hits = 0, l_ok = 0, l_fail = 0;

    for (u64 ent = 0; ent < bw->n_entries; ent++) {
        msg0[1] = (u32)ent;
        msg0[2] = (u32)(ent >> 32);
#ifdef __ARM_FEATURE_SHA2
        if (bw->use_hw_cv) compress39_hw_sha256(IV256, msg0, cv);
        else
#endif
        compress39_scalar_unrolled(IV256, msg0, cv);

        u32 t2_0 = S0(cv[0]) + MJ(cv[0], cv[1], cv[2]);
        u32 k0 = 0u - t2_0 - cv[7] - S1(cv[4]) - CH(cv[4], cv[5], cv[6]) - K39[0];
        u32 g16_base = c16_fixed - k0 + cv[6];
        u32 cv3_m_t20 = cv[3] - t2_0;

        if (bw->use_prefetch) {
            for (int b = 0; b < 16; b++) {
                u32 a0 = (u32)(splitmix64(&rng) >> 32);
                u32 e0 = a0 + cv3_m_t20;
                u32 f1 = S0(a0) + MJ(a0, cv[0], cv[1]) + S1(e0) + CH(e0, cv[4], cv[5]);
                u32 g16 = g16_base + f1 - a0;
                a0_arr[b] = a0; f1_arr[b] = f1; e0_arr[b] = e0; g16_arr[b] = g16;
                u32 blk = g16 >> BLK_SHIFT;
                __builtin_prefetch(&g_blk_off[blk], 0, 0);
                __builtin_prefetch(&g_nibbles[(u64)blk << 5], 0, 0);
            }
            for (int b = 0; b < 16; b++) {
                off1[b] = csr_lookup(g16_arr[b], &k1[b]);
                if (k1[b] > 0u) __builtin_prefetch(&g_roots[off1[b]], 0, 0);
            }
            for (int b = 0; b < 16; b++) {
                u32 n1 = k1[b];
                if (n1 == 0u) continue;
                l_k1 += n1;
                u32 a0 = a0_arr[b], f1 = f1_arr[b], e0 = e0_arr[b];
                u32 a1_base = f1 + cv[6] + K39[1];
                u32 e1_base = cv[2] - S0(a0) - MJ(a0, cv[0], cv[1]);
                u32 off = off1[b];
                for (u32 i1 = 0; i1 < n1; i1++) {
                    u32 w1 = g_roots[off + i1];
                    u32 a1 = w1 + a1_base;
                    u32 w9 = gv9 - a1;
                    if (!inF9(w9)) continue;
                    l_f9++;
                    u32 e1 = e1_base + a1;
                    u32 c2 = 0u - S0(a1) - MJ(a1, a0, cv[0]) - cv[5] - S1(e1) - CH(e1, e0, cv[4]) - K39[2];
                    u32 g17 = c17_fixed - c2 - w1;
                    u32 n2 = 0;
                    u32 off2 = csr_lookup(g17, &n2);
                    if (n2 == 0u) continue;
                    l_k2 += n2;
                    for (u32 i2 = 0; i2 < n2; i2++) {
                        u32 w2 = g_roots[off2 + i2];
                        u32 a2 = w2 - c2;
                        u32 e10 = a2 + c6;
                        if (((e10 >> 30) & 1u) != req_b30) continue;
                        if ((MJ(a8, a7, a2) - CH(e12, e11, e10)) != v_star) continue;
                        if (!inF10(g10 - a2)) continue;
                        u32 c5 = c5_base - MJ(a8, a7, a2);
                        u32 w8 = gamma8_const + MJ(a7, a2, a1) - CH(e11, e10, a1 + c5) - a0;
                        if (!inF8(w8)) continue;
                        l_hits++;
                        if (verify_hit_full_forward(cv, a0, a1, a2)) {
                            l_ok++;
                            if (!bw->got_wit) {
                                bw->got_wit = 1;
                                memcpy(bw->wit_msg0, msg0, sizeof(msg0));
                                memcpy(bw->wit_cv, cv, sizeof(cv));
                                bw->wit_a0 = a0; bw->wit_a1 = a1; bw->wit_a2 = a2;
                            }
                        } else l_fail++;
                    }
                }
            }
        } else {
            /* Strictly sequential, ZERO prefetching, ZERO batching across a0s */
            for (int b = 0; b < 16; b++) {
                u32 a0 = (u32)(splitmix64(&rng) >> 32);
                u32 e0 = a0 + cv3_m_t20;
                u32 f1 = S0(a0) + MJ(a0, cv[0], cv[1]) + S1(e0) + CH(e0, cv[4], cv[5]);
                u32 g16 = g16_base + f1 - a0;
                u32 n1 = 0;
                u32 off = csr_lookup(g16, &n1);
                if (n1 == 0u) continue;
                l_k1 += n1;
                u32 a1_base = f1 + cv[6] + K39[1];
                u32 e1_base = cv[2] - S0(a0) - MJ(a0, cv[0], cv[1]);
                for (u32 i1 = 0; i1 < n1; i1++) {
                    u32 w1 = g_roots[off + i1];
                    u32 a1 = w1 + a1_base;
                    u32 w9 = gv9 - a1;
                    if (!inF9(w9)) continue;
                    l_f9++;
                    u32 e1 = e1_base + a1;
                    u32 c2 = 0u - S0(a1) - MJ(a1, a0, cv[0]) - cv[5] - S1(e1) - CH(e1, e0, cv[4]) - K39[2];
                    u32 g17 = c17_fixed - c2 - w1;
                    u32 n2 = 0;
                    u32 off2 = csr_lookup(g17, &n2);
                    if (n2 == 0u) continue;
                    l_k2 += n2;
                    for (u32 i2 = 0; i2 < n2; i2++) {
                        u32 w2 = g_roots[off2 + i2];
                        u32 a2 = w2 - c2;
                        u32 e10 = a2 + c6;
                        if (((e10 >> 30) & 1u) != req_b30) continue;
                        if ((MJ(a8, a7, a2) - CH(e12, e11, e10)) != v_star) continue;
                        if (!inF10(g10 - a2)) continue;
                        u32 c5 = c5_base - MJ(a8, a7, a2);
                        u32 w8 = gamma8_const + MJ(a7, a2, a1) - CH(e11, e10, a1 + c5) - a0;
                        if (!inF8(w8)) continue;
                        l_hits++;
                        if (verify_hit_full_forward(cv, a0, a1, a2)) {
                            l_ok++;
                            if (!bw->got_wit) {
                                bw->got_wit = 1;
                                memcpy(bw->wit_msg0, msg0, sizeof(msg0));
                                memcpy(bw->wit_cv, cv, sizeof(cv));
                                bw->wit_a0 = a0; bw->wit_a1 = a1; bw->wit_a2 = a2;
                            }
                        } else l_fail++;
                    }
                }
            }
        }
    }
    bw->tot_a0 = bw->n_entries * 16ULL;
    bw->tot_k1 = l_k1; bw->tot_f9 = l_f9; bw->tot_k2 = l_k2;
    bw->tot_hits = l_hits; bw->tot_fwd_ok = l_ok; bw->tot_fwd_fail = l_fail;
    return NULL;
}

typedef void (*CompFn)(const u32 iv[8], const u32 msg[16], u32 out[8]);
typedef struct { u64 iters; u32 sink; CompFn fn; } CalArg;

static void *cal_thr(void *arg) {
    CalArg *ca = (CalArg *)arg;
    u32 msg[16] = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}, out[8];
    u32 acc = 0;
    for (u64 i = 0; i < ca->iters; i++) {
        msg[0] = (u32)i;
        ca->fn(IV256, msg, out);
        acc ^= out[0];
    }
    ca->sink = acc;
    return NULL;
}

static double bench_comp(const char *label, CompFn fn, int n_thr, u64 total_comps) {
    pthread_t th[32]; CalArg ca[32];
    double t0 = now_sec();
    for (int t = 0; t < n_thr; t++) {
        ca[t].iters = total_comps / (u64)n_thr; ca[t].fn = fn;
        pthread_create(&th[t], NULL, cal_thr, &ca[t]);
    }
    u32 sink = 0;
    for (int t = 0; t < n_thr; t++) { pthread_join(th[t], NULL); sink ^= ca[t].sink; }
    double dt = now_sec() - t0;
    double ns = (dt * 1e9) / (double)((total_comps / (u64)n_thr) * (u64)n_thr);
    printf("[CAL] %-24s (%2d thr): %.3fs => %6.2f ns/comp (%6.2f M/s, sink=%08x)\n",
           label, n_thr, dt, ns, 1e3 / ns, sink);
    return ns;
}

static void run_live_mode(const char *tag, int nt, u64 ne, int use_pref, int use_hw,
                          double ns_unrolled, double ns_hw) {
    pthread_t th[32]; BenchWorker bw[32];
    double t0 = now_sec();
    for (int t = 0; t < nt; t++) {
        memset(&bw[t], 0, sizeof(bw[t]));
        bw[t].tid = t; bw[t].n_entries = ne / (u64)nt;
        bw[t].use_prefetch = use_pref; bw[t].use_hw_cv = use_hw;
        pthread_create(&th[t], NULL, bench_dualq0_thr, &bw[t]);
    }
    u64 sa0=0, sk1=0, sf9=0, sk2=0, shits=0, sok=0, sfail=0;
    for (int t = 0; t < nt; t++) {
        pthread_join(th[t], NULL);
        sa0 += bw[t].tot_a0; sk1 += bw[t].tot_k1; sf9 += bw[t].tot_f9; sk2 += bw[t].tot_k2;
        shits += bw[t].tot_hits; sok += bw[t].tot_fwd_ok; sfail += bw[t].tot_fwd_fail;
    }
    double dt = now_sec() - t0;
    u64 tot_ent = (ne / (u64)nt) * (u64)nt;
    double ns_ent = (dt * 1e9) / (double)tot_ent;
    double ns_a0  = (dt * 1e9) / (double)sa0;
    double c16_sc = ns_ent / ns_unrolled;
    double ceff_sc = ns_a0 / ns_unrolled;
    double c16_hw = ns_hw > 0 ? ns_ent / ns_hw : 0.0;
    double ceff_hw = ns_hw > 0 ? ns_a0 / ns_hw : 0.0;
    double p_pref = (9.0/128.0) * (65.0/4096.0) * ((double)g_sp.exact_T_size / 4294967296.0);
    double exp_hits = (double)sa0 * p_pref;

    printf("[LIVE %s] (%2d thr, %llu ent = %llu a0 in %.2fs)\n",
           tag, nt, (unsigned long long)tot_ent, (unsigned long long)sa0, dt);
    printf("  Wall-clock: %6.1f ns/entry | %5.2f ns/a0 | %6.2f M a0/s\n", ns_ent, ns_a0, (double)sa0/(dt*1e6));
    printf("  vs UNROLLED SCALAR SHA-39: c_16 = %5.2f comps/entry => c_eff = %.3f comps/a0 (%+.4f bits)\n",
           c16_sc, ceff_sc, log2(ceff_sc));
    if (ns_hw > 0) {
        printf("  vs ARMv8 HW SHA256-39    : c_16 = %5.2f comps/entry => c_eff = %.3f comps/a0 (%+.4f bits)\n",
               c16_hw, ceff_hw, log2(ceff_hw));
    }
    printf("  Stats: E[k1]=%.4f F9=%.5f E[k2|F9]=%.4f | HITS: %llu (exp %.2f), verified %llu/%llu (fail=%llu)\n",
           (double)sk1/(double)sa0, (double)sf9/(double)sk1, (double)sk2/(double)(sf9?sf9:1),
           (unsigned long long)shits, exp_hits, (unsigned long long)sok, (unsigned long long)shits, (unsigned long long)sfail);
    for (int t = 0; t < nt; t++) {
        if (bw[t].got_wit) {
            printf("  WITNESS (tid=%d): CV=%08x %08x %08x %08x %08x %08x %08x %08x | a0=%08x a1=%08x a2=%08x | msg0[0..2]=%08x %08x %08x\n",
                   t, bw[t].wit_cv[0], bw[t].wit_cv[1], bw[t].wit_cv[2], bw[t].wit_cv[3],
                   bw[t].wit_cv[4], bw[t].wit_cv[5], bw[t].wit_cv[6], bw[t].wit_cv[7],
                   bw[t].wit_a0, bw[t].wit_a1, bw[t].wit_a2,
                   bw[t].wit_msg0[0], bw[t].wit_msg0[1], bw[t].wit_msg0[2]);
            break;
        }
    }
    printf("\n");
    fflush(stdout);
    if (sfail > 0) { fprintf(stderr, "FATAL: full-forward verification failed!\n"); exit(1); }
}

int main(int argc, char **argv) {
    /* Global |T|=391,200 winner */
    u32 e17=0xa87dbd19u, e16=0xbc4a3994u, e15=0xff00d825u, e14=0x1e3b4ffdu;
    u32 e13=0x2c250e77u, e12=0x95dbb2a8u, e11=0x28266d10u, v_star=0xf80fb0d6u;
    u64 exact_T = 391200ULL;
    int n_thr = 10;
    u64 entries_10t = 40000000ULL;
    if (argc >= 10) {
        e17=(u32)strtoul(argv[1],NULL,16); e16=(u32)strtoul(argv[2],NULL,16);
        e15=(u32)strtoul(argv[3],NULL,16); e14=(u32)strtoul(argv[4],NULL,16);
        e13=(u32)strtoul(argv[5],NULL,16); e12=(u32)strtoul(argv[6],NULL,16);
        e11=(u32)strtoul(argv[7],NULL,16); v_star=(u32)strtoul(argv[8],NULL,16);
        exact_T=strtoull(argv[9],NULL,10);
    }
    if (argc >= 11) entries_10t = strtoull(argv[10], NULL, 10);

    /* 0. Cross-verify all 3 SHA-39 implementations produce bit-identical outputs! */
    u32 tm[16] = {0x11111111u,0x22222222u,0x33333333u,0x44444444u,0x55555555u,0x66666666u,0x77777777u,0x88888888u,
                  0x99999999u,0xaaaaaaaau,0xbbbbbbbbu,0xccccccccu,0xddddddddu,0xeeeeeeeeu,0xffffffffu,0x01234567u};
    u32 o1[8], o2[8];
    compress39_scalar_loop(IV256, tm, o1);
    compress39_scalar_unrolled(IV256, tm, o2);
    if (memcmp(o1, o2, sizeof(o1)) != 0) { fprintf(stderr, "FATAL: unrolled SHA-39 mismatch!\n"); return 1; }
#ifdef __ARM_FEATURE_SHA2
    u32 o3[8];
    compress39_hw_sha256(IV256, tm, o3);
    if (memcmp(o1, o3, sizeof(o1)) != 0) { fprintf(stderr, "FATAL: ARMv8 HW SHA-39 mismatch!\n"); return 1; }
    printf("[CHECK] All 3 SHA-39 implementations (loop, unrolled scalar, ARMv8 SHA256H HW) BIT-IDENTICAL!\n");
#else
    printf("[CHECK] Loop & unrolled scalar SHA-39 BIT-IDENTICAL (ARMv8 SHA2 not enabled).\n");
#endif

    init_spine(e17, e16, e15, e14, e13, e12, e11, v_star, exact_T);
    printf("Spine: |T|=%llu | W16*=%08x W17*=%08x | v*=%08x c6=%08x g10=%08x\n\n",
           (unsigned long long)exact_T, g_sp.w16_star, g_sp.w17_star, v_star, g_sp.c6, g_sp.gamma10);

    build_full_csr(n_thr);

    double ns_loop_1t = bench_comp("Scalar SHA-39 (loop)",     compress39_scalar_loop,     1, 20000000ULL);
    double ns_unr_1t  = bench_comp("Scalar SHA-39 (unrolled)", compress39_scalar_unrolled, 1, 20000000ULL);
    double ns_hw_1t   = 0.0;
#ifdef __ARM_FEATURE_SHA2
    ns_hw_1t          = bench_comp("ARMv8 HW SHA256-39",       compress39_hw_sha256,       1, 50000000ULL);
#endif
    double ns_loop_10 = bench_comp("Scalar SHA-39 (loop)",     compress39_scalar_loop,     n_thr, 200000000ULL);
    double ns_unr_10  = bench_comp("Scalar SHA-39 (unrolled)", compress39_scalar_unrolled, n_thr, 200000000ULL);
    double ns_hw_10   = 0.0;
#ifdef __ARM_FEATURE_SHA2
    ns_hw_10          = bench_comp("ARMv8 HW SHA256-39",       compress39_hw_sha256,       n_thr, 500000000ULL);
#endif
    (void)ns_loop_1t; (void)ns_loop_10;
    printf("\n");

    run_live_mode("1t  NO-PREFETCH (scalar CV)", 1,     1000000ULL, 0, 0, ns_unr_1t, ns_hw_1t);
    run_live_mode("1t  B=16 PREFETCH (scalar CV)", 1,   2000000ULL, 1, 0, ns_unr_1t, ns_hw_1t);
    run_live_mode("10t NO-PREFETCH (scalar CV)", n_thr, 10000000ULL, 0, 0, ns_unr_10, ns_hw_10);
    run_live_mode("10t B=16 PREFETCH (scalar CV)", n_thr, entries_10t, 1, 0, ns_unr_10, ns_hw_10);
#ifdef __ARM_FEATURE_SHA2
    run_live_mode("10t B=16 PREFETCH (HW SHA CV)", n_thr, entries_10t, 1, 1, ns_unr_10, ns_hw_10);
#endif

    free(g_roots); free(g_nibbles); free(g_blk_off);
    return 0;
}
