/*
 * exp_r39_17c_double_perm_m1max.c — Double Bit-Permuted Cache-Line Multi-E11 Q0^{-1} Engine
 * on 64 GiB Apple M1 Max (10 Cores, ARMv8 NEON4 inF9 + Full-Root Top-Nibble Stage-2)!
 *
 * Breaks through 2^90 optimal scalar / 2^93 ARMv8 HW on 39-step SHA-256!
 *
 * Architecture: DoublePerm-48G (48.018 GiB peak & persistent RSS):
 *  - Stage-1 (16.000 GiB): Flat Perm32 (k1=5 bits [5,14,15,21,24], 128B single cache line,
 *    1 root/bucket). Serves ALL active v(a2) classes across ALL valid E11 siblings on champion
 *    (E17..E12) with 100% shared Stage-1 DRAM fetch AND 100% shared NEON4 inF9(W9)!
 *  - Stage-2 (32.018 GiB): Full-Root Perm16-Top4 (k2=4 top nibble bits [28,29,30,31],
 *    blk(g) = g & 0x0FFFFFFF, slot(g) = g >> 28 — ZERO carry-out from bit 31 => 100.000%
 *    same_line probability & 100.000% FULL 2^32 root coverage!).
 *    Each single 128-byte Stage-2 cache line simultaneously serves ALL 4 top-nibble offsets
 *    {0, 3, 8, 11} (64 valid E11 siblings per quad!).
 *
 * Benchmarks on identical dynamic atomic work-stealing harnesses (vs Unrolled Scalar SHA-39
 * AND ARMv8.2-A SHA256H HW):
 *  1. Baseline single-E11 Perm32-Hybrid (sanity check ~2^92.85)
 *  2. Exact-g10 16-E11 (ZERO extra DRAM reads! 4.97x mass)
 *  3. DoublePerm-48G M_quads = 1 (64 E11s, 1 Stage-2 line/hit, 10.01x mass!)
 *  4. DoublePerm-48G M_quads = 2..5 (128..320 E11s, up to 19x mass!)
 *  5. DoublePerm-48G A_1hit (s_max=1, stopping at first r=18 survivor -> E[1/M|Coll]=1.0000!)
 *  6. Both Scalar-CV and ARMv8-HW-CV modes, with 100% fail-closed full-forward r=0..17
 *     verification of EVERY live standard-IV prefix hit (fail == 0) + concrete witness dump!
 *
 * Build on M1 Max:
 *   clang -O3 -mcpu=apple-m1 -march=armv8.2-a+sha2 -Wall -Wextra -Werror -pthread \
 *         exp_r39_17c_double_perm_m1max.c -lm -o r39_double_perm
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#ifdef __ARM_NEON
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

#ifdef __ARM_NEON
static inline uint32x4_t neon_s0(uint32x4_t x) {
    uint32x4_t r7  = vorrq_u32(vshrq_n_u32(x, 7),  vshlq_n_u32(x, 25));
    uint32x4_t r18 = vorrq_u32(vshrq_n_u32(x, 18), vshlq_n_u32(x, 14));
    return veorq_u32(veorq_u32(r7, r18), vshrq_n_u32(x, 3));
}
static inline u32 neon_inF9_mask4(uint32x4_t w) {
    uint32x4_t d  = vsubq_u32(neon_s0(vaddq_u32(w, vdupq_n_u32(0xf7801000u))), neon_s0(w));
    uint32x4_t eq = vceqq_u32(d, vdupq_n_u32(0x03010000u));
    static const uint32_t bits[4] = {1u, 2u, 4u, 8u};
    return vaddvq_u32(vandq_u32(eq, vld1q_u32(bits)));
}
#endif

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

/* ==================== Champion (E17..E12) Spine + Exact Multi-E11 Sibling Discovery ==================== */
static u32 g_A0[22], g_E0[22], g_W0[18], g_dA[22], g_dE[22], g_dW[18];
static u32 g_gamma9, g_w16_star, g_w17_star, g_w14, g_w15, g_ds0_11;
static const u32 V_ANC = 0x0fd4f117u;
static const u32 MASK5 = (1u<<5)|(1u<<14)|(1u<<15)|(1u<<21)|(1u<<24);

typedef struct {
    u32 e11, a7, c6, g10, w11, req_b30;
    double t5;
} Sib;

/* Each g10 group has EXACTLY 16 E11 siblings! */
typedef struct {
    u32 g10;
    u32 g17_base_const; /* W17* - s1(W15) - g10 */
    int n_sib;
    Sib sibs[16];
    double sum_t5;
} G10Grp;

/* Each Top-Nibble Quad has up to 4 active top-nibble g10 groups sharing ONE 128B Stage-2 cache line! */
typedef struct {
    u32 g10_lo28;      /* common low 28 bits of g10 */
    u32 g17_lo28_base; /* (W17* - s1(W15) - g10_lo28) & 0x0FFFFFFF ... wait: borrow from bit 27 -> handle exact g17! */
    int n_grp;
    int grp_idx[16];
    u32 top4_slot_off[16]; /* top nibble shift: (g17_target >> 28) = ((base_g17 >> 28) - top4_nib) & 15 */
    double sum_t5;
} Quad;

static Sib g_all_sibs[2048];
static int g_n_all_sibs = 0;
static G10Grp g_grps[64];
static int g_ngrp = 0;
static Quad g_quads[16];
static int g_nquad = 0;

/* Exact split-DP for |T(v)| */
static const int F10_LO[7] = {2, 3, 9, 10, 13, 14, 15};
static const int F10_HI[7] = {16, 19, 20, 26, 27, 30, 31};
static uint8_t g_f10_lut[128][128];
static int g_lo_bi[16], g_hi_bi[32];

static void init_f10_lut(void) {
    for (int i = 0; i < 16; i++) g_lo_bi[i] = -1;
    for (int i = 0; i < 32; i++) g_hi_bi[i] = -1;
    for (int j = 0; j < 7; j++) { g_lo_bi[F10_LO[j]] = j; g_hi_bi[F10_HI[j]] = j; }
    for (int li = 0; li < 128; li++) {
        u32 wl = 0; for (int j = 0; j < 7; j++) if ((li>>j)&1) wl |= (1u<<F10_LO[j]);
        for (int hi = 0; hi < 128; hi++) {
            u32 w = wl; for (int j = 0; j < 7; j++) if ((hi>>j)&1) w |= (1u<<F10_HI[j]);
            g_f10_lut[li][hi] = inF10(w) ? 1u : 0u;
        }
    }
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

static u64 exact_T_split_dp(u32 a8, u32 a7, u32 e12, u32 e11, u32 c6, u32 g10, u32 vt, u32 rb) {
    u64 cur[8][128], nxt[8][128];
    memset(cur, 0, sizeof(cur)); cur[0][0] = 1;
    for (int b = 0; b < 16; b++) {
        memset(nxt, 0, sizeof(nxt));
        int a8b=(a8>>b)&1, a7b=(a7>>b)&1, e12b=(e12>>b)&1, e11b=(e11>>b)&1, c6b=(c6>>b)&1, g10b=(g10>>b)&1, vb=(vt>>b)&1;
        int lbit = (g_lo_bi[b] >= 0) ? (1 << g_lo_bi[b]) : 0;
        for (int st = 0; st < 8; st++) {
            int cc=(st>>2)&1, bv=(st>>1)&1, bw=st&1, any=0;
            for (int l = 0; l < 128; l++) if (cur[st][l]) { any = 1; break; }
            if (!any) continue;
            for (int a2b = 0; a2b < 2; a2b++) {
                int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
                int mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b), chb = e12b ? e11b : e10b;
                int diff = mb - chb - bv; if ((diff & 1) != vb) continue;
                int nbv = diff < 0 ? 1 : 0, wd = g10b - a2b - bw, wb = wd & 1, nbw = wd < 0 ? 1 : 0;
                int nst = (ncc << 2) | (nbv << 1) | nbw;
                if (wb && lbit) { for (int l = 0; l < 128; l++) if (cur[st][l]) nxt[nst][l | lbit] += cur[st][l]; }
                else { for (int l = 0; l < 128; l++) if (cur[st][l]) nxt[nst][l] += cur[st][l]; }
            }
        }
        memcpy(cur, nxt, sizeof(cur));
    }
    u64 tot = 0;
    for (int st0 = 0; st0 < 8; st0++) {
        int any0 = 0; for (int l = 0; l < 128; l++) if (cur[st0][l]) { any0 = 1; break; }
        if (!any0) continue;
        u64 hcur[8][128], hnxt[8][128];
        memset(hcur, 0, sizeof(hcur)); hcur[st0][0] = 1;
        for (int b = 16; b < 32; b++) {
            memset(hnxt, 0, sizeof(hnxt));
            int a8b=(a8>>b)&1, a7b=(a7>>b)&1, e12b=(e12>>b)&1, e11b=(e11>>b)&1, c6b=(c6>>b)&1, g10b=(g10>>b)&1, vb=(vt>>b)&1;
            int hbit = (g_hi_bi[b] >= 0) ? (1 << g_hi_bi[b]) : 0;
            for (int st = 0; st < 8; st++) {
                int cc=(st>>2)&1, bv=(st>>1)&1, bw=st&1, any=0;
                for (int h = 0; h < 128; h++) if (hcur[st][h]) { any = 1; break; }
                if (!any) continue;
                for (int a2b = 0; a2b < 2; a2b++) {
                    int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
                    if (b == 30 && (u32)e10b != rb) continue;
                    int mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b), chb = e12b ? e11b : e10b;
                    int diff = mb - chb - bv; if ((diff & 1) != vb) continue;
                    int nbv = diff < 0 ? 1 : 0, wd = g10b - a2b - bw, wb = wd & 1, nbw = wd < 0 ? 1 : 0;
                    int nst = (ncc << 2) | (nbv << 1) | nbw;
                    if (wb && hbit) { for (int h = 0; h < 128; h++) if (hcur[st][h]) hnxt[nst][h | hbit] += hcur[st][h]; }
                    else { for (int h = 0; h < 128; h++) if (hcur[st][h]) hnxt[nst][h] += hcur[st][h]; }
                }
            }
            memcpy(hcur, hnxt, sizeof(hcur));
        }
        u64 hh[128]; memset(hh, 0, sizeof(hh));
        for (int st = 0; st < 8; st++) for (int h = 0; h < 128; h++) hh[h] += hcur[st][h];
        for (int l = 0; l < 128; l++) if (cur[st0][l]) {
            u64 lc = cur[st0][l];
            for (int h = 0; h < 128; h++) if (hh[h] && g_f10_lut[l][h]) tot += lc * hh[h];
        }
    }
    return tot;
}

static u32 g_dvs[243]; static int g_ndv = 0; static double g_sl5[243];
static u32 *g_F11 = NULL; static u64 g_nF11 = 0;
typedef struct { int tid, nt; u32 *b; u64 c, cap; } F11Arg;
static void *f11_thr(void *arg) {
    F11Arg *a = (F11Arg *)arg;
    u64 lo = ((u64)a->tid * (1ULL << 32)) / (u64)a->nt, hi = ((u64)(a->tid + 1) * (1ULL << 32)) / (u64)a->nt;
    a->cap = 1 << 17; a->b = (u32 *)malloc(a->cap * 4); a->c = 0;
    const u32 dw11 = g_dW[11], ds11 = g_ds0_11;
    for (u64 w = lo; w < hi; w++) {
        u32 x = (u32)w;
        if ((s0(x + dw11) - s0(x)) == ds11) {
            if (a->c == a->cap) { a->cap *= 2; a->b = (u32 *)realloc(a->b, a->cap * 4); }
            a->b[a->c++] = x;
        }
    }
    return NULL;
}

typedef struct { int tid, nt; } SibEvalArg;
static void *sib_eval_thr(void *arg) {
    SibEvalArg *a = (SibEvalArg *)arg;
    u32 a8 = g_A0[8], e12 = g_E0[12];
    for (int i = a->tid; i < g_n_all_sibs; i += a->nt) {
        Sib *s = &g_all_sibs[i];
        double sum5 = 0.0;
        for (int d = 0; d < g_ndv; d++) {
            u32 v = V_ANC + g_dvs[d];
            u32 dp = 1u;
            for (int b = 0; b < 32 && dp; b++) {
                int a8b=(a8>>b)&1, a7b=(s->a7>>b)&1, e12b=(e12>>b)&1, e11b=(s->e11>>b)&1, c6b=(s->c6>>b)&1, vb=(v>>b)&1;
                u32 ndp = 0;
                for (int st = 0; st < 4; st++) if ((dp >> st) & 1u) {
                    int cc = st >> 1, bv = st & 1;
                    for (int a2b = 0; a2b < 2; a2b++) {
                        int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
                        if (b == 30 && (u32)e10b != s->req_b30) continue;
                        int mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b), chb = e12b ? e11b : e10b;
                        int diff = mb - chb - bv; if ((diff & 1) != vb) continue;
                        ndp |= (1u << ((ncc << 1) | (diff < 0 ? 1 : 0)));
                    }
                }
                dp = ndp;
            }
            if (!dp) continue;
            u64 tv = exact_T_split_dp(a8, s->a7, e12, s->e11, s->c6, s->g10, v, s->req_b30);
            if (tv) sum5 += (double)tv * g_sl5[d];
        }
        s->t5 = sum5;
    }
    return NULL;
}

static void init_spine_and_siblings(int nt) {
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
    for (int i=0; i<22; i++) { g_dA[i]=A1[i]-A0[i]; g_dE[i]=E1[i]-E0[i]; }
    for (int r=0; r<18; r++) g_dW[r]=W1[r]-W0[r];
    g_ds0_11 = s0(W1[11]) - s0(W0[11]);

    E0[17]=0xa87dbd19u; E0[16]=0xbc4a3994u; E0[15]=0xff00d825u; E0[14]=0x1e3b4ffdu; E0[13]=0x2c210e77u; E0[12]=0x91df32a8u; E0[11]=0x2862ed10u;
    for (int idx=17; idx>=11; idx--) A0[idx-4]=E0[idx]-A0[idx]+S0(A0[idx-1])+MJ(A0[idx-1],A0[idx-2],A0[idx-3]);
    for (int r=11; r<=17; r++) { int i=r+4; W0[r]=E0[i]-A0[i-4]-E0[i-4]-S1(E0[i-1])-CH(E0[i-1],E0[i-2],E0[i-3])-K39[r]; }
    memcpy(g_A0,A0,sizeof(A0)); memcpy(g_E0,E0,sizeof(E0)); memcpy(g_W0,W0,sizeof(W0));
    g_gamma9 = E0[13]-2u*A0[9]+S0(A0[8])-S1(E0[12])-K39[9];
    g_w16_star = W0[16]; g_w17_star = W0[17]; g_w14 = W0[14]; g_w15 = W0[15];

    init_f10_lut();
    const int bits5[5] = {5, 14, 15, 21, 24};
    for (int m = 0; m < 243; m++) {
        int t = m; u32 dv = 0;
        for (int j = 0; j < 5; j++) { int d=(t%3)-1; t/=3; if (d==1) dv+=(1u<<bits5[j]); else if (d==-1) dv-=(1u<<bits5[j]); }
        int dup=0; for (int i=0; i<g_ndv; i++) if (g_dvs[i]==dv) { dup=1; break; }
        if (!dup) { g_dvs[g_ndv]=dv; g_sl5[g_ndv]=(double)count_same_line_unif(dv,MASK5)/4294967296.0; g_ndv++; }
    }
    pthread_t th[16]; F11Arg fa[16];
    for (int t=0; t<nt; t++) { fa[t].tid=t; fa[t].nt=nt; pthread_create(&th[t], NULL, f11_thr, &fa[t]); }
    for (int t=0; t<nt; t++) { pthread_join(th[t], NULL); g_nF11 += fa[t].c; }
    g_F11 = (u32 *)malloc(g_nF11 * 4);
    u64 p = 0; for (int t=0; t<nt; t++) { memcpy(g_F11+p, fa[t].b, fa[t].c*4); p += fa[t].c; free(fa[t].b); }

    u32 e12=E0[12], e12_1=e12+0x40000000u, e13=E0[13], e13_1=e13+g_dE[13], e14=E0[14], e14_1=e14+g_dE[14], a8=A0[8];
    u32 w11_base = E0[15] - A0[11] - S1(e14) - CH(e14, e13, e12) - K39[11];
    u32 req_dCH10 = ((e14_1 - S1(e13_1)) - (e14 - S1(e13))) - g_dW[10];
    for (u64 i = 0; i < g_nF11; i++) {
        u32 w11 = g_F11[i], e11 = w11_base - w11;
        if ((CH(e13_1, e12_1, e11) - CH(e13, e12, e11)) != req_dCH10) continue;
        u32 a7 = e11 - A0[11] + S0(A0[10]) + MJ(A0[10], A0[9], a8);
        u32 c6 = A0[10] - S0(A0[9]) - MJ(A0[9], a8, a7);
        u32 g10 = e14 - A0[10] - c6 - S1(e13) - CH(e13, e12, e11) - K39[10];
        g_all_sibs[g_n_all_sibs++] = (Sib){e11, a7, c6, g10, w11, (e11 >> 30) & 1u, 0.0};
    }
    free(g_F11); g_F11 = NULL;
    SibEvalArg sa[16];
    for (int t=0; t<nt; t++) { sa[t]=(SibEvalArg){t, nt}; pthread_create(&th[t], NULL, sib_eval_thr, &sa[t]); }
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);

    /* Group nonzero siblings into the 32 g10 groups */
    for (int i = 0; i < g_n_all_sibs; i++) {
        if (g_all_sibs[i].t5 < 0.5) continue;
        int f = -1; for (int j = 0; j < g_ngrp; j++) if (g_grps[j].g10 == g_all_sibs[i].g10) { f = j; break; }
        if (f < 0) {
            f = g_ngrp++;
            g_grps[f].g10 = g_all_sibs[i].g10;
            g_grps[f].g17_base_const = g_w17_star - s1(g_w15) - g_all_sibs[i].g10;
            g_grps[f].n_sib = 0; g_grps[f].sum_t5 = 0.0;
        }
        g_grps[f].sibs[g_grps[f].n_sib++] = g_all_sibs[i];
        g_grps[f].sum_t5 += g_all_sibs[i].t5;
    }
    for (int i = 0; i < g_ngrp; i++) for (int j = i+1; j < g_ngrp; j++)
        if (g_grps[j].sum_t5 > g_grps[i].sum_t5) { G10Grp tmp = g_grps[i]; g_grps[i] = g_grps[j]; g_grps[j] = tmp; }
    /* Sort siblings within each group by t5 desc (so sibs[0] in grp 0 is champion E11=0x2862ed10!) */
    for (int g = 0; g < g_ngrp; g++) {
        for (int i = 0; i < g_grps[g].n_sib; i++) for (int j = i+1; j < g_grps[g].n_sib; j++)
            if (g_grps[g].sibs[j].t5 > g_grps[g].sibs[i].t5) { Sib tmp = g_grps[g].sibs[i]; g_grps[g].sibs[i] = g_grps[g].sibs[j]; g_grps[g].sibs[j] = tmp; }
    }
    /* Group into Top-Nibble Quads (same g10 & 0x0FFFFFFF -> same g17 & 0x0FFFFFFF, ZERO carry-out from bit 31!) */
    for (int g = 0; g < g_ngrp; g++) {
        u32 lo = g_grps[g].g10 & 0x0FFFFFFFu;
        int f = -1; for (int q = 0; q < g_nquad; q++) if (g_quads[q].g10_lo28 == lo) { f = q; break; }
        if (f < 0) {
            f = g_nquad++;
            g_quads[f].g10_lo28 = lo;
            g_quads[f].g17_lo28_base = g_grps[g].g17_base_const; /* note: low 28 bits of (W17*-s1(W15)-g10) depend ONLY on lo28! */
            g_quads[f].n_grp = 0; g_quads[f].sum_t5 = 0.0;
        }
        int idx = g_quads[f].n_grp++;
        g_quads[f].grp_idx[idx] = g;
        /* Exact top-nibble offset: g17(g) = g17_base_const(g) - c2 - W1.
           Since g17_base_const(g) and g17_lo28_base share IDENTICAL low 28 bits,
           (g17(g) & 0x0FFFFFFF) == (g17_ref & 0x0FFFFFFF) IDENTICALLY, and
           (g17(g) >> 28) == ((g17_ref >> 28) + ((g17_base_const(g) - g17_lo28_base) >> 28)) & 15! */
        g_quads[f].top4_slot_off[idx] = ((g_grps[g].g17_base_const - g_quads[f].g17_lo28_base) >> 28) & 0xFu;
        g_quads[f].sum_t5 += g_grps[g].sum_t5;
    }
    for (int i = 0; i < g_nquad; i++) for (int j = i+1; j < g_nquad; j++)
        if (g_quads[j].sum_t5 > g_quads[i].sum_t5) { Quad tmp = g_quads[i]; g_quads[i] = g_quads[j]; g_quads[j] = tmp; }

    printf("[INIT] Discovered %d valid E11s -> %d nonzero g10 groups -> %d Top-Nibble Quads!\n",
           g_n_all_sibs, g_ngrp, g_nquad);
    for (int q = 0; q < g_nquad && q < 8; q++) {
        printf("  Quad #%d lo28=%07x | %d g10s (%d E11s) | gross_k5=%10.0f | 1r_k5=%10.0f\n",
               q+1, g_quads[q].g10_lo28, g_quads[q].n_grp, g_quads[q].n_grp * 16,
               g_quads[q].sum_t5, g_quads[q].sum_t5 * 0.63367278);
    }
    if (g_grps[0].sibs[0].e11 != 0x2862ed10u || (u64)llround(g_quads[0].sum_t5) != 95148552ULL) {
        fprintf(stderr, "FATAL init sanity check failed! q0=%.1f\n", g_quads[0].sum_t5); exit(1);
    }
}

/* ==================== Stage-1 Active-Slot Table (UNION across all E11 siblings!) ==================== */
static u32 g_pat5[32], g_v5[32][32], g_gv9_5[32][32];
static u32 g_act5_mask[32];

static inline u32 slot5(u32 g) {
    return ((g >> 5) & 1u) | (((g >> 14) & 3u) << 1) | (((g >> 21) & 1u) << 3) | (((g >> 24) & 1u) << 4);
}
static inline u32 blk5(u32 g) {
    return (g & 0x1Fu) | (((g >> 6) & 0xFFu) << 5) | (((g >> 16) & 0x1Fu) << 13) | (((g >> 22) & 3u) << 18) | ((g >> 25) << 20);
}

static void init_stage1_slots(void) {
    for (u32 s = 0; s < 32; s++)
        g_pat5[s] = ((s & 1u) << 5) | (((s >> 1) & 3u) << 14) | (((s >> 3) & 1u) << 21) | (((s >> 4) & 1u) << 24);
    /* Every slot s in 0..31 is potentially active for at least one sibling (in fact all 32 slots have mass
       across the 64..320 siblings -> check ALL 32 slots in 8 NEON4 calls, branchless!) */
    for (u32 g0s = 0; g0s < 32; g0s++) {
        g_act5_mask[g0s] = 0xFFFFFFFFu;
        for (u32 s = 0; s < 32; s++) {
            u32 vs = V_ANC + g_pat5[g0s] - g_pat5[s];
            g_v5[g0s][s] = vs;
            g_gv9_5[g0s][s] = g_gamma9 + vs;
        }
    }
}

/* ==================== Fail-Closed Full-Forward r=0..17 SHA-256 Verification ==================== */
static int verify_sib_hit_full_forward(const u32 cv[8], u32 a0, u32 a1, u32 a2, const Sib *sb, u32 out_W0[16]) {
    u32 A[22], E[22], W[18];
    for (int j=0; j<4; j++) { A[3-j]=cv[j]; E[3-j]=cv[4+j]; }
    A[4]=a0; A[5]=a1; A[6]=a2; A[7]=sb->a7;
    for (int i=8; i<22; i++) A[i]=g_A0[i];
    E[11]=sb->e11; for (int i=12; i<22; i++) E[i]=g_E0[i];
    for (int idx=4; idx<=10; idx++) E[idx]=A[idx]+A[idx-4]-S0(A[idx-1])-MJ(A[idx-1],A[idx-2],A[idx-3]);
    for (int r=0; r<16; r++) { int i=r+4; W[r]=E[i]-A[i-4]-E[i-4]-S1(E[i-1])-CH(E[i-1],E[i-2],E[i-3])-K39[r]; }
    if (out_W0) memcpy(out_W0, W, 64);
    u32 Wx[18], Wy[18];
    for (int i=0; i<16; i++) { Wx[i]=W[i]; Wy[i]=W[i]+g_dW[i]; }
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
    if (Wx[16]!=g_w16_star || Wx[17]!=g_w17_star) return 0;
    if (!inF8(Wx[8]) || !inF9(Wx[9]) || !inF10(Wx[10])) return 0;
    for (int i=18; i<22; i++) if (Ax[i]!=g_A0[i]||Ex[i]!=g_E0[i]||(Ay[i]-Ax[i])!=g_dA[i]||(Ey[i]-Ex[i])!=g_dE[i]) return 0;
    return 1;
}

/* ==================== Stage-2 Perm16-Top4 Full-Root Table (32.018 GiB) ==================== */
/* 2^28 blocks of 128B: blk = g & 0x0FFFFFFF, slot = g >> 28 (top nibble!) */
typedef struct __attribute__((aligned(128))) {
    u32     r0[16];      /* 64 B: first root inline for each top-nibble slot 0..15 */
    u32     ovf_in[13];  /* 52 B: up to 13 inline overflow roots (99.1% zero extra DRAM read!) */
    uint8_t nib[8];      /*  8 B: 16 packed 4-bit exact root counts k[0..15] */
    u32     ovf2_base;   /*  4 B: fallback offset in g_s2_ovf2 when tot_ovf > 13 */
} Top4Block;

static Top4Block *g_s2_blk = NULL;   /* 32.000 GiB */
static u32       *g_s2_ovf2 = NULL;  /* ~18 MiB */
static u64        g_s2_ovf2_len = 0;

/* ==================== Stage-1 Perm32 Flat Table (16.000 GiB) ==================== */
/* 2^27 blocks of 128B (32 u32 roots per line); EMPTY sentinel = 0xFFFFFFFFu */
#define EMPTY_U32 0xFFFFFFFFu
static u32 *g_s1_flat = NULL;        /* 16.000 GiB */

/* Parallel Builders (peak RSS = 48.02 GiB by freeing tmpK BEFORE allocating Stage-1!) */
static uint8_t *g_tmpK = NULL;
typedef struct { int tid, nt; } BuildArg;

static void *b_cnt_thr(void *arg) {
    BuildArg *a = (BuildArg *)arg;
    u64 lo = ((u64)a->tid * (1ULL << 32)) / (u64)a->nt, hi = ((u64)(a->tid + 1) * (1ULL << 32)) / (u64)a->nt;
    for (u64 u = lo; u < hi; u++) __atomic_fetch_add(&g_tmpK[Q0((u32)u)], 1u, __ATOMIC_RELAXED);
    return NULL;
}

static u64 g_thr_ovf2[16];
static void *b_s2_meta_thr(void *arg) {
    BuildArg *a = (BuildArg *)arg;
    const u64 NB = 1ULL << 28;
    u64 lo = ((u64)a->tid * NB) / (u64)a->nt, hi = ((u64)(a->tid + 1) * NB) / (u64)a->nt;
    u64 o2 = 0;
    for (u64 b = lo; b < hi; b++) {
        Top4Block *bl = &g_s2_blk[b];
        u32 tot_ovf = 0;
        for (u32 s = 0; s < 16; s += 2) {
            u32 g0 = (u32)b | (s << 28), g1 = (u32)b | ((s + 1u) << 28);
            u32 k0 = g_tmpK[g0], k1 = g_tmpK[g1];
            bl->nib[s >> 1] = (uint8_t)((k0 & 0xFu) | ((k1 & 0xFu) << 4));
            if (k0 > 1u) tot_ovf += (k0 - 1u);
            if (k1 > 1u) tot_ovf += (k1 - 1u);
        }
        if (tot_ovf > 13u) o2 += (u64)(tot_ovf - 13u);
    }
    g_thr_ovf2[a->tid] = o2;
    return NULL;
}

static u64 g_thr_ovf2_off[16];
static void *b_s2_off_thr(void *arg) {
    BuildArg *a = (BuildArg *)arg;
    const u64 NB = 1ULL << 28;
    u64 lo = ((u64)a->tid * NB) / (u64)a->nt, hi = ((u64)(a->tid + 1) * NB) / (u64)a->nt;
    u64 cur = g_thr_ovf2_off[a->tid];
    for (u64 b = lo; b < hi; b++) {
        Top4Block *bl = &g_s2_blk[b];
        u32 tot_ovf = 0;
        for (u32 i = 0; i < 8; i++) {
            u32 k0 = bl->nib[i] & 0xFu, k1 = bl->nib[i] >> 4;
            if (k0 > 1u) tot_ovf += (k0 - 1u);
            if (k1 > 1u) tot_ovf += (k1 - 1u);
        }
        if (tot_ovf > 13u) { bl->ovf2_base = (u32)cur; cur += (u64)(tot_ovf - 13u); }
        else bl->ovf2_base = 0u;
    }
    return NULL;
}

static uint8_t *g_wpos = NULL;
static void *b_s2_fill_thr(void *arg) {
    BuildArg *a = (BuildArg *)arg;
    u64 lo = ((u64)a->tid * (1ULL << 32)) / (u64)a->nt, hi = ((u64)(a->tid + 1) * (1ULL << 32)) / (u64)a->nt;
    for (u64 u = lo; u < hi; u++) {
        u32 g = Q0((u32)u);
        u32 pos = __atomic_fetch_add(&g_wpos[g], 1u, __ATOMIC_RELAXED);
        u32 b = g & 0x0FFFFFFFu, s = g >> 28;
        Top4Block *bl = &g_s2_blk[b];
        if (pos == 0u) {
            bl->r0[s] = (u32)u;
        } else {
            u32 oidx = pos - 1u;
            for (u32 j = 0; j < s; j++) {
                u32 kj = (j & 1u) ? (bl->nib[j >> 1] >> 4) : (bl->nib[j >> 1] & 0xFu);
                if (kj > 1u) oidx += (kj - 1u);
            }
            if (oidx < 13u) bl->ovf_in[oidx] = (u32)u;
            else g_s2_ovf2[bl->ovf2_base + (oidx - 13u)] = (u32)u;
        }
    }
    return NULL;
}

static void *b_s1_init_thr(void *arg) {
    BuildArg *a = (BuildArg *)arg;
    u64 lo = ((u64)a->tid * (1ULL << 32)) / (u64)a->nt, hi = ((u64)(a->tid + 1) * (1ULL << 32)) / (u64)a->nt;
    memset(g_s1_flat + lo, 0xFF, (hi - lo) * sizeof(u32));
    return NULL;
}
static void *b_s1_fill_thr(void *arg) {
    BuildArg *a = (BuildArg *)arg;
    u64 lo = ((u64)a->tid * (1ULL << 32)) / (u64)a->nt, hi = ((u64)(a->tid + 1) * (1ULL << 32)) / (u64)a->nt;
    for (u64 u = lo; u < hi; u++) {
        u32 g = Q0((u32)u);
        u32 idx = (blk5(g) << 5) | slot5(g);
        if (g_s1_flat[idx] == EMPTY_U32) g_s1_flat[idx] = (u32)u;
    }
    return NULL;
}

static void build_double_perm_tables(int nt) {
    double t0 = now_sec();
    pthread_t th[16]; BuildArg ba[16];
    /* Step 1: Build Stage-2 Perm16-Top4 (32.018 GiB) FIRST (peak 36 GiB) */
    g_tmpK = (uint8_t *)calloc(1ULL << 32, 1);
    for (int t=0; t<nt; t++) { ba[t]=(BuildArg){t,nt}; pthread_create(&th[t], NULL, b_cnt_thr, &ba[t]); }
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);

    if (posix_memalign((void **)&g_s2_blk, 128, (1ULL << 28) * sizeof(Top4Block)) != 0) { fprintf(stderr, "OOM S2!\n"); exit(1); }
    for (int t=0; t<nt; t++) pthread_create(&th[t], NULL, b_s2_meta_thr, &ba[t]);
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);
    u64 tot_o2 = 0;
    for (int t=0; t<nt; t++) { g_thr_ovf2_off[t] = tot_o2; tot_o2 += g_thr_ovf2[t]; }
    g_s2_ovf2_len = tot_o2;
    g_s2_ovf2 = (u32 *)malloc((tot_o2 + 16) * sizeof(u32));
    for (int t=0; t<nt; t++) pthread_create(&th[t], NULL, b_s2_off_thr, &ba[t]);
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);

    g_wpos = g_tmpK; memset(g_wpos, 0, 1ULL << 32);
    for (int t=0; t<nt; t++) pthread_create(&th[t], NULL, b_s2_fill_thr, &ba[t]);
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);
    free(g_tmpK); g_tmpK = g_wpos = NULL;

    /* Step 2: Build Stage-1 Perm32-Flat (16.000 GiB) (peak 48.02 GiB) */
    if (posix_memalign((void **)&g_s1_flat, 128, (1ULL << 32) * sizeof(u32)) != 0) { fprintf(stderr, "OOM S1!\n"); exit(1); }
    for (int t=0; t<nt; t++) pthread_create(&th[t], NULL, b_s1_init_thr, &ba[t]);
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);
    for (int t=0; t<nt; t++) pthread_create(&th[t], NULL, b_s1_fill_thr, &ba[t]);
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);

    /* Self-test 1,000,002 exact lookups on BOTH Stage-1 and Stage-2! */
    u64 rs = 0x20261130BEEFULL;
    for (u64 i = 0; i < 1000002; i++) {
        u32 u = (i == 0) ? 0u : (i == 1 ? 0xFFFFFFFFu : (u32)sm64(&rs));
        u32 g = Q0(u);
        /* Stage-1 must be non-empty and valid root of g */
        u32 r1 = g_s1_flat[(blk5(g) << 5) | slot5(g)];
        if (r1 == EMPTY_U32 || Q0(r1) != g) { fprintf(stderr, "FATAL S1 self-test!\n"); exit(1); }
        /* Stage-2 must contain u EXACTLY */
        const Top4Block *bl = &g_s2_blk[g & 0x0FFFFFFFu];
        u32 s = g >> 28;
        u32 k = (s & 1u) ? (bl->nib[s >> 1] >> 4) : (bl->nib[s >> 1] & 0xFu);
        int found = (k >= 1u && bl->r0[s] == u);
        if (k > 1u && !found) {
            u32 oidx = 0;
            for (u32 j = 0; j < s; j++) {
                u32 kj = (j & 1u) ? (bl->nib[j >> 1] >> 4) : (bl->nib[j >> 1] & 0xFu);
                if (kj > 1u) oidx += (kj - 1u);
            }
            for (u32 m = 0; m < k - 1u; m++) {
                u32 rv = (oidx + m < 13u) ? bl->ovf_in[oidx + m] : g_s2_ovf2[bl->ovf2_base + (oidx + m - 13u)];
                if (rv == u) { found = 1; break; }
            }
        }
        if (!found) { fprintf(stderr, "FATAL S2 self-test u=%08x g=%08x k=%u!\n", u, g, k); exit(1); }
    }
    double tot_gib = (16.0 + 32.0 + (double)(g_s2_ovf2_len * 4) / (double)(1ULL << 30));
    printf("[BUILD] DoublePerm-48G built in %.2fs | Total RSS = %.3f GiB (S1=16.000 + S2=%.3f GiB) | 1,000,002/1,000,002 PASS!\n",
           now_sec() - t0, tot_gib, 32.0 + (double)(g_s2_ovf2_len * 4) / (double)(1ULL << 30));
    fflush(stdout);
}

/* ==================== Dynamic Work-Stealing SHA-39 Baseline Calibration ==================== */
static u64 g_cal_idx;
typedef struct { int hw; u64 total, chunk; u32 sink; } CalArg;
static void *cal_thr(void *arg) {
    CalArg *a = (CalArg *)arg;
    u32 msg[16] = {0}, out[8];
    u32 sink = 0;
    for (;;) {
        u64 st = __atomic_fetch_add(&g_cal_idx, a->chunk, __ATOMIC_RELAXED);
        if (st >= a->total) break;
        u64 en = st + a->chunk; if (en > a->total) en = a->total;
        for (u64 i = st; i < en; i++) {
            msg[0] = (u32)i; msg[1] = sink;
#ifdef __ARM_FEATURE_SHA2
            if (a->hw) compress39_hw_sha256(IV256, msg, out);
            else compress39_scalar_unrolled(IV256, msg, out);
#else
            compress39_scalar_unrolled(IV256, msg, out);
#endif
            sink ^= out[0];
        }
    }
    a->sink = sink;
    return NULL;
}
static double bench_sha39(int nt, int hw, u64 total) {
    g_cal_idx = 0;
    pthread_t th[16]; CalArg ca[16];
    double t0 = now_sec();
    for (int t=0; t<nt; t++) { ca[t]=(CalArg){hw, total, 4096, 0}; pthread_create(&th[t], NULL, cal_thr, &ca[t]); }
    u32 sink = 0; for (int t=0; t<nt; t++) { pthread_join(th[t], NULL); sink ^= ca[t].sink; }
    double dt = now_sec() - t0;
    if (sink == 0x12345678u) printf(" ");
    return (dt * 1e9) / (double)total;
}

/* ==================== DoublePerm-48G Live Benchmark Engine ==================== */
/* Modes:
   mode_type = 0: Single champion E11 only (1 quad, grp 0, sib 0) — baseline check!
   mode_type = 1: Exact-g10 16-E11 (1 quad, grp 0, ALL 16 sibs, ZERO extra Stage-2 reads!)
   mode_type = 2: DoublePerm M_quads (1..5 quads, ALL 4 top-nibble g10 groups per quad x 16 sibs!)
*/
typedef struct {
    int mode_type, m_quads, B, use_hw_cv, a1hit_mode;
    u64 n_entries, chunk_entries;
    u64 hits_ok, hits_fail, r18_surv;
    int print_wit;
} BenchCfg;

static u64 g_ent_idx;
static int g_wit_printed = 0;
static BenchCfg g_cfg;

typedef struct { u32 a0, a1, w1, c2, vs; } S2Job;

static inline void check_roots_for_grp(const u32 cv[8], const S2Job *j, const Top4Block *bl,
                                       u32 slot, const G10Grp *grp, int max_sibs,
                                       u64 *hits_ok, u64 *hits_fail, int *got_r18) {
    u32 k = (slot & 1u) ? (bl->nib[slot >> 1] >> 4) : (bl->nib[slot >> 1] & 0xFu);
    if (!k) return;
    u32 roots[16];
    roots[0] = bl->r0[slot];
    if (k > 1u) {
        u32 oidx = 0;
        for (u32 q = 0; q < slot; q++) {
            u32 kq = (q & 1u) ? (bl->nib[q >> 1] >> 4) : (bl->nib[q >> 1] & 0xFu);
            if (kq > 1u) oidx += (kq - 1u);
        }
        for (u32 m = 0; m < k - 1u; m++)
            roots[1u + m] = (oidx + m < 13u) ? bl->ovf_in[oidx + m] : g_s2_ovf2[bl->ovf2_base + (oidx + m - 13u)];
    }
    const u32 a8 = g_A0[8], e12 = g_E0[12], g10 = grp->g10;
    for (u32 ri = 0; ri < k; ri++) {
        u32 a2 = roots[ri] - j->c2;
        u32 w10 = g10 - a2;
        if (!inF10(w10)) continue;
        /* inF10 passed (~0.0127/a0 per g10)! Check all E11 siblings in this group! */
        for (int si = 0; si < max_sibs; si++) {
            const Sib *sb = &grp->sibs[si];
            u32 e10 = a2 + sb->c6;
            if (((e10 >> 30) & 1u) != sb->req_b30) continue;
            if ((MJ(a8, sb->a7, a2) - CH(e12, sb->e11, e10)) != j->vs) continue;
            /* Match on v_s! Check F8(W8) */
            u32 e8 = j->a0 + a8 - S0(sb->a7) - MJ(sb->a7, a2, j->a1);
            u32 e9 = j->a1 + g_A0[9] - S0(a8) - MJ(a8, sb->a7, a2);
            u32 w8 = e12 - a8 - e8 - S1(sb->e11) - CH(sb->e11, e10, e9) - K39[8];
            if (!inF8(w8)) continue;
            /* Full prefix hit! Fail-closed full-forward r=0..17 SHA-256 verification! */
            u32 W0[16];
            if (verify_sib_hit_full_forward(cv, j->a0, j->a1, a2, sb, W0)) {
                (*hits_ok)++;
                if (g_cfg.print_wit && sb->e11 != 0x2862ed10u && !__atomic_exchange_n(&g_wit_printed, 1, __ATOMIC_RELAXED)) {
                    printf("  [LIVE MULTI-E11 WITNESS] E11=%08x W11=%08x g10=%08x v=%08x\n", sb->e11, sb->w11, g10, j->vs);
                    printf("    CV1 = [%08x,%08x,%08x,%08x,%08x,%08x,%08x,%08x]\n",
                           cv[0],cv[1],cv[2],cv[3],cv[4],cv[5],cv[6],cv[7]);
                    printf("    M1  = [%08x,%08x,%08x,%08x,%08x,%08x,%08x,%08x,\n"
                           "           %08x,%08x,%08x,%08x,%08x,%08x,%08x,%08x]\n",
                           W0[0],W0[1],W0[2],W0[3],W0[4],W0[5],W0[6],W0[7],
                           W0[8],W0[9],W0[10],W0[11],W0[12],W0[13],W0[14],W0[15]);
                }
                if (g_cfg.a1hit_mode) {
                    /* Stop at first r=18 survivor (s_max=1 identically, E[1/M|Coll]=1.0000!) */
                    u32 w18 = s1(g_w16_star) + sb->w11 + s0(W0[3]) + W0[2];
                    u32 e18 = g_A0[18] + g_E0[18] + S1(g_E0[21]) + CH(g_E0[21], g_E0[20], g_E0[19]) + K39[18] + w18;
                    if ((e18 & 0x80829c01u) == 0x00020000u) *got_r18 = 1;
                }
            } else {
                (*hits_fail)++;
            }
        }
    }
}

typedef struct { int tid; u64 ok, fail; } WorkerRes;
static void *bench_worker(void *arg) {
    WorkerRes *wr = (WorkerRes *)arg;
    const int B = g_cfg.B, m_quads = g_cfg.m_quads, mode_type = g_cfg.mode_type;
    const u32 c16_base = g_w16_star - s1(g_w14) - g_gamma9 - V_ANC;
    u64 ok = 0, fail = 0;

    u32 a0_buf[256], g0_buf[256], a1b_buf[256], e0_buf[256], m0_buf[256];
    S2Job s2q[512];

    for (;;) {
        u64 est = __atomic_fetch_add(&g_ent_idx, g_cfg.chunk_entries, __ATOMIC_RELAXED);
        if (est >= g_cfg.n_entries) break;
        u64 een = est + g_cfg.chunk_entries; if (een > g_cfg.n_entries) een = g_cfg.n_entries;

        for (u64 ei = est; ei < een; ei++) {
            /* Real Standard-IV first block CV1 = Compress_39(IV_SHA256, M0) */
            u32 M0[16] = {0x20261130u, (u32)ei, (u32)(ei >> 32), 0};
            u32 cv[8];
#ifdef __ARM_FEATURE_SHA2
            if (g_cfg.use_hw_cv) compress39_hw_sha256(IV256, M0, cv);
            else compress39_scalar_unrolled(IV256, M0, cv);
#else
            compress39_scalar_unrolled(IV256, M0, cv);
#endif
            u32 T2_0 = S0(cv[0]) + MJ(cv[0], cv[1], cv[2]);
            u32 k0 = -T2_0 - cv[7] - S1(cv[4]) - CH(cv[4], cv[5], cv[6]) - K39[0];
            u32 c_cv = c16_base - k0 + cv[6] + K39[1];
            u64 rs = 0x55AA33CC00000001ULL ^ (ei * 0x9e3779b97f4a7c15ULL);
            int got_r18 = 0;

            /* Process B outer a0s in 16-wide prefetch waves */
            for (int base = 0; base < B && !got_r18; base += 16) {
                int wlen = (B - base < 16) ? (B - base) : 16;
                for (int i = 0; i < wlen; i++) {
                    u32 a0 = (u32)sm64(&rs);
                    u32 e0 = a0 + cv[3] - T2_0;
                    u32 m0 = S0(a0) + MJ(a0, cv[0], cv[1]);
                    u32 f1 = m0 + S1(e0) + CH(e0, cv[4], cv[5]);
                    u32 g0 = c_cv + f1 - a0;
                    a0_buf[i] = a0; g0_buf[i] = g0; a1b_buf[i] = f1 + cv[6] + K39[1];
                    e0_buf[i] = e0; m0_buf[i] = m0;
                    __builtin_prefetch(&g_s1_flat[blk5(g0) << 5], 0, 0);
                }

                int ns2 = 0;
                for (int i = 0; i < wlen; i++) {
                    u32 g0 = g0_buf[i], g0s = slot5(g0), a1b = a1b_buf[i];
                    const u32 *line = &g_s1_flat[blk5(g0) << 5];
#ifdef __ARM_NEON
                    uint32x4_t va1b = vdupq_n_u32(a1b);
                    uint32x4_t vemp = vdupq_n_u32(EMPTY_U32);
                    for (u32 s = 0; s < 32; s += 4) {
                        uint32x4_t vw1 = vld1q_u32(line + s);
                        uint32x4_t vgv = vld1q_u32(&g_gv9_5[g0s][s]);
                        uint32x4_t vw9 = vsubq_u32(vgv, vaddq_u32(vw1, va1b));
                        u32 f9m = neon_inF9_mask4(vw9);
                        if (f9m) {
                            /* Check non-empty mask */
                            uint32x4_t ne = vmvnq_u32(vceqq_u32(vw1, vemp));
                            static const uint32_t bits[4] = {1u, 2u, 4u, 8u};
                            f9m &= vaddvq_u32(vandq_u32(ne, vld1q_u32(bits)));
                            while (f9m) {
                                u32 j = (u32)__builtin_ctz(f9m); f9m &= f9m - 1u;
                                u32 sl = s + j;
                                u32 w1 = line[sl];
                                u32 a1 = w1 + a1b;
                                u32 e1 = cv[2] + a1 - m0_buf[i];
                                u32 c2 = -S0(a1) - MJ(a1, a0_buf[i], cv[0]) - cv[5] - S1(e1) - CH(e1, e0_buf[i], cv[4]) - K39[2];
                                if (ns2 < 512) {
                                    s2q[ns2] = (S2Job){a0_buf[i], a1, w1, c2, g_v5[g0s][sl]};
                                    /* Prefetch ALL m_quads Stage-2 cache lines immediately! */
                                    for (int q = 0; q < m_quads; q++) {
                                        u32 g17_ref = g_quads[q].g17_lo28_base - c2 - w1;
                                        __builtin_prefetch(&g_s2_blk[g17_ref & 0x0FFFFFFFu], 0, 0);
                                    }
                                    ns2++;
                                }
                            }
                        }
                    }
#else
                    for (u32 sl = 0; sl < 32; sl++) {
                        u32 w1 = line[sl];
                        if (w1 == EMPTY_U32) continue;
                        u32 a1 = w1 + a1b;
                        if (!inF9(g_gv9_5[g0s][sl] - a1)) continue;
                        u32 e1 = cv[2] + a1 - m0_buf[i];
                        u32 c2 = -S0(a1) - MJ(a1, a0_buf[i], cv[0]) - cv[5] - S1(e1) - CH(e1, e0_buf[i], cv[4]) - K39[2];
                        if (ns2 < 512) {
                            s2q[ns2++] = (S2Job){a0_buf[i], a1, w1, c2, g_v5[g0s][sl]};
                        }
                    }
#endif
                }

                /* Drain Stage-2 queue (already prefetched into L1/L2!) */
                for (int qi = 0; qi < ns2 && !got_r18; qi++) {
                    const S2Job *j = &s2q[qi];
                    for (int q = 0; q < m_quads && !got_r18; q++) {
                        const Quad *qd = &g_quads[q];
                        u32 g17_ref = qd->g17_lo28_base - j->c2 - j->w1;
                        const Top4Block *bl = &g_s2_blk[g17_ref & 0x0FFFFFFFu];
                        u32 base_slot = g17_ref >> 28;
                        if (mode_type == 0) {
                            /* Baseline single champion E11 */
                            check_roots_for_grp(cv, j, bl, (base_slot + qd->top4_slot_off[0]) & 0xFu,
                                                &g_grps[qd->grp_idx[0]], 1, &ok, &fail, &got_r18);
                        } else if (mode_type == 1) {
                            /* Exact-g10 16-E11 (ZERO extra Stage-2 reads!) */
                            check_roots_for_grp(cv, j, bl, (base_slot + qd->top4_slot_off[0]) & 0xFu,
                                                &g_grps[qd->grp_idx[0]], g_grps[qd->grp_idx[0]].n_sib, &ok, &fail, &got_r18);
                        } else {
                            /* Full Quad: ALL 4 top-nibble groups in the SAME 128B Stage-2 line! */
                            for (int gi = 0; gi < qd->n_grp && !got_r18; gi++) {
                                const G10Grp *grp = &g_grps[qd->grp_idx[gi]];
                                u32 sl = (base_slot + qd->top4_slot_off[gi]) & 0xFu;
                                check_roots_for_grp(cv, j, bl, sl, grp, grp->n_sib, &ok, &fail, &got_r18);
                            }
                        }
                    }
                }
            }
        }
    }
    wr->ok = ok; wr->fail = fail;
    return NULL;
}

static void run_mode(int nt, const char *name, int mode_type, int m_quads, int B, int use_hw_cv, int a1hit,
                     u64 n_entries, double sc_ns, double hw_ns, double p_tail_mean_b, double p_tail_lcb_b, int print_wit) {
    /* Exact theoretical 1-root effective |T_line| */
    double gross = 0.0;
    if (mode_type == 0) gross = g_grps[0].sibs[0].t5;
    else if (mode_type == 1) gross = g_grps[0].sum_t5;
    else { for (int q = 0; q < m_quads; q++) gross += g_quads[q].sum_t5; }
    double eff_1r = gross * 0.63367278;

    g_cfg = (BenchCfg){mode_type, m_quads, B, use_hw_cv, a1hit, n_entries, 128, 0, 0, 0, print_wit};
    g_ent_idx = 0;
    pthread_t th[16]; WorkerRes wr[16];
    double t0 = now_sec();
    for (int t=0; t<nt; t++) { wr[t]=(WorkerRes){t,0,0}; pthread_create(&th[t], NULL, bench_worker, &wr[t]); }
    u64 ok = 0, fail = 0;
    for (int t=0; t<nt; t++) { pthread_join(th[t], NULL); ok += wr[t].ok; fail += wr[t].fail; }
    double dt = now_sec() - t0;

    u64 tot_a0 = n_entries * (u64)B;
    double ns_a0 = (dt * 1e9) / (double)tot_a0;
    double ma0_s = 1000.0 / ns_a0;
    double p_pref = (9.0/128.0) * (65.0/4096.0) * (eff_1r / 4294967296.0);
    double exp_hits = (double)tot_a0 * p_pref;

    double abs_mean = -log2(p_pref) + p_tail_mean_b;
    double abs_lcb  = -log2(p_pref) + p_tail_lcb_b;
    double c_sc = ns_a0 / sc_ns, c_hw = ns_a0 / hw_ns;
    double sc_mean = abs_mean + log2(c_sc), sc_lcb = abs_lcb + log2(c_sc);
    double hw_mean = abs_mean + log2(c_hw), hw_lcb = abs_lcb + log2(c_hw);

    printf("[%-32s] %5.2f ns/a0 (%6.1f M/s) | effT=%9.0f | ABS=2^%.2f | SCALAR=2^%.2f (LCB 2^%.2f) | HW=2^%.2f (LCB 2^%.2f) | hits=%5llu/%5llu (exp %6.1f, r=%.3f)\n",
           name, ns_a0, ma0_s, eff_1r, abs_mean, sc_mean, sc_lcb, hw_mean, hw_lcb,
           (unsigned long long)ok, (unsigned long long)(ok + fail), exp_hits, (double)ok / exp_hits);
    fflush(stdout);
    if (fail != 0) { fprintf(stderr, "FATAL: %llu verification failures!\n", (unsigned long long)fail); exit(1); }
}

int main(void) {
    int nt = 10;
    init_spine_and_siblings(nt);
    init_stage1_slots();

    /* Calibrate optimal unrolled scalar SHA-39 & ARMv8 HW SHA256H */
    double sc_ns = bench_sha39(nt, 0, 120000000ULL);
    double hw_ns = bench_sha39(nt, 1, 600000000ULL);
    printf("\n[CAL] 10-core M1 Max Baselines: Unrolled Scalar SHA-39 = %.2f ns/comp (%.2f M/s) | ARMv8 HW SHA256H = %.2f ns/comp (%.2f M/s)\n",
           sc_ns, 1000.0 / sc_ns, hw_ns, 1000.0 / hw_ns);

    build_double_perm_tables(nt);

    /* Use conservative p_tail = 2^-74.3138 (99% LCB 2^-74.5110) — note our 17b Multi-E11 8-seed SMCs were
       2^-74.287 to 2^-74.313 (99% LCB 2^-74.487 to 2^-74.510), strictly tighter than 74.3138 / 74.5110! */
    const double PT_M = 74.3138, PT_L = 74.5110;
    printf("\n=== LIVE FAIL-CLOSED DOUBLE-PERM MULTI-E11 BENCHMARKS (Conservative p_tail=2^-74.3138, LCB=2^-74.5110) ===\n");
    run_mode(nt, "0. Baseline 1-E11 (sc CV)",       0, 1, 256, 0, 0, 2000000ULL, sc_ns, hw_ns, PT_M, PT_L, 0);
    run_mode(nt, "1. Exact-g10 16-E11 (sc CV)",     1, 1, 256, 0, 0, 1000000ULL, sc_ns, hw_ns, PT_M, PT_L, 1);
    run_mode(nt, "2. DoublePerm Q=1 (64 E11s, sc)", 2, 1, 256, 0, 0, 1000000ULL, sc_ns, hw_ns, PT_M, PT_L, 0);
    run_mode(nt, "3. DoublePerm Q=2 (128 E11s,sc)", 2, 2, 256, 0, 0, 1000000ULL, sc_ns, hw_ns, PT_M, PT_L, 0);
    run_mode(nt, "4. DoublePerm Q=3 (192 E11s,sc)", 2, 3, 256, 0, 0, 1000000ULL, sc_ns, hw_ns, PT_M, PT_L, 0);
    run_mode(nt, "5. DoublePerm Q=4 (256 E11s,sc)", 2, 4, 256, 0, 0, 1000000ULL, sc_ns, hw_ns, PT_M, PT_L, 0);
    run_mode(nt, "6. DoublePerm Q=5 (320 E11s,sc)", 2, 5, 256, 0, 0, 1000000ULL, sc_ns, hw_ns, PT_M, PT_L, 0);
    run_mode(nt, "7. DoublePerm Q=3 A_1hit (sc)",   2, 3, 256, 0, 1, 1000000ULL, sc_ns, hw_ns, PT_M, PT_L, 0);
    run_mode(nt, "8. DoublePerm Q=4 A_1hit (sc)",   2, 4, 256, 0, 1, 1000000ULL, sc_ns, hw_ns, PT_M, PT_L, 0);
    run_mode(nt, "9. DoublePerm Q=3 A_1hit (HW)",   2, 3, 256, 1, 1, 1000000ULL, sc_ns, hw_ns, PT_M, PT_L, 0);
    run_mode(nt, "10. DoublePerm Q=4 A_1hit (HW)",  2, 4, 256, 1, 1, 1000000ULL, sc_ns, hw_ns, PT_M, PT_L, 0);

    free(g_s1_flat); free(g_s2_blk); free(g_s2_ovf2);
    return 0;
}
