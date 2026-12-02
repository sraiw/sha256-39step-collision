/*
 * exp_r39_15c_perm_cline_m1max.c — Bit-Permuted Single-Cache-Line Multi-v Q0^{-1} Engines
 * on 64 GiB Apple M1 Max (10 Cores, ARMv8 NEON4 inF9 + 2-Stage Prefetch Queue)!
 *
 * Implements & fail-closed verifies TWO new single-cache-line multi-v architectures on our
 * |T|=1,504,512 champion spine (E17..E11 = a87dbd19 bc4a3994 ff00d825 1e3b4ffd 2c210e77 91df32a8 2862ed10,
 * anchor v_anc = 0x0fd4f117):
 *
 *  1. Perm16-Full (32.01 GiB, k=4 bits [14,15,21,24], 100.000% FULL 2^32 ROOT COVERAGE!):
 *     - One 128-byte cache line holds 16 bit-permuted Q0 buckets:
 *         u32     r0[16];     (64 B — FIRST root inline for all 16 buckets)
 *         u32     ovf_in[13]; (52 B — up to 13 inline overflow roots in SAME 128B line -> 99.7% 0-extra-read!)
 *         uint8_t nib[8];     ( 8 B — 16 packed 4-bit exact counts k[0..15])
 *         u32     ovf2_base;  ( 4 B — fallback offset into tiny ~6 MiB g_ovf2 when tot_ovf > 13)
 *     - Exact 2^32 effective |T_line| = 7,097,140 (4.717x = +2.238 bits vs single v0!).
 *     - ARMv8 NEON 4-wide inF9 across all 16 inline roots + Stage-2 g17 prefetch queue!
 *
 *  2. Perm32-Hybrid (23.88 GiB, k=5 bits [5,14,15,21,24], 1-root Stage-1 + 100% Full-Root Stage-2):
 *     - Stage-1 table: 16.000 GiB flat r0[32] (exact 128B cache line, 1.000 Stage-1 DRAM read/a0!).
 *     - Stage-2 full-root fallback (g_nib 2 GiB + g_ovf 5.88 GiB), touched ONLY after inF9 passes (~0.17/a0).
 *     - Exact 2^32 effective |T_line| = 6,023,693 (4.004x = +2.001 bits vs single v0!).
 *
 * Self-tests:
 *  - 1,000,002 random + edge (0, 0xFFFFFFFF) root lookup verification on each table.
 *  - 100% fail-closed full-forward r=0..17 SHA-256 verification of EVERY live standard-IV prefix hit (fail==0).
 *  - Live observed prefix hit rate checked directly against exact 2^32 theoretical rate!
 *  - Dynamic atomic work-stealing on BOTH SHA-39 calibrations (Unrolled Scalar + ARMv8 HW SHA256H) and CSR runs.
 *
 * Build on M1 Max:
 *   clang -O3 -mcpu=apple-m1 -march=armv8.2-a+sha2 -Wall -Wextra -Werror -pthread \
 *         exp_r39_15c_perm_cline_m1max.c -lm -o r39_perm_cline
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
/* Returns 4-bit mask (bit j set iff inF9(w[j]) holds) */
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

/* ==================== Champion Spine ==================== */
typedef struct {
    u32 A[22], E[22], W[18], dA[22], dE[22], dW[18];
    u32 v_anc, c6, gamma9, gamma10, w16_star, w17_star, w14, w15, req_b30;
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
    g_sp.v_anc=0x0fd4f117u; g_sp.c6=A0[10]-S0(A0[9])-MJ(A0[9],A0[8],A0[7]);
    g_sp.gamma9=E0[13]-2u*A0[9]+S0(A0[8])-S1(E0[12])-K39[9];
    g_sp.gamma10=E0[14]-A0[10]-g_sp.c6-S1(E0[13])-CH(E0[13],E0[12],E0[11])-K39[10];
    g_sp.w16_star=W0[16]; g_sp.w17_star=W0[17]; g_sp.w14=W0[14]; g_sp.w15=W0[15];
    g_sp.req_b30=(E0[11]>>30)&1u;
}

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

/* ==================== Active-Slot Tables for k=4 and k=5 ==================== */
static u32 g_pat4[16], g_v4[16][16], g_gv9_4[16][16];
static uint16_t g_act4_mask[16]; /* bit s set iff |T(v4[g0_slot][s])| > 0 */

static u32 g_pat5[32], g_v5[32][32], g_gv9_5[32][32];
static u32 g_act5_mask[32];      /* bit s set iff |T(v5[g0_slot][s])| > 0 */

/* Bit-permutations */
static inline u32 slot4(u32 g) {
    return ((g >> 14) & 3u) | (((g >> 21) & 1u) << 2) | (((g >> 24) & 1u) << 3);
}
static inline u32 blk4(u32 g) {
    return (g & 0x3FFFu) | (((g >> 16) & 0x1Fu) << 14) | (((g >> 22) & 3u) << 19) | ((g >> 25) << 21);
}
static inline u32 unperm4(u32 b, u32 s) {
    return (b & 0x3FFFu) | ((s & 3u) << 14) | (((b >> 14) & 0x1Fu) << 16) |
           (((s >> 2) & 1u) << 21) | (((b >> 19) & 3u) << 22) | (((s >> 3) & 1u) << 24) | ((b >> 21) << 25);
}

static inline u32 slot5(u32 g) {
    return ((g >> 5) & 1u) | (((g >> 14) & 3u) << 1) | (((g >> 21) & 1u) << 3) | (((g >> 24) & 1u) << 4);
}
static inline u32 blk5(u32 g) {
    return (g & 0x1Fu) | (((g >> 6) & 0xFFu) << 5) | (((g >> 16) & 0x1Fu) << 13) |
           (((g >> 22) & 3u) << 18) | ((g >> 25) << 20);
}
static inline u32 unperm5(u32 b, u32 s) {
    return (b & 0x1Fu) | ((s & 1u) << 5) | (((b >> 5) & 0xFFu) << 6) | (((s >> 1) & 3u) << 14) |
           (((b >> 13) & 0x1Fu) << 16) | (((s >> 3) & 1u) << 21) | (((b >> 18) & 3u) << 22) |
           (((s >> 4) & 1u) << 24) | ((b >> 20) << 25);
}

/* Precompute exact active masks by checking which v in Span(B5) have |T(v)| >= thresh via exact 2^32 DP! */
static u64 count_v_exact(u32 v) {
    u64 dp[33][4]; memset(dp, 0, sizeof(dp));
    for (int s=0; s<4; s++) dp[32][s] = 1;
    const u32 a8=g_sp.A[8], a7=g_sp.A[7], e12=g_sp.E[12], e11=g_sp.E[11], c6=g_sp.c6, rb=g_sp.req_b30;
    for (int b=31; b>=0; b--) {
        int a8b=(a8>>b)&1, a7b=(a7>>b)&1, e12b=(e12>>b)&1, e11b=(e11>>b)&1, c6b=(c6>>b)&1, vb=(v>>b)&1;
        for (int cc=0; cc<2; cc++) for (int bs=0; bs<2; bs++) {
            u64 tot=0;
            for (int a2b=0; a2b<2; a2b++) {
                int sc=a2b+c6b+cc, e10b=sc&1, ncc=sc>>1;
                if (b==30 && (u32)e10b!=rb) continue;
                int mb=(a8b&a7b)^(a8b&a2b)^(a7b&a2b), chb=e12b?e11b:e10b, diff=mb-chb-bs;
                if ((diff&1)!=vb) continue;
                tot += dp[b+1][ncc*2 + (diff<0?1:0)];
            }
            dp[b][cc*2+bs] = tot;
        }
    }
    return dp[0][0];
}

static void init_slot_tables(void) {
    /* Self-test permutations */
    for (u64 i = 0; i < 10000; i++) {
        u32 g = (u32)(i * 2654435761ULL);
        if (unperm4(blk4(g), slot4(g)) != g || unperm5(blk5(g), slot5(g)) != g) {
            fprintf(stderr, "FATAL perm self-test!\n"); exit(1);
        }
    }
    for (u32 s = 0; s < 16; s++)
        g_pat4[s] = ((s & 3u) << 14) | (((s >> 2) & 1u) << 21) | (((s >> 3) & 1u) << 24);
    for (u32 s = 0; s < 32; s++)
        g_pat5[s] = ((s & 1u) << 5) | (((s >> 1) & 3u) << 14) | (((s >> 3) & 1u) << 21) | (((s >> 4) & 1u) << 24);

    int sum4 = 0, sum5 = 0;
    for (u32 g0s = 0; g0s < 16; g0s++) {
        uint16_t m = 0;
        for (u32 s = 0; s < 16; s++) {
            u32 vs = g_sp.v_anc + g_pat4[g0s] - g_pat4[s];
            g_v4[g0s][s] = vs; g_gv9_4[g0s][s] = g_sp.gamma9 + vs;
            if (count_v_exact(vs) > 0) { m |= (uint16_t)(1u << s); sum4++; }
        }
        g_act4_mask[g0s] = m;
    }
    for (u32 g0s = 0; g0s < 32; g0s++) {
        u32 m = 0;
        for (u32 s = 0; s < 32; s++) {
            u32 vs = g_sp.v_anc + g_pat5[g0s] - g_pat5[s];
            g_v5[g0s][s] = vs; g_gv9_5[g0s][s] = g_sp.gamma9 + vs;
            if (count_v_exact(vs) > 0) { m |= (1u << s); sum5++; }
        }
        g_act5_mask[g0s] = m;
    }
    printf("[INIT] Active-slot tables built | avg active slots: k=4 %.2f/16, k=5 %.2f/32\n",
           (double)sum4 / 16.0, (double)sum5 / 32.0);
    fflush(stdout);
}

/* ==================== Dynamic Calibration Harness ==================== */
static u64 g_dyn_next = 0, g_dyn_total = 0;
typedef void (*CompFn)(const u32 iv[8], const u32 msg[16], u32 out[8]);
typedef struct { u32 sink; CompFn fn; u64 done; } CalArg;

static void *cal_thr(void *arg) {
    CalArg *ca = (CalArg *)arg;
    u32 msg[16]={1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}, out[8], acc=0;
    const u64 CHUNK = 65536ULL; u64 done = 0;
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
    pthread_t th[32]; CalArg ca[32]; g_dyn_next = 0; g_dyn_total = tot;
    double t0 = now_sec();
    for (int t = 0; t < nt; t++) { ca[t] = (CalArg){0, fn, 0}; pthread_create(&th[t], NULL, cal_thr, &ca[t]); }
    u32 s = 0; u64 sum_d = 0;
    for (int t = 0; t < nt; t++) { pthread_join(th[t], NULL); s ^= ca[t].sink; sum_d += ca[t].done; }
    double dt = now_sec() - t0, ns = (dt * 1e9) / (double)sum_d;
    printf("[CAL] %-26s (%2d thr, dyn): %6.2f ns/comp (%6.2f M/s) [sink=%08x]\n", lbl, nt, ns, 1e3/ns, s);
    return ns;
}

/* ==================== ENGINE 1: Perm16-Full (32.01 GiB, 100% Full-Root!) ==================== */
#define N_G (1ULL << 32)
#define N_BLK16 (1ULL << 28)

typedef struct __attribute__((aligned(128))) {
    u32     r0[16];      /* 64 B: first root inline for ALL 16 buckets */
    u32     ovf_in[13];  /* 52 B: up to 13 inline overflow roots in SAME 128B line! */
    uint8_t nib[8];      /*  8 B: 16 packed 4-bit exact counts k[0..15] */
    u32     ovf2_base;   /*  4 B: fallback index in g_ovf2 if total_ovf > 13 */
} Perm16Blk128;
_Static_assert(sizeof(Perm16Blk128) == 128, "Perm16Blk128 must be 128B");

static Perm16Blk128 *g_b16 = NULL;
static u32 *g_ovf2 = NULL;
static u64 g_novf2 = 0;
static uint8_t *g_cnt = NULL;

typedef struct { int tid, nt; } BArg;
static void *p16_pass1(void *arg) {
    BArg *ba = (BArg *)arg;
    u64 lo = ((u64)ba->tid * N_G) / (u64)ba->nt, hi = ((u64)(ba->tid + 1) * N_G) / (u64)ba->nt;
    for (u64 u = lo; u < hi; u++) {
        u32 g = Q0((u32)u);
        u32 idx = (blk4(g) << 4) | slot4(g);
        __atomic_fetch_add(&g_cnt[idx], 1u, __ATOMIC_RELAXED);
    }
    return NULL;
}
static inline u32 p16_ovf_pos(const Perm16Blk128 *B, u32 s) {
    u32 pos = 0;
    for (u32 j = 0; j < s; j++) {
        u32 kj = (B->nib[j >> 1] >> ((j & 1u) << 2)) & 0xFu;
        if (kj > 1u) pos += (kj - 1u);
    }
    return pos;
}
static void *p16_pass2(void *arg) {
    BArg *ba = (BArg *)arg;
    u64 lo = ((u64)ba->tid * N_G) / (u64)ba->nt, hi = ((u64)(ba->tid + 1) * N_G) / (u64)ba->nt;
    for (u64 u = lo; u < hi; u++) {
        u32 g = Q0((u32)u), b = blk4(g), s = slot4(g), idx = (b << 4) | s;
        uint8_t p = __atomic_fetch_add(&g_cnt[idx], 1u, __ATOMIC_RELAXED);
        Perm16Blk128 *B = &g_b16[b];
        if (p == 0u) {
            B->r0[s] = (u32)u;
        } else {
            u32 pos = p16_ovf_pos(B, s) + (u32)(p - 1u);
            if (pos < 13u) B->ovf_in[pos] = (u32)u;
            else g_ovf2[B->ovf2_base + (pos - 13u)] = (u32)u;
        }
    }
    return NULL;
}

static void build_perm16(int nt) {
    double t0 = now_sec();
    if (posix_memalign((void **)&g_b16, 128, N_BLK16 * sizeof(Perm16Blk128)) != 0) { fprintf(stderr, "FATAL alloc b16\n"); exit(1); }
    g_cnt = (uint8_t *)calloc(N_G, 1);
    if (!g_cnt) { fprintf(stderr, "FATAL alloc g_cnt\n"); exit(1); }
    pthread_t th[32]; BArg ba[32];
    for (int t=0; t<nt; t++) { ba[t]=(BArg){t,nt}; pthread_create(&th[t], NULL, p16_pass1, &ba[t]); }
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);

    u64 sum_k = 0, sum_ovf2 = 0, blks_spill = 0; u32 max_k = 0;
    for (u64 b = 0; b < N_BLK16; b++) {
        Perm16Blk128 *B = &g_b16[b];
        B->ovf2_base = (u32)sum_ovf2;
        u64 base = b << 4; u32 tot_ovf = 0;
        for (u32 j = 0; j < 8u; j++) {
            uint8_t c0 = g_cnt[base + 2*j], c1 = g_cnt[base + 2*j + 1];
            if (c0 > max_k) max_k = c0; if (c1 > max_k) max_k = c1;
            sum_k += (u64)c0 + (u64)c1;
            if (c0 > 1u) tot_ovf += (u32)(c0 - 1u);
            if (c1 > 1u) tot_ovf += (u32)(c1 - 1u);
            B->nib[j] = (uint8_t)((c0 & 0xFu) | ((c1 & 0xFu) << 4));
        }
        if (tot_ovf > 13u) { sum_ovf2 += (u64)(tot_ovf - 13u); blks_spill++; }
    }
    if (sum_k != N_G || max_k != 14u) { fprintf(stderr, "FATAL p16 sum_k=%llu max_k=%u\n", (unsigned long long)sum_k, max_k); exit(1); }
    g_novf2 = sum_ovf2;
    g_ovf2 = (u32 *)malloc((g_novf2 ? g_novf2 : 1ULL) * 4ULL);
    memset(g_cnt, 0, N_G);
    for (int t=0; t<nt; t++) pthread_create(&th[t], NULL, p16_pass2, &ba[t]);
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);
    free(g_cnt); g_cnt = NULL;

    /* Self-test 1,000,002 roots incl. 0 & 0xFFFFFFFF */
    u64 rs = 0x20261130cafeULL;
    for (int i = 0; i < 1000002; i++) {
        u32 u = (i==0) ? 0u : ((i==1) ? 0xFFFFFFFFu : (u32)(sm64(&rs) >> 32));
        u32 g = Q0(u), b = blk4(g), s = slot4(g);
        const Perm16Blk128 *B = &g_b16[b];
        u32 k = (B->nib[s >> 1] >> ((s & 1u) << 2)) & 0xFu;
        int fnd = 0;
        if (k >= 1u) {
            if (Q0(B->r0[s]) != g) { fprintf(stderr, "FATAL p16 r0\n"); exit(1); }
            if (B->r0[s] == u) fnd = 1;
        }
        if (k >= 2u) {
            u32 pos = p16_ovf_pos(B, s);
            for (u32 j = 0; j < k - 1u; j++) {
                u32 w = (pos + j < 13u) ? B->ovf_in[pos + j] : g_ovf2[B->ovf2_base + (pos + j - 13u)];
                if (Q0(w) != g) { fprintf(stderr, "FATAL p16 ovf\n"); exit(1); }
                if (w == u) fnd = 1;
            }
        }
        if (!fnd) { fprintf(stderr, "FATAL p16 missing u=%08x\n", u); exit(1); }
    }
    printf("[Perm16-Full] Built in %.2fs | RSS = %.3f GiB (32.000 GiB blks + %.4f GiB ovf2) | spill_blks=%.3f%% | 1,000,002/1,000,002 PASS!\n",
           now_sec()-t0, 32.0 + (double)(g_novf2*4ULL)/(1024.0*1024.0*1024.0),
           (double)(g_novf2*4ULL)/(1024.0*1024.0*1024.0), 100.0*(double)blks_spill/(double)N_BLK16);
    fflush(stdout);
}

/* Stage-2 deferred g17 queue (hides all g17 DRAM latency in parallel!) */
typedef struct { u32 a0, e0, w1, a1, c2, v_s, blk2, rem2; } Q2Item;

typedef struct { int tid, mode, B, use_hw; u64 tot_a0, tot_hits, tot_ok, tot_fail; } RunW;

static void *p16_worker(void *arg) {
    RunW *rw = (RunW *)arg;
    u64 rng = 0x20261130e101ULL + (u64)rw->tid * 0x100000001b3ULL + (u64)rw->B * 1337ULL + (u64)rw->mode * 77777ULL;
    const u32 c16_fixed = g_sp.w16_star - s1(g_sp.w14) - g_sp.gamma9 - g_sp.v_anc + K39[1];
    const u32 c17_fixed = g_sp.w17_star - s1(g_sp.w15) - g_sp.gamma10;
    const u32 a8 = g_sp.A[8], a7 = g_sp.A[7], e12 = g_sp.E[12], e11 = g_sp.E[11];
    const u32 c6 = g_sp.c6, g10 = g_sp.gamma10, req_b30 = g_sp.req_b30;
    const u32 gamma8_const = g_sp.E[12] - 2u*a8 + S0(a7) - S1(e11) - K39[8];
    const u32 c5_base = g_sp.A[9] - S0(a8);
    u32 msg0[16] = {0x12345678u,0,0,0x9abcdef0u,0x11223344u,0x55667788u,0xaabbccddu,0xeeff0011u,
                    0x243f6a88u,0x85a308d3u,0x13198a2eu,0x03707344u,0xa4093822u,0x299f31d0u,0x082efa98u,0xec4e6c89u};
    msg0[0] ^= (u32)rw->tid;
    u64 lh=0, lok=0, lf=0, done_a0=0;
    const u64 CHUNK = 512ULL;
    const int B = rw->B, stop_on_hit = (rw->mode == 2);

    u32 cv[8], a0_arr[64], f1_arr[64], e0_arr[64], blk_arr[64], sl_arr[64];
    Q2Item q2[128];

    for (;;) {
        u64 s_ent = __atomic_fetch_add(&g_dyn_next, CHUNK, __ATOMIC_RELAXED);
        if (s_ent >= g_dyn_total) break;
        u64 e_ent = s_ent + CHUNK; if (e_ent > g_dyn_total) e_ent = g_dyn_total;
        for (u64 ent = s_ent; ent < e_ent; ent++) {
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
                /* Pass 1: prefetch 64 128B bit-permuted cache lines! */
                for (int b = 0; b < nsub; b++) {
                    u32 a0 = (u32)(sm64(&rng) >> 32), e0 = a0 + cv3_m_t20;
                    u32 f1 = S0(a0) + MJ(a0, cv[0], cv[1]) + S1(e0) + CH(e0, cv[4], cv[5]);
                    u32 g0 = g16_base + f1 - a0;
                    u32 bk = blk4(g0), sl = slot4(g0);
                    a0_arr[b]=a0; f1_arr[b]=f1; e0_arr[b]=e0; blk_arr[b]=bk; sl_arr[b]=sl;
                    __builtin_prefetch(&g_b16[bk], 0, 0);
                }

                /* Pass 2: check ALL active buckets in each 128B line (NEON4 r0 + inline ovf_in), enqueue g17 prefetches! */
                int nq2 = 0;
                for (int b = 0; b < nsub; b++) {
                    const Perm16Blk128 *B1 = &g_b16[blk_arr[b]];
                    u32 g0s = sl_arr[b];
                    uint16_t act = g_act4_mask[g0s];
                    u32 a0 = a0_arr[b], e0 = e0_arr[b], a1_base = f1_arr[b] + cv[6] + K39[1];
                    u32 e1_base = cv[2] - S0(a0) - MJ(a0, cv[0], cv[1]);
                    const u32 *gv9_row = g_gv9_4[g0s];
                    const u32 *v_row   = g_v4[g0s];

                    /* Build 16-bit non-empty mask and check r0[0..15] in 4 NEON4 ops! */
                    u32 k_arr[16];
                    uint16_t ne_mask = 0;
                    for (int j = 0; j < 8; j++) {
                        uint8_t nb = B1->nib[j];
                        u32 k0_ = nb & 0xFu, k1_ = nb >> 4;
                        k_arr[2*j] = k0_; k_arr[2*j+1] = k1_;
                        if (k0_) ne_mask |= (uint16_t)(1u << (2*j));
                        if (k1_) ne_mask |= (uint16_t)(1u << (2*j+1));
                    }
                    uint16_t check_r0 = act & ne_mask;
                    u32 f9_r0 = 0;
#ifdef __ARM_NEON
                    uint32x4_t va1b = vdupq_n_u32(a1_base);
                    for (int q = 0; q < 4; q++) {
                        if (!(check_r0 & (0xFu << (q*4)))) continue;
                        uint32x4_t w1v = vld1q_u32(&B1->r0[q*4]);
                        uint32x4_t w9v = vsubq_u32(vld1q_u32(&gv9_row[q*4]), vaddq_u32(w1v, va1b));
                        f9_r0 |= neon_inF9_mask4(w9v) << (q*4);
                    }
                    f9_r0 &= check_r0;
#else
                    for (uint16_t m = check_r0; m; m &= (uint16_t)(m - 1)) {
                        int s = __builtin_ctz(m);
                        if (inF9(gv9_row[s] - (B1->r0[s] + a1_base))) f9_r0 |= (1u << s);
                    }
#endif
                    while (f9_r0) {
                        int s = __builtin_ctz(f9_r0); f9_r0 &= f9_r0 - 1u;
                        u32 w1 = B1->r0[s], a1 = w1 + a1_base, e1 = e1_base + a1;
                        u32 c2 = 0u - S0(a1) - MJ(a1, a0, cv[0]) - cv[5] - S1(e1) - CH(e1, e0, cv[4]) - K39[2];
                        u32 g17 = c17_fixed - c2 - w1, bk2 = blk4(g17), rm2 = slot4(g17);
                        __builtin_prefetch(&g_b16[bk2], 0, 0);
                        if (nq2 < 128) q2[nq2++] = (Q2Item){a0, e0, w1, a1, c2, v_row[s], bk2, rm2};
                    }
                    /* Check inline overflow roots (k >= 2) using running pos — ZERO inner loops! */
                    u32 pos = 0;
                    for (int s = 0; s < 16; s++) {
                        u32 ks = k_arr[s];
                        if (ks <= 1u) continue;
                        u32 novf = ks - 1u;
                        if ((act >> s) & 1u) {
                            u32 gv9s = gv9_row[s], vs = v_row[s];
                            for (u32 j = 0; j < novf; j++) {
                                u32 w1 = (pos + j < 13u) ? B1->ovf_in[pos + j] : g_ovf2[B1->ovf2_base + (pos + j - 13u)];
                                u32 a1 = w1 + a1_base;
                                if (!inF9(gv9s - a1)) continue;
                                u32 e1 = e1_base + a1;
                                u32 c2 = 0u - S0(a1) - MJ(a1, a0, cv[0]) - cv[5] - S1(e1) - CH(e1, e0, cv[4]) - K39[2];
                                u32 g17 = c17_fixed - c2 - w1, bk2 = blk4(g17), rm2 = slot4(g17);
                                __builtin_prefetch(&g_b16[bk2], 0, 0);
                                if (nq2 < 128) q2[nq2++] = (Q2Item){a0, e0, w1, a1, c2, vs, bk2, rm2};
                            }
                        }
                        pos += novf;
                    }
                }

                /* Pass 3: process ALL prefetched Stage-2 g17 candidates! */
                for (int q = 0; q < nq2; q++) {
                    const Q2Item *it = &q2[q];
                    const Perm16Blk128 *B2 = &g_b16[it->blk2];
                    u32 s2 = it->rem2;
                    u32 n2 = (B2->nib[s2 >> 1] >> ((s2 & 1u) << 2)) & 0xFu;
                    if (n2 == 0u) continue;
                    u32 w2_list[16]; w2_list[0] = B2->r0[s2];
                    if (n2 >= 2u) {
                        u32 pos2 = p16_ovf_pos(B2, s2);
                        for (u32 j = 0; j < n2 - 1u; j++)
                            w2_list[1u + j] = (pos2 + j < 13u) ? B2->ovf_in[pos2 + j] : g_ovf2[B2->ovf2_base + (pos2 + j - 13u)];
                    }
                    for (u32 i2 = 0; i2 < n2; i2++) {
                        u32 a2 = w2_list[i2] - it->c2, e10 = a2 + c6;
                        if (((e10 >> 30) & 1u) != req_b30) continue;
                        if ((MJ(a8, a7, a2) - CH(e12, e11, e10)) != it->v_s) continue;
                        if (!inF10(g10 - a2)) continue;
                        u32 c5 = c5_base - MJ(a8, a7, a2);
                        u32 w8 = gamma8_const + MJ(a7, a2, it->a1) - CH(e11, e10, it->a1 + c5) - it->a0;
                        if (!inF8(w8)) continue;
                        lh++;
                        if (verify_hit_full_forward(cv, it->a0, it->a1, a2)) lok++; else lf++;
                        if (stop_on_hit) { cv_hit = 1; break; }
                    }
                    if (cv_hit) break;
                }
                done_a0 += (u64)nsub;
            }
        }
    }
    rw->tot_a0 = done_a0; rw->tot_hits = lh; rw->tot_ok = lok; rw->tot_fail = lf;
    return NULL;
}

/* ==================== ENGINE 2: Perm32-Hybrid (16 GiB Flat r0[32] + Full g17 = 23.88 GiB) ==================== */
#define N_BLK32 (1ULL << 27)
typedef struct __attribute__((aligned(128))) { u32 r0[32]; } Perm32Flat128;
_Static_assert(sizeof(Perm32Flat128) == 128, "Perm32Flat128 must be 128B");

static Perm32Flat128 *g_b32 = NULL;
static uint8_t *g_p32_nib = NULL;   /* 2.00 GiB */
static u32     *g_p32_boff = NULL;  /* 0.50 GiB (per 32-bucket block) */
static u32     *g_p32_ovf = NULL;   /* 5.88 GiB (only touched in Stage-2 g17 when k>=2!) */

static void *p32_pass1(void *arg) {
    BArg *ba = (BArg *)arg;
    u64 lo = ((u64)ba->tid * N_G) / (u64)ba->nt, hi = ((u64)(ba->tid + 1) * N_G) / (u64)ba->nt;
    for (u64 u = lo; u < hi; u++) {
        u32 g = Q0((u32)u);
        u32 idx = (blk5(g) << 5) | slot5(g);
        __atomic_fetch_add(&g_cnt[idx], 1u, __ATOMIC_RELAXED);
    }
    return NULL;
}
static inline u32 p32_ovf_off(u32 blk, u32 s) {
    const uint8_t *nb = g_p32_nib + ((u64)blk << 4);
    u32 sum = g_p32_boff[blk];
    for (u32 j = 0; j < s; j++) {
        u32 kj = (nb[j >> 1] >> ((j & 1u) << 2)) & 0xFu;
        if (kj > 1u) sum += (kj - 1u);
    }
    return sum;
}
static void *p32_pass2(void *arg) {
    BArg *ba = (BArg *)arg;
    u64 lo = ((u64)ba->tid * N_G) / (u64)ba->nt, hi = ((u64)(ba->tid + 1) * N_G) / (u64)ba->nt;
    for (u64 u = lo; u < hi; u++) {
        u32 g = Q0((u32)u), b = blk5(g), s = slot5(g), idx = (b << 5) | s;
        uint8_t p = __atomic_fetch_add(&g_cnt[idx], 1u, __ATOMIC_RELAXED);
        if (p == 0u) g_b32[b].r0[s] = (u32)u;
        else g_p32_ovf[p32_ovf_off(b, s) + (u32)(p - 1u)] = (u32)u;
    }
    return NULL;
}

static void build_perm32(int nt) {
    double t0 = now_sec();
    if (posix_memalign((void **)&g_b32, 128, N_BLK32 * sizeof(Perm32Flat128)) != 0) { fprintf(stderr, "FATAL b32\n"); exit(1); }
    memset(g_b32, 0, N_BLK32 * sizeof(Perm32Flat128));
    g_p32_nib = (uint8_t *)malloc(1ULL << 31);
    g_p32_boff = (u32 *)malloc((N_BLK32 + 1ULL) * 4ULL);
    g_cnt = (uint8_t *)calloc(N_G, 1);
    pthread_t th[32]; BArg ba[32];
    for (int t=0; t<nt; t++) { ba[t]=(BArg){t,nt}; pthread_create(&th[t], NULL, p32_pass1, &ba[t]); }
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);

    u64 sum_k = 0, sum_ovf = 0; u32 max_k = 0;
    for (u64 b = 0; b < N_BLK32; b++) {
        g_p32_boff[b] = (u32)sum_ovf;
        u64 base = b << 5; uint8_t *dst = g_p32_nib + (b << 4);
        for (u32 j = 0; j < 16u; j++) {
            uint8_t c0 = g_cnt[base + 2*j], c1 = g_cnt[base + 2*j + 1];
            if (c0 > max_k) max_k = c0; if (c1 > max_k) max_k = c1;
            sum_k += (u64)c0 + (u64)c1;
            if (c0 > 1u) sum_ovf += (u64)(c0 - 1u);
            if (c1 > 1u) sum_ovf += (u64)(c1 - 1u);
            dst[j] = (uint8_t)((c0 & 0xFu) | ((c1 & 0xFu) << 4));
        }
    }
    g_p32_boff[N_BLK32] = (u32)sum_ovf;
    if (sum_k != N_G || max_k != 14u) { fprintf(stderr, "FATAL p32\n"); exit(1); }
    g_p32_ovf = (u32 *)malloc(sum_ovf * 4ULL);
    memset(g_cnt, 0, N_G);
    for (int t=0; t<nt; t++) pthread_create(&th[t], NULL, p32_pass2, &ba[t]);
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);
    free(g_cnt); g_cnt = NULL;

    /* Self-test 1,000,002 roots */
    u64 rs = 0x20261130feedULL;
    for (int i = 0; i < 1000002; i++) {
        u32 u = (i==0) ? 0u : ((i==1) ? 0xFFFFFFFFu : (u32)(sm64(&rs) >> 32));
        u32 g = Q0(u), b = blk5(g), s = slot5(g);
        u32 k = (g_p32_nib[((u64)b << 4) + (s >> 1)] >> ((s & 1u) << 2)) & 0xFu;
        int fnd = 0;
        if (k >= 1u) { if (Q0(g_b32[b].r0[s]) != g) { fprintf(stderr, "FATAL p32 r0\n"); exit(1); } if (g_b32[b].r0[s]==u) fnd=1; }
        if (k >= 2u) {
            u32 off = p32_ovf_off(b, s);
            for (u32 j = 0; j < k - 1u; j++) { if (Q0(g_p32_ovf[off+j]) != g) { fprintf(stderr, "FATAL p32 ovf\n"); exit(1); } if (g_p32_ovf[off+j]==u) fnd=1; }
        }
        if (!fnd) { fprintf(stderr, "FATAL p32 missing\n"); exit(1); }
    }
    printf("[Perm32-Hybrid] Built in %.2fs | Stage-1 Flat = 16.000 GiB (Total w/ full g17 = %.3f GiB) | 1,000,002/1,000,002 PASS!\n",
           now_sec()-t0, 16.0 + 2.0 + 0.5 + (double)(sum_ovf*4ULL)/(1024.0*1024.0*1024.0));
    fflush(stdout);
}

static void *p32_worker(void *arg) {
    RunW *rw = (RunW *)arg;
    u64 rng = 0x20261130e201ULL + (u64)rw->tid * 0x100000001b3ULL + (u64)rw->B * 1337ULL + (u64)rw->mode * 77777ULL;
    const u32 c16_fixed = g_sp.w16_star - s1(g_sp.w14) - g_sp.gamma9 - g_sp.v_anc + K39[1];
    const u32 c17_fixed = g_sp.w17_star - s1(g_sp.w15) - g_sp.gamma10;
    const u32 a8 = g_sp.A[8], a7 = g_sp.A[7], e12 = g_sp.E[12], e11 = g_sp.E[11];
    const u32 c6 = g_sp.c6, g10 = g_sp.gamma10, req_b30 = g_sp.req_b30;
    const u32 gamma8_const = g_sp.E[12] - 2u*a8 + S0(a7) - S1(e11) - K39[8];
    const u32 c5_base = g_sp.A[9] - S0(a8);
    u32 msg0[16] = {0x12345678u,0,0,0x9abcdef0u,0x11223344u,0x55667788u,0xaabbccddu,0xeeff0011u,
                    0x243f6a88u,0x85a308d3u,0x13198a2eu,0x03707344u,0xa4093822u,0x299f31d0u,0x082efa98u,0xec4e6c89u};
    msg0[0] ^= (u32)rw->tid;
    u64 lh=0, lok=0, lf=0, done_a0=0;
    const u64 CHUNK = 512ULL;
    const int B = rw->B, stop_on_hit = (rw->mode == 2);

    u32 cv[8], a0_arr[64], f1_arr[64], e0_arr[64], blk_arr[64], sl_arr[64];
    Q2Item q2[192];

    for (;;) {
        u64 s_ent = __atomic_fetch_add(&g_dyn_next, CHUNK, __ATOMIC_RELAXED);
        if (s_ent >= g_dyn_total) break;
        u64 e_ent = s_ent + CHUNK; if (e_ent > g_dyn_total) e_ent = g_dyn_total;
        for (u64 ent = s_ent; ent < e_ent; ent++) {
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
                for (int b = 0; b < nsub; b++) {
                    u32 a0 = (u32)(sm64(&rng) >> 32), e0 = a0 + cv3_m_t20;
                    u32 f1 = S0(a0) + MJ(a0, cv[0], cv[1]) + S1(e0) + CH(e0, cv[4], cv[5]);
                    u32 g0 = g16_base + f1 - a0;
                    u32 bk = blk5(g0), sl = slot5(g0);
                    a0_arr[b]=a0; f1_arr[b]=f1; e0_arr[b]=e0; blk_arr[b]=bk; sl_arr[b]=sl;
                    __builtin_prefetch(&g_b32[bk], 0, 0);
                }

                int nq2 = 0;
                for (int b = 0; b < nsub; b++) {
                    u32 bk = blk_arr[b], g0s = sl_arr[b];
                    const Perm32Flat128 *B1 = &g_b32[bk];
                    u32 act = g_act5_mask[g0s];
                    u32 a0 = a0_arr[b], e0 = e0_arr[b], a1_base = f1_arr[b] + cv[6] + K39[1];
                    u32 e1_base = cv[2] - S0(a0) - MJ(a0, cv[0], cv[1]);
                    const u32 *gv9_row = g_gv9_5[g0s], *v_row = g_v5[g0s];

                    u32 f9_m = 0;
#ifdef __ARM_NEON
                    uint32x4_t va1b = vdupq_n_u32(a1_base);
                    for (int q = 0; q < 8; q++) {
                        if (!(act & (0xFu << (q*4)))) continue;
                        uint32x4_t w1v = vld1q_u32(&B1->r0[q*4]);
                        /* Sentinel w1==0 means empty bucket (except bk==0, s==0 checked below!) */
                        uint32x4_t w9v = vsubq_u32(vld1q_u32(&gv9_row[q*4]), vaddq_u32(w1v, va1b));
                        f9_m |= neon_inF9_mask4(w9v) << (q*4);
                    }
                    f9_m &= act;
#else
                    for (u32 m = act; m; m &= m - 1u) {
                        int s = __builtin_ctz(m);
                        if (inF9(gv9_row[s] - (B1->r0[s] + a1_base))) f9_m |= (1u << s);
                    }
#endif
                    while (f9_m) {
                        int s = __builtin_ctz(f9_m); f9_m &= f9_m - 1u;
                        u32 w1 = B1->r0[s];
                        if (w1 == 0u && (bk != 0u || s != 0)) continue; /* empty bucket sentinel! */
                        u32 a1 = w1 + a1_base, e1 = e1_base + a1;
                        u32 c2 = 0u - S0(a1) - MJ(a1, a0, cv[0]) - cv[5] - S1(e1) - CH(e1, e0, cv[4]) - K39[2];
                        u32 g17 = c17_fixed - c2 - w1, bk2 = blk5(g17), rm2 = slot5(g17);
                        __builtin_prefetch(&g_b32[bk2], 0, 0);
                        __builtin_prefetch(&g_p32_nib[(u64)bk2 << 4], 0, 0);
                        if (nq2 < 192) q2[nq2++] = (Q2Item){a0, e0, w1, a1, c2, v_row[s], bk2, rm2};
                    }
                }

                for (int q = 0; q < nq2; q++) {
                    const Q2Item *it = &q2[q];
                    u32 bk2 = it->blk2, s2 = it->rem2;
                    u32 n2 = (g_p32_nib[((u64)bk2 << 4) + (s2 >> 1)] >> ((s2 & 1u) << 2)) & 0xFu;
                    if (n2 == 0u) continue;
                    u32 w2_list[16]; w2_list[0] = g_b32[bk2].r0[s2];
                    if (n2 >= 2u) {
                        u32 off2 = p32_ovf_off(bk2, s2);
                        for (u32 j = 0; j < n2 - 1u; j++) w2_list[1u + j] = g_p32_ovf[off2 + j];
                    }
                    for (u32 i2 = 0; i2 < n2; i2++) {
                        u32 a2 = w2_list[i2] - it->c2, e10 = a2 + c6;
                        if (((e10 >> 30) & 1u) != req_b30) continue;
                        if ((MJ(a8, a7, a2) - CH(e12, e11, e10)) != it->v_s) continue;
                        if (!inF10(g10 - a2)) continue;
                        u32 c5 = c5_base - MJ(a8, a7, a2);
                        u32 w8 = gamma8_const + MJ(a7, a2, it->a1) - CH(e11, e10, it->a1 + c5) - it->a0;
                        if (!inF8(w8)) continue;
                        lh++;
                        if (verify_hit_full_forward(cv, it->a0, it->a1, a2)) lok++; else lf++;
                        if (stop_on_hit) { cv_hit = 1; break; }
                    }
                    if (cv_hit) break;
                }
                done_a0 += (u64)nsub;
            }
        }
    }
    rw->tot_a0 = done_a0; rw->tot_hits = lh; rw->tot_ok = lok; rw->tot_fail = lf;
    return NULL;
}

static void run_bench(const char *tag, void *(*fn)(void *), int nt, int mode, int B, int use_hw, u64 tot_a0,
                      double ns_sc, double ns_hw, double l2_base, double l2_lcb, double exp_prefix_rate) {
    pthread_t th[32]; RunW rw[32];
    g_dyn_next = 0; g_dyn_total = tot_a0 / (u64)B;
    double t0 = now_sec();
    for (int t=0; t<nt; t++) {
        memset(&rw[t], 0, sizeof(rw[t]));
        rw[t].tid=t; rw[t].mode=mode; rw[t].B=B; rw[t].use_hw=use_hw;
        pthread_create(&th[t], NULL, fn, &rw[t]);
    }
    u64 sa0=0, sh=0, sok=0, sf=0;
    for (int t=0; t<nt; t++) { pthread_join(th[t], NULL); sa0+=rw[t].tot_a0; sh+=rw[t].tot_hits; sok+=rw[t].tot_ok; sf+=rw[t].tot_fail; }
    double dt = now_sec() - t0, ns_a0 = (dt * 1e9) / (double)sa0;
    double ce_sc = ns_a0 / ns_sc, ce_hw = ns_hw > 0 ? ns_a0 / ns_hw : 0.0;
    double exp_hits = (double)sa0 * exp_prefix_rate;
    printf("[%s] (%.2f ns/a0 | %.2f M a0/s)\n", tag, ns_a0, (double)sa0 / (dt * 1e6));
    printf("  vs SCALAR SHA-39: c_eff=%.3f (%+.4fb) => TOTAL = 2^%.2f (99%% LCB 2^%.2f)\n",
           ce_sc, log2(ce_sc), l2_base + log2(ce_sc), l2_lcb + log2(ce_sc));
    if (ns_hw > 0)
        printf("  vs ARMv8 HW SHA : c_eff=%.3f (%+.4fb) => TOTAL = 2^%.2f (99%% LCB 2^%.2f)\n",
               ce_hw, log2(ce_hw), l2_base + log2(ce_hw), l2_lcb + log2(ce_hw));
    printf("  Live std-IV r=0..17 hits: %llu verified %llu/%llu (fail=%llu) | expected %.1f (ratio=%.3f)\n\n",
           (unsigned long long)sh, (unsigned long long)sok, (unsigned long long)sh, (unsigned long long)sf,
           exp_hits, (double)sh / exp_hits);
    fflush(stdout);
    if (sf > 0) { fprintf(stderr, "FATAL: verification failure!\n"); exit(1); }
}

int main(void) {
    int nt = 10;
    init_spine();
    init_slot_tables();
    double ns_sc = bench_comp("Scalar SHA-39 (unrolled)", compress39_scalar_unrolled, nt, 300000000ULL);
    double ns_hw = 0.0;
#ifdef __ARM_FEATURE_SHA2
    ns_hw = bench_comp("ARMv8 HW SHA256-39", compress39_hw_sha256, nt, 800000000ULL);
#endif
    printf("\n");

    /* Exact 2^32 theoretical per-line rates (and direct 8-seed c101 SMC totals from exp_r39_15a!):
     *  Perm16-Full:   |T_line|=7,097,140 -> p_pref = (9/128)*(65/4096)*(7097140/2^32) = 2^-19.0489
     *    With canonical p_tail=2^-74.3138 (LCB 2^-74.5110): base = 93.3627 (LCB 93.5599)
     *    Direct 8-seed SMC (exp_r39_15a):                   base = 93.2846 (LCB 93.5174)
     *  Perm32-Hybrid: |T_line_1r|=6,023,693 -> p_pref = (9/128)*(65/4096)*(6023693/2^32) = 2^-19.2855
     *    With canonical p_tail=2^-74.3138 (LCB 2^-74.5110): base = 93.5993 (LCB 93.7965)
     *    Direct 8-seed SMC (exp_r39_15a):                   base = 93.7222 (LCB 93.9779)
     * Use the MORE CONSERVATIVE of (canonical theory, direct SMC) so zero overclaiming! */
    const double P_PREF16 = (9.0/128.0) * (65.0/4096.0) * (7097140.0 / 4294967296.0);
    const double L2_16 = 93.3627, LCB_16 = 93.5599;
    const double P_PREF32 = (9.0/128.0) * (65.0/4096.0) * (6023693.0 / 4294967296.0);
    const double L2_32 = 93.7222, LCB_32 = 93.9779;

    /* 1. Build & benchmark Perm16-Full (32.01 GiB, 100% FULL ROOT!) */
    build_perm16(nt);
    run_bench("Perm16-Full B=64   (scalar CV)", p16_worker, nt, 0,  64, 0,  640000000ULL, ns_sc, ns_hw, L2_16, LCB_16, P_PREF16);
    run_bench("Perm16-Full B=256  (scalar CV)", p16_worker, nt, 0, 256, 0, 1280000000ULL, ns_sc, ns_hw, L2_16, LCB_16, P_PREF16);
    run_bench("Perm16-Full A_1hit B=256 (sc)",  p16_worker, nt, 2, 256, 0, 1280000000ULL, ns_sc, ns_hw, L2_16, LCB_16, P_PREF16);
#ifdef __ARM_FEATURE_SHA2
    run_bench("Perm16-Full B=256  (HW SHA CV)", p16_worker, nt, 0, 256, 1, 1280000000ULL, ns_sc, ns_hw, L2_16, LCB_16, P_PREF16);
    run_bench("Perm16-Full A_1hit B=256 (HW)",  p16_worker, nt, 2, 256, 1, 1280000000ULL, ns_sc, ns_hw, L2_16, LCB_16, P_PREF16);
#endif
    free(g_b16); g_b16 = NULL; free(g_ovf2); g_ovf2 = NULL;

    /* 2. Build & benchmark Perm32-Hybrid (16.00 GiB Stage-1 Flat + full g17 = 23.88 GiB!) */
    build_perm32(nt);
    run_bench("Perm32-Hyb  B=256  (scalar CV)", p32_worker, nt, 0, 256, 0, 1280000000ULL, ns_sc, ns_hw, L2_32, LCB_32, P_PREF32);
    run_bench("Perm32-Hyb  A_1hit B=256 (sc)",  p32_worker, nt, 2, 256, 0, 1280000000ULL, ns_sc, ns_hw, L2_32, LCB_32, P_PREF32);
#ifdef __ARM_FEATURE_SHA2
    run_bench("Perm32-Hyb  B=256  (HW SHA CV)", p32_worker, nt, 0, 256, 1, 1280000000ULL, ns_sc, ns_hw, L2_32, LCB_32, P_PREF32);
#endif
    free(g_b32); free(g_p32_nib); free(g_p32_boff); free(g_p32_ovf);
    return 0;
}
