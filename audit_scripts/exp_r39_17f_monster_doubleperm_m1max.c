/*
 * exp_r39_17f_monster_doubleperm_m1max.c — Monster #1 (E12=0x95dfb2a8) Double Bit-Permuted
 * Cache-Line Multi-E11 Q0^{-1} Engine on 64 GiB Apple M1 Max (10 Cores)!
 *
 * Targets sub-2^88.5 optimal scalar / sub-2^91.5 ARMv8 HW on 39-step SHA-256!
 *
 * Spine: E17..E12 = a87dbd19 bc4a3994 ff00d825 1e3b4ffd 2c210e77 95dfb2a8 (W12 = 0x5769201f)
 *   - 1,024 exact valid E11 siblings (all sharing W14, W15, W16*, W17*, gamma9 identically!)
 *   - 64 siblings share the EXACT SAME gamma10 = 0xa57acc2b (90.69M gross / 57.47M 1-root)!
 *   - Top 2 Quads (Q#1 lo28=0x57acc2b, Q#2 lo28=0x57acc33 = Q#1 + 8) hold 99.3% of all mass (384 E11s):
 *     * Stage-1 (16.000 GiB Flat): Perm32 on bits [14,17,20,22,23] (mask 0x00d24000, anc 0x2827b117)
 *     * Stage-2 (32.018 GiB Full-Root): Perm16-Full on bits [3,29,30,31] (mask 0xe0000008, 100% full roots!)
 *       - 1-Line Mode:   100% of Q#1 + 50% of Q#2 = 193.95M gross (122.90M 1-root) in 1.00 Stage-2 line!
 *       - 1.5-Line Mode: 100% of Q#1 + 100% of Q#2 = 219.25M gross (138.93M 1-root) in 1.50 Stage-2 lines!
 *
 * Build on M1 Max:
 *   clang -O3 -mcpu=apple-m1 -march=armv8.2-a+sha2 -Wall -Wextra -Werror -pthread \
 *         exp_r39_17f_monster_doubleperm_m1max.c -lm -o r39_monster_dp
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

static double now_sec(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (double)ts.tv_sec + 1e-9*(double)ts.tv_nsec; }
static inline u64 sm64(u64 *s) { u64 z=(*s+=0x9e3779b97f4a7c15ULL); z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31); }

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

/* ==================== Unrolled Scalar + ARMv8 HW SHA-39 ==================== */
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

/* ==================== Bit Permutations ==================== */
/* Stage-1: k1 = 5 bits [14, 17, 20, 22, 23] (mask = 0x00d24000) */
static const u32 MASK_S1 = (1u<<14)|(1u<<17)|(1u<<20)|(1u<<22)|(1u<<23);
static const u32 V_ANC   = 0x2827b117u;

static inline u32 slot_s1(u32 g) {
    return ((g >> 14) & 1u) | (((g >> 17) & 1u) << 1) | (((g >> 20) & 1u) << 2) | (((g >> 22) & 3u) << 3);
}
static inline u32 blk_s1(u32 g) {
    return (g & 0x3FFFu) | (((g >> 15) & 3u) << 14) | (((g >> 18) & 3u) << 16) |
           (((g >> 21) & 1u) << 18) | ((g >> 24) << 19);
}
static inline u32 unperm_s1(u32 b, u32 s) {
    return (b & 0x3FFFu) | ((s & 1u) << 14) | (((b >> 14) & 3u) << 15) | (((s >> 1) & 1u) << 17) |
           (((b >> 16) & 3u) << 18) | (((s >> 2) & 1u) << 20) | (((b >> 18) & 1u) << 21) |
           (((s >> 3) & 3u) << 22) | ((b >> 19) << 24);
}

/* Stage-2: k2 = 4 bits [3, 29, 30, 31] (mask = 0xe0000008) — ZERO carry-out on top 3 bits! */
static inline u32 slot_s2(u32 g) {
    return ((g >> 3) & 1u) | ((g >> 29) << 1);
}
static inline u32 blk_s2(u32 g) {
    return (g & 7u) | (((g >> 4) & 0x01FFFFFFu) << 3);
}
static inline u32 unperm_s2(u32 b, u32 s) {
    return (b & 7u) | ((s & 1u) << 3) | (((b >> 3) & 0x01FFFFFFu) << 4) | ((s >> 1) << 29);
}

/* ==================== Monster #1 Spine & Exact Sibling Discovery ==================== */
static u32 g_A0[22], g_E0[22], g_W0[18], g_dA[22], g_dE[22], g_dW[18];
static u32 g_gamma9, g_w16_star, g_w17_star, g_w14, g_w15, g_ds0_11;

typedef struct { u32 e11, a7, c6, g10, w11, rb; double t5; } Sib;
typedef struct { u32 g10, g17_c; int n_sib; Sib sibs[64]; double sum_t5; } G10Grp;

static Sib g_all_sibs[2048]; static int g_n_all = 0;
static G10Grp g_q1[4], g_q2[4]; /* Q#1: lo28=0x57acc2b (4 top3 values), Q#2: lo28=0x57acc33 (4 top3 values) */
static int g_nq1 = 0, g_nq2 = 0;

static const int F10_LO[7]={2,3,9,10,13,14,15}, F10_HI[7]={16,19,20,26,27,30,31};
static uint8_t g_f10_lut[128][128]; static int g_lbi[16], g_hbi[32];
static void init_f10_lut(void) {
    for (int i=0; i<16; i++) g_lbi[i]=-1; for (int i=0; i<32; i++) g_hbi[i]=-1;
    for (int j=0; j<7; j++) { g_lbi[F10_LO[j]]=j; g_hbi[F10_HI[j]]=j; }
    for (int li=0; li<128; li++) {
        u32 wl=0; for (int j=0; j<7; j++) if ((li>>j)&1) wl|=(1u<<F10_LO[j]);
        for (int hi=0; hi<128; hi++) {
            u32 w=wl; for (int j=0; j<7; j++) if ((hi>>j)&1) w|=(1u<<F10_HI[j]);
            g_f10_lut[li][hi] = inF10(w) ? 1u : 0u;
        }
    }
}
static u64 count_sl(u32 dv, u32 bmask) {
    u64 dp0=1, dp1=0;
    for (int b=0; b<32; b++) {
        u32 db=(dv>>b)&1u, inB=(bmask>>b)&1u; u64 nd0=0, nd1=0;
        if (dp0 && (inB || db==0u)) { nd0+=dp0; if (db) nd1+=dp0; else nd0+=dp0; }
        if (dp1 && (inB || db==1u)) { if (db) nd1+=dp1; else nd0+=dp1; nd1+=dp1; }
        dp0=nd0; dp1=nd1;
    }
    return dp0 + dp1;
}
static u64 exact_T_split_dp(u32 a8, u32 a7, u32 e12, u32 e11, u32 c6, u32 g10, u32 vt, u32 rb) {
    u64 cur[8][128], nxt[8][128]; memset(cur, 0, sizeof(cur)); cur[0][0]=1;
    for (int b=0; b<16; b++) {
        memset(nxt, 0, sizeof(nxt));
        int a8b=(a8>>b)&1, a7b=(a7>>b)&1, e12b=(e12>>b)&1, e11b=(e11>>b)&1, c6b=(c6>>b)&1, g10b=(g10>>b)&1, vb=(vt>>b)&1;
        int lbit=(g_lbi[b]>=0)?(1<<g_lbi[b]):0;
        for (int st=0; st<8; st++) {
            int cc=(st>>2)&1, bv=(st>>1)&1, bw=st&1, any=0;
            for (int l=0; l<128; l++) if (cur[st][l]) { any=1; break; }
            if (!any) continue;
            for (int a2b=0; a2b<2; a2b++) {
                int sc=a2b+c6b+cc, e10b=sc&1, ncc=sc>>1;
                int mb=(a8b&a7b)^(a8b&a2b)^(a7b&a2b), chb=e12b?e11b:e10b, diff=mb-chb-bv;
                if ((diff&1)!=vb) continue;
                int nbv=diff<0?1:0, wd=g10b-a2b-bw, wb=wd&1, nbw=wd<0?1:0, nst=(ncc<<2)|(nbv<<1)|nbw;
                if (wb && lbit) { for (int l=0; l<128; l++) if (cur[st][l]) nxt[nst][l|lbit]+=cur[st][l]; }
                else { for (int l=0; l<128; l++) if (cur[st][l]) nxt[nst][l]+=cur[st][l]; }
            }
        }
        memcpy(cur, nxt, sizeof(cur));
    }
    u64 tot=0;
    for (int st0=0; st0<8; st0++) {
        int any0=0; for (int l=0; l<128; l++) if (cur[st0][l]) { any0=1; break; }
        if (!any0) continue;
        u64 hcur[8][128], hnxt[8][128]; memset(hcur, 0, sizeof(hcur)); hcur[st0][0]=1;
        for (int b=16; b<32; b++) {
            memset(hnxt, 0, sizeof(hnxt));
            int a8b=(a8>>b)&1, a7b=(a7>>b)&1, e12b=(e12>>b)&1, e11b=(e11>>b)&1, c6b=(c6>>b)&1, g10b=(g10>>b)&1, vb=(vt>>b)&1;
            int hbit=(g_hbi[b]>=0)?(1<<g_hbi[b]):0;
            for (int st=0; st<8; st++) {
                int cc=(st>>2)&1, bv=(st>>1)&1, bw=st&1, any=0;
                for (int h=0; h<128; h++) if (hcur[st][h]) { any=1; break; }
                if (!any) continue;
                for (int a2b=0; a2b<2; a2b++) {
                    int sc=a2b+c6b+cc, e10b=sc&1, ncc=sc>>1;
                    if (b==30 && (u32)e10b!=rb) continue;
                    int mb=(a8b&a7b)^(a8b&a2b)^(a7b&a2b), chb=e12b?e11b:e10b, diff=mb-chb-bv;
                    if ((diff&1)!=vb) continue;
                    int nbv=diff<0?1:0, wd=g10b-a2b-bw, wb=wd&1, nbw=wd<0?1:0, nst=(ncc<<2)|(nbv<<1)|nbw;
                    if (wb && hbit) { for (int h=0; h<128; h++) if (hcur[st][h]) hnxt[nst][h|hbit]+=hcur[st][h]; }
                    else { for (int h=0; h<128; h++) if (hcur[st][h]) hnxt[nst][h]+=hcur[st][h]; }
                }
            }
            memcpy(hcur, hnxt, sizeof(hcur));
        }
        u64 hh[128]; memset(hh, 0, sizeof(hh));
        for (int st=0; st<8; st++) for (int h=0; h<128; h++) hh[h]+=hcur[st][h];
        for (int l=0; l<128; l++) if (cur[st0][l]) { u64 lc=cur[st0][l]; for (int h=0; h<128; h++) if (hh[h]&&g_f10_lut[l][h]) tot+=lc*hh[h]; }
    }
    return tot;
}

static u32 *g_F11 = NULL; static u64 g_nF11 = 0;
typedef struct { int tid, nt; u32 *b; u64 c, cap; } F11Arg;
static void *f11_thr(void *arg) {
    F11Arg *a=(F11Arg*)arg;
    u64 lo=((u64)a->tid*(1ULL<<32))/(u64)a->nt, hi=((u64)(a->tid+1)*(1ULL<<32))/(u64)a->nt;
    a->cap=1<<17; a->b=(u32*)malloc(a->cap*4); a->c=0;
    const u32 dw11=g_dW[11], ds11=g_ds0_11;
    for (u64 w=lo; w<hi; w++) {
        u32 x=(u32)w; if ((s0(x+dw11)-s0(x))==ds11) {
            if (a->c==a->cap) { a->cap*=2; a->b=(u32*)realloc(a->b, a->cap*4); }
            a->b[a->c++]=x;
        }
    }
    return NULL;
}

static u32 g_dvs[243]; static int g_ndv = 0; static double g_sl5[243];
typedef struct { int tid, nt; } SEArg;
static void *se_thr(void *arg) {
    SEArg *a=(SEArg*)arg; u32 a8=g_A0[8], e12=g_E0[12];
    for (int i=a->tid; i<g_n_all; i+=a->nt) {
        Sib *s=&g_all_sibs[i]; double sum=0.0;
        for (int d=0; d<g_ndv; d++) {
            u32 v=V_ANC+g_dvs[d], dp=1u;
            for (int b=0; b<32 && dp; b++) {
                int a8b=(a8>>b)&1, a7b=(s->a7>>b)&1, e12b=(e12>>b)&1, e11b=(s->e11>>b)&1, c6b=(s->c6>>b)&1, vb=(v>>b)&1;
                u32 ndp=0;
                for (int st=0; st<4; st++) if ((dp>>st)&1u) {
                    int cc=st>>1, bv=st&1;
                    for (int a2b=0; a2b<2; a2b++) {
                        int sc=a2b+c6b+cc, e10b=sc&1, ncc=sc>>1;
                        if (b==30 && (u32)e10b!=s->rb) continue;
                        int mb=(a8b&a7b)^(a8b&a2b)^(a7b&a2b), chb=e12b?e11b:e10b, diff=mb-chb-bv;
                        if ((diff&1)!=vb) continue;
                        ndp |= (1u<<((ncc<<1)|(diff<0?1:0)));
                    }
                }
                dp=ndp;
            }
            if (!dp) continue;
            u64 tv = exact_T_split_dp(a8, s->a7, e12, s->e11, s->c6, s->g10, v, s->rb);
            if (tv) sum += (double)tv * g_sl5[d];
        }
        s->t5 = sum;
    }
    return NULL;
}

static u32 g_pat5[32], g_v5[32][32], g_gv9_5[32][32], g_act5_mask[32];

static int any_sib_can_hit_v(u32 v) {
    u32 a8=g_A0[8], e12=g_E0[12];
    /* Check across all siblings in Q#1 and Q#2 (fast 32-bit DP) */
    for (int qi=0; qi<g_nq1; qi++) {
        for (int si=0; si<g_q1[qi].n_sib; si++) {
            const Sib *s = &g_q1[qi].sibs[si]; u32 dp = 1u;
            for (int b=0; b<32 && dp; b++) {
                int a8b=(a8>>b)&1, a7b=(s->a7>>b)&1, e12b=(e12>>b)&1, e11b=(s->e11>>b)&1, c6b=(s->c6>>b)&1, vb=(v>>b)&1;
                u32 ndp=0;
                for (int st=0; st<4; st++) if ((dp>>st)&1u) {
                    int cc=st>>1, bv=st&1;
                    for (int a2b=0; a2b<2; a2b++) {
                        int sc=a2b+c6b+cc, e10b=sc&1, ncc=sc>>1;
                        if (b==30 && (u32)e10b!=s->rb) continue;
                        int mb=(a8b&a7b)^(a8b&a2b)^(a7b&a2b), chb=e12b?e11b:e10b, diff=mb-chb-bv;
                        if ((diff&1)!=vb) continue;
                        ndp |= (1u<<((ncc<<1)|(diff<0?1:0)));
                    }
                }
                dp = ndp;
            }
            if (dp) return 1;
        }
    }
    return 0;
}

static void init_monster(int nt) {
    /* Self-test Stage-1 and Stage-2 bijections */
    for (u64 i = 0; i < 10000; i++) {
        u32 g = (u32)(i * 2654435761ULL);
        if (unperm_s1(blk_s1(g), slot_s1(g)) != g || unperm_s2(blk_s2(g), slot_s2(g)) != g) {
            fprintf(stderr, "FATAL perm self-test!\n"); exit(1);
        }
    }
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

    /* MONSTER #1: E12 = 0x95dfb2a8 */
    E0[17]=0xa87dbd19u; E0[16]=0xbc4a3994u; E0[15]=0xff00d825u; E0[14]=0x1e3b4ffdu; E0[13]=0x2c210e77u; E0[12]=0x95dfb2a8u;
    for (int idx=17; idx>=12; idx--) A0[idx-4]=E0[idx]-A0[idx]+S0(A0[idx-1])+MJ(A0[idx-1],A0[idx-2],A0[idx-3]);
    for (int r=12; r<=17; r++) { int i=r+4; W0[r]=E0[i]-A0[i-4]-E0[i-4]-S1(E0[i-1])-CH(E0[i-1],E0[i-2],E0[i-3])-K39[r]; }
    memcpy(g_A0,A0,sizeof(A0)); memcpy(g_E0,E0,sizeof(E0)); memcpy(g_W0,W0,sizeof(W0));
    g_gamma9 = E0[13]-2u*A0[9]+S0(A0[8])-S1(E0[12])-K39[9];
    g_w16_star = W0[16]; g_w17_star = W0[17]; g_w14 = W0[14]; g_w15 = W0[15];

    init_f10_lut();
    const int b5[5] = {14, 17, 20, 22, 23};
    for (int m=0; m<243; m++) {
        int t=m; u32 dv=0;
        for (int j=0; j<5; j++) { int d=(t%3)-1; t/=3; if (d==1) dv+=(1u<<b5[j]); else if (d==-1) dv-=(1u<<b5[j]); }
        int dup=0; for (int i=0; i<g_ndv; i++) if (g_dvs[i]==dv) { dup=1; break; }
        if (!dup) { g_dvs[g_ndv]=dv; g_sl5[g_ndv]=(double)count_sl(dv,MASK_S1)/4294967296.0; g_ndv++; }
    }
    pthread_t th[16]; F11Arg fa[16];
    for (int t=0; t<nt; t++) { fa[t]=(F11Arg){t,nt,NULL,0,0}; pthread_create(&th[t], NULL, f11_thr, &fa[t]); }
    for (int t=0; t<nt; t++) { pthread_join(th[t], NULL); g_nF11+=fa[t].c; }
    g_F11=(u32*)malloc(g_nF11*4); u64 p=0; for (int t=0; t<nt; t++) { memcpy(g_F11+p, fa[t].b, fa[t].c*4); p+=fa[t].c; free(fa[t].b); }

    u32 e12=E0[12], e12_1=e12+0x40000000u, e13=E0[13], e13_1=e13+g_dE[13], e14=E0[14], e14_1=e14+g_dE[14], a8=A0[8];
    u32 w11_base = E0[15]-A0[11]-S1(e14)-CH(e14,e13,e12)-K39[11];
    u32 req_dCH10 = ((e14_1-S1(e13_1))-(e14-S1(e13)))-g_dW[10];
    for (u64 i=0; i<g_nF11; i++) {
        u32 w11=g_F11[i], e11=w11_base-w11;
        if ((CH(e13_1,e12_1,e11)-CH(e13,e12,e11))!=req_dCH10) continue;
        u32 a7=e11-A0[11]+S0(A0[10])+MJ(A0[10],A0[9],a8);
        u32 c6=A0[10]-S0(A0[9])-MJ(A0[9],a8,a7);
        u32 g10=e14-A0[10]-c6-S1(e13)-CH(e13,e12,e11)-K39[10];
        g_all_sibs[g_n_all++] = (Sib){e11, a7, c6, g10, w11, (e11>>30)&1u, 0.0};
    }
    free(g_F11); g_F11 = NULL;
    SEArg sa[16];
    for (int t=0; t<nt; t++) { sa[t]=(SEArg){t,nt}; pthread_create(&th[t], NULL, se_thr, &sa[t]); }
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);

    /* Collect Q#1 (lo28=0x57acc2b) and Q#2 (lo28=0x57acc33) nonzero siblings! */
    for (int i=0; i<g_n_all; i++) {
        if (g_all_sibs[i].t5 < 0.5) continue;
        u32 lo = g_all_sibs[i].g10 & 0x0FFFFFFFu;
        G10Grp *arr = NULL; int *narr = NULL;
        if (lo == 0x057acc2bu) { arr = g_q1; narr = &g_nq1; }
        else if (lo == 0x057acc33u) { arr = g_q2; narr = &g_nq2; }
        else continue;
        int f=-1; for (int j=0; j<*narr; j++) if (arr[j].g10==g_all_sibs[i].g10) { f=j; break; }
        if (f<0) { f=(*narr)++; arr[f].g10=g_all_sibs[i].g10; arr[f].g17_c=g_w17_star-s1(g_w15)-arr[f].g10; arr[f].n_sib=0; arr[f].sum_t5=0; }
        arr[f].sibs[arr[f].n_sib++] = g_all_sibs[i];
        arr[f].sum_t5 += g_all_sibs[i].t5;
    }
    /* Sort Q#1 and Q#2 by sum_t5 desc so g_q1[0] is exact 0xa57acc2b (64 E11s, 90.69M)! */
    for (int i=0; i<g_nq1; i++) for (int j=i+1; j<g_nq1; j++) if (g_q1[j].sum_t5>g_q1[i].sum_t5) { G10Grp t=g_q1[i]; g_q1[i]=g_q1[j]; g_q1[j]=t; }
    for (int i=0; i<g_nq2; i++) for (int j=i+1; j<g_nq2; j++) if (g_q2[j].sum_t5>g_q2[i].sum_t5) { G10Grp t=g_q2[i]; g_q2[i]=g_q2[j]; g_q2[j]=t; }
    double q1_sum=0, q2_sum=0; int q1_s=0, q2_s=0;
    for (int i=0; i<g_nq1; i++) { q1_sum += g_q1[i].sum_t5; q1_s += g_q1[i].n_sib; }
    for (int i=0; i<g_nq2; i++) { q2_sum += g_q2[i].sum_t5; q2_s += g_q2[i].n_sib; }
    printf("[MONSTER #1] E12=0x95dfb2a8 W12=0x%08x gamma9=0x%08x | Q1: %d grps (%d E11s, gross=%.0f) | Q2: %d grps (%d E11s, gross=%.0f)\n",
           g_W0[12], g_gamma9, g_nq1, q1_s, q1_sum, g_nq2, q2_s, q2_sum);
    for (int i=0; i<g_nq1; i++) printf("  Q1[%d] g10=%08x (%2d E11s) gross=%.0f\n", i, g_q1[i].g10, g_q1[i].n_sib, g_q1[i].sum_t5);
    for (int i=0; i<g_nq2; i++) printf("  Q2[%d] g10=%08x (%2d E11s) gross=%.0f\n", i, g_q2[i].g10, g_q2[i].n_sib, g_q2[i].sum_t5);

    /* Init Stage-1 active-slot masks (ONLY check slots that can actually match >= 1 sibling!) */
    for (u32 s=0; s<32; s++)
        g_pat5[s] = ((s&1u)<<14)|(((s>>1)&1u)<<17)|(((s>>2)&1u)<<20)|(((s>>3)&3u)<<22);
    int act_sum = 0;
    for (u32 g0s=0; g0s<32; g0s++) {
        u32 m = 0;
        for (u32 s=0; s<32; s++) {
            u32 vs = V_ANC + g_pat5[g0s] - g_pat5[s];
            g_v5[g0s][s] = vs; g_gv9_5[g0s][s] = g_gamma9 + vs;
            if (any_sib_can_hit_v(vs)) { m |= (1u << s); act_sum++; }
        }
        g_act5_mask[g0s] = m;
    }
    printf("[MONSTER #1] Stage-1 exact active slots: %.2f / 32.00 per cache line!\n", (double)act_sum / 32.0);
    fflush(stdout);
}

/* ==================== Fail-Closed Full-Forward r=0..17 SHA-256 Verification ==================== */
static int verify_sib_hit(const u32 cv[8], u32 a0, u32 a1, u32 a2, const Sib *sb, u32 out_W0[16]) {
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

/* ==================== Stage-2 Perm16-Full [3,29,30,31] (32.018 GiB) & Stage-1 Perm32 Flat (16 GiB) ==================== */
typedef struct __attribute__((aligned(128))) {
    u32 r0[16], ovf_in[13];
    uint8_t nib[8];
    u32 ovf2_base;
} S2Block;

static S2Block *g_s2_blk = NULL;
static u32     *g_s2_ovf2 = NULL;
static u64      g_s2_ovf2_len = 0;
#define EMPTY_U32 0xFFFFFFFFu
static u32     *g_s1_flat = NULL;

static uint8_t *g_tmpK = NULL, *g_wpos = NULL;
static u64 g_thr_o2[16], g_thr_o2_off[16];
typedef struct { int tid, nt; } BArg;

static void *b_cnt_thr(void *arg) {
    BArg *a=(BArg*)arg; u64 lo=((u64)a->tid*(1ULL<<32))/(u64)a->nt, hi=((u64)(a->tid+1)*(1ULL<<32))/(u64)a->nt;
    for (u64 u=lo; u<hi; u++) __atomic_fetch_add(&g_tmpK[Q0((u32)u)], 1u, __ATOMIC_RELAXED);
    return NULL;
}
static void *b_s2_meta_thr(void *arg) {
    BArg *a=(BArg*)arg; const u64 NB=1ULL<<28;
    u64 lo=((u64)a->tid*NB)/(u64)a->nt, hi=((u64)(a->tid+1)*NB)/(u64)a->nt, o2=0;
    for (u64 b=lo; b<hi; b++) {
        S2Block *bl = &g_s2_blk[b]; u32 to=0;
        for (u32 s=0; s<16; s+=2) {
            u32 k0=g_tmpK[unperm_s2((u32)b, s)], k1=g_tmpK[unperm_s2((u32)b, s+1u)];
            bl->nib[s>>1] = (uint8_t)((k0 & 0xFu) | ((k1 & 0xFu) << 4));
            if (k0>1u) to+=(k0-1u); if (k1>1u) to+=(k1-1u);
        }
        if (to>13u) o2 += (u64)(to-13u);
    }
    g_thr_o2[a->tid] = o2; return NULL;
}
static void *b_s2_off_thr(void *arg) {
    BArg *a=(BArg*)arg; const u64 NB=1ULL<<28;
    u64 lo=((u64)a->tid*NB)/(u64)a->nt, hi=((u64)(a->tid+1)*NB)/(u64)a->nt, cur=g_thr_o2_off[a->tid];
    for (u64 b=lo; b<hi; b++) {
        S2Block *bl = &g_s2_blk[b]; u32 to=0;
        for (u32 i=0; i<8; i++) { u32 k0=bl->nib[i]&0xFu, k1=bl->nib[i]>>4; if (k0>1u) to+=(k0-1u); if (k1>1u) to+=(k1-1u); }
        if (to>13u) { bl->ovf2_base=(u32)cur; cur+=(u64)(to-13u); } else bl->ovf2_base=0u;
    }
    return NULL;
}
static void *b_s2_fill_thr(void *arg) {
    BArg *a=(BArg*)arg; u64 lo=((u64)a->tid*(1ULL<<32))/(u64)a->nt, hi=((u64)(a->tid+1)*(1ULL<<32))/(u64)a->nt;
    for (u64 u=lo; u<hi; u++) {
        u32 g=Q0((u32)u), pos=__atomic_fetch_add(&g_wpos[g], 1u, __ATOMIC_RELAXED);
        u32 b=blk_s2(g), s=slot_s2(g); S2Block *bl=&g_s2_blk[b];
        if (pos==0u) bl->r0[s]=(u32)u;
        else {
            u32 oi = pos-1u;
            for (u32 j=0; j<s; j++) { u32 kj=(j&1u)?(bl->nib[j>>1]>>4):(bl->nib[j>>1]&0xFu); if (kj>1u) oi+=(kj-1u); }
            if (oi<13u) bl->ovf_in[oi]=(u32)u; else g_s2_ovf2[bl->ovf2_base+(oi-13u)]=(u32)u;
        }
    }
    return NULL;
}
static void *b_s1_init_thr(void *arg) {
    BArg *a=(BArg*)arg; u64 lo=((u64)a->tid*(1ULL<<32))/(u64)a->nt, hi=((u64)(a->tid+1)*(1ULL<<32))/(u64)a->nt;
    memset(g_s1_flat + lo, 0xFF, (hi - lo) * 4); return NULL;
}
static void *b_s1_fill_thr(void *arg) {
    BArg *a=(BArg*)arg; u64 lo=((u64)a->tid*(1ULL<<32))/(u64)a->nt, hi=((u64)(a->tid+1)*(1ULL<<32))/(u64)a->nt;
    for (u64 u=lo; u<hi; u++) {
        if ((u32)u == EMPTY_U32) continue; /* keep sentinel clean (1 out of 2^32) */
        u32 g=Q0((u32)u), idx=(blk_s1(g)<<5)|slot_s1(g);
        if (g_s1_flat[idx]==EMPTY_U32) g_s1_flat[idx]=(u32)u;
    }
    return NULL;
}

static void build_tables(int nt) {
    double t0 = now_sec();
    pthread_t th[16]; BArg ba[16];
    g_tmpK = (uint8_t *)calloc(1ULL << 32, 1);
    for (int t=0; t<nt; t++) { ba[t]=(BArg){t,nt}; pthread_create(&th[t], NULL, b_cnt_thr, &ba[t]); }
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);
    if (posix_memalign((void **)&g_s2_blk, 128, (1ULL<<28)*sizeof(S2Block)) != 0) { fprintf(stderr, "OOM S2\n"); exit(1); }
    for (int t=0; t<nt; t++) pthread_create(&th[t], NULL, b_s2_meta_thr, &ba[t]);
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);
    u64 to2=0; for (int t=0; t<nt; t++) { g_thr_o2_off[t]=to2; to2+=g_thr_o2[t]; }
    g_s2_ovf2_len = to2; g_s2_ovf2 = (u32 *)malloc((to2 + 16) * 4);
    for (int t=0; t<nt; t++) pthread_create(&th[t], NULL, b_s2_off_thr, &ba[t]);
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);
    g_wpos = g_tmpK; memset(g_wpos, 0, 1ULL << 32);
    for (int t=0; t<nt; t++) pthread_create(&th[t], NULL, b_s2_fill_thr, &ba[t]);
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);
    free(g_tmpK); g_tmpK = g_wpos = NULL;

    if (posix_memalign((void **)&g_s1_flat, 128, (1ULL<<32)*4) != 0) { fprintf(stderr, "OOM S1\n"); exit(1); }
    for (int t=0; t<nt; t++) pthread_create(&th[t], NULL, b_s1_init_thr, &ba[t]);
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);
    for (int t=0; t<nt; t++) pthread_create(&th[t], NULL, b_s1_fill_thr, &ba[t]);
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);

    /* Self-test 1,000,002 exact lookups on BOTH S1 and S2! */
    u64 rs = 0x20261130BEEFULL;
    for (u64 i=0; i<1000002; i++) {
        u32 u = (i==0) ? 0u : (i==1 ? 0xFFFFFFFEu : (u32)sm64(&rs));
        u32 g = Q0(u);
        u32 r1 = g_s1_flat[(blk_s1(g)<<5)|slot_s1(g)];
        if (u != EMPTY_U32 && (r1 == EMPTY_U32 || Q0(r1) != g)) { fprintf(stderr, "FATAL S1 self-test!\n"); exit(1); }
        const S2Block *bl = &g_s2_blk[blk_s2(g)]; u32 s = slot_s2(g);
        u32 k = (s&1u) ? (bl->nib[s>>1]>>4) : (bl->nib[s>>1]&0xFu);
        int found = (k>=1u && bl->r0[s]==u);
        if (k>1u && !found) {
            u32 oi=0; for (u32 j=0; j<s; j++) { u32 kj=(j&1u)?(bl->nib[j>>1]>>4):(bl->nib[j>>1]&0xFu); if (kj>1u) oi+=(kj-1u); }
            for (u32 m=0; m<k-1u; m++) { u32 rv=(oi+m<13u)?bl->ovf_in[oi+m]:g_s2_ovf2[bl->ovf2_base+(oi+m-13u)]; if (rv==u) { found=1; break; } }
        }
        if (!found) { fprintf(stderr, "FATAL S2 self-test!\n"); exit(1); }
    }
    double tot_gib = 16.0 + 32.0 + (double)(g_s2_ovf2_len * 4) / (double)(1ULL << 30);
    printf("[BUILD] Monster DoublePerm-48G built in %.2fs | Total RSS = %.3f GiB | 1,000,002/1,000,002 PASS!\n",
           now_sec() - t0, tot_gib);
    fflush(stdout);
}

/* ==================== Unthrottled Dynamic Work-Stealing SHA-39 Baseline Calibration ==================== */
static u64 g_cal_idx;
typedef struct { int hw; u64 total, chunk; u32 sink; } CalArg;
static void *cal_thr(void *arg) {
    CalArg *a=(CalArg*)arg; u32 msg[16]={0}, out[8]; u32 sink=0;
    for (;;) {
        u64 st = __atomic_fetch_add(&g_cal_idx, a->chunk, __ATOMIC_RELAXED);
        if (st >= a->total) break;
        u64 en = st + a->chunk; if (en > a->total) en = a->total;
        for (u64 i=st; i<en; i++) {
            msg[0]=(u32)i; msg[1]=(u32)(i>>32); /* ZERO serial dependency! */
#ifdef __ARM_FEATURE_SHA2
            if (a->hw) compress39_hw_sha256(IV256, msg, out); else compress39_scalar_unrolled(IV256, msg, out);
#else
            compress39_scalar_unrolled(IV256, msg, out);
#endif
            sink ^= out[0];
        }
    }
    a->sink = sink; return NULL;
}
static double bench_sha39(int nt, int hw, u64 total) {
    g_cal_idx = 0; pthread_t th[16]; CalArg ca[16]; double t0 = now_sec();
    for (int t=0; t<nt; t++) { ca[t]=(CalArg){hw,total,4096,0}; pthread_create(&th[t], NULL, cal_thr, &ca[t]); }
    u32 sink=0; for (int t=0; t<nt; t++) { pthread_join(th[t], NULL); sink ^= ca[t].sink; }
    double dt = now_sec() - t0; if (sink == 0x12345678u) printf(" ");
    return (dt * 1e9) / (double)total;
}

/* ==================== Live Fail-Closed Benchmark Engine ==================== */
/* mode:
   0 = Exact-g10 (64 E11s, g10=0xa57acc2b only, 1 slot in S2)
   1 = Q1-Only   (192 E11s, top-3 bits [29..31] in S2, 1.00 S2 line)
   2 = 1-Line    (384 E11s, bits [3,29,30,31] in S2, 100% Q1 + 50% Q2 in 1.00 S2 line!)
   3 = 1.5-Line  (384 E11s, 100% Q1 + 100% Q2 via conditional 2nd S2 line when bit3==0!)
   4 = 1-Line 1-Root-S2 (32 GiB Pure Flat simulation: r0-only Stage-2 on 1-Line!)
*/
typedef struct { int mode, B, use_hw_cv, a1hit, print_wit; u64 n_entries, chunk; } RunCfg;
static RunCfg g_rc;
static u64 g_ent_idx;
static int g_wit_cnt = 0;

typedef struct { u32 a0, a1, w1, c2, vs; } S2Job;

static inline void check_s2_slot(const u32 cv[8], const S2Job *j, const S2Block *bl, u32 sl,
                                 const G10Grp *grp, int r0_only, u64 *ok, u64 *fail, int *got_r18) {
    u32 k = (sl & 1u) ? (bl->nib[sl >> 1] >> 4) : (bl->nib[sl >> 1] & 0xFu);
    if (!k) return;
    if (r0_only) k = 1u;
    u32 roots[16]; roots[0] = bl->r0[sl];
    if (k > 1u) {
        u32 oi = 0;
        for (u32 q=0; q<sl; q++) { u32 kq=(q&1u)?(bl->nib[q>>1]>>4):(bl->nib[q>>1]&0xFu); if (kq>1u) oi+=(kq-1u); }
        for (u32 m=0; m<k-1u; m++)
            roots[1u+m] = (oi+m < 13u) ? bl->ovf_in[oi+m] : g_s2_ovf2[bl->ovf2_base + (oi+m-13u)];
    }
    const u32 a8 = g_A0[8], e12 = g_E0[12], g10 = grp->g10;
    const int ns = grp->n_sib;
    for (u32 ri = 0; ri < k; ri++) {
        u32 a2 = roots[ri] - j->c2;
        if (!inF10(g10 - a2)) continue;
        for (int si = 0; si < ns; si++) {
            const Sib *sb = &grp->sibs[si];
            u32 e10 = a2 + sb->c6;
            if (((e10 >> 30) & 1u) != sb->rb) continue;
            if ((MJ(a8, sb->a7, a2) - CH(e12, sb->e11, e10)) != j->vs) continue;
            u32 e8 = j->a0 + a8 - S0(sb->a7) - MJ(sb->a7, a2, j->a1);
            u32 e9 = j->a1 + g_A0[9] - S0(a8) - MJ(a8, sb->a7, a2);
            u32 w8 = e12 - a8 - e8 - S1(sb->e11) - CH(sb->e11, e10, e9) - K39[8];
            if (!inF8(w8)) continue;
            u32 W0[16];
            if (verify_sib_hit(cv, j->a0, j->a1, a2, sb, W0)) {
                (*ok)++;
                if (g_rc.print_wit) {
                    int wc = __atomic_fetch_add(&g_wit_cnt, 1, __ATOMIC_RELAXED);
                    if (wc < 2) {
                        printf("  [MONSTER WITNESS #%d] E12=95dfb2a8 E11=%08x W11=%08x g10=%08x v=%08x\n",
                               wc+1, sb->e11, sb->w11, g10, j->vs);
                        printf("    CV1 = [%08x,%08x,%08x,%08x,%08x,%08x,%08x,%08x]\n",
                               cv[0],cv[1],cv[2],cv[3],cv[4],cv[5],cv[6],cv[7]);
                        printf("    M1  = [%08x,%08x,%08x,%08x,%08x,%08x,%08x,%08x,\n"
                               "           %08x,%08x,%08x,%08x,%08x,%08x,%08x,%08x]\n",
                               W0[0],W0[1],W0[2],W0[3],W0[4],W0[5],W0[6],W0[7],
                               W0[8],W0[9],W0[10],W0[11],W0[12],W0[13],W0[14],W0[15]);
                    }
                }
                if (g_rc.a1hit) {
                    u32 w18 = s1(g_w16_star) + sb->w11 + s0(W0[3]) + W0[2];
                    u32 e18 = g_A0[18] + g_E0[18] + S1(g_E0[21]) + CH(g_E0[21], g_E0[20], g_E0[19]) + K39[18] + w18;
                    if ((e18 & 0x80829c01u) == 0x00020000u) *got_r18 = 1;
                }
            } else (*fail)++;
        }
    }
}

typedef struct { int tid; u64 ok, fail; } WRes;
static void *worker_fn(void *arg) {
    WRes *wr=(WRes*)arg;
    const int B=g_rc.B, mode=g_rc.mode, r0_only=(mode==4);
    const u32 c16_base = g_w16_star - s1(g_w14) - g_gamma9 - V_ANC;
    const u32 g17_q1_c = g_q1[0].g17_c; /* W17* - s1(W15) - 0xa57acc2b */
    /* Precompute top-3 offsets relative to g_q1[0] for all Q1 and Q2 groups */
    u32 q1_t3[4], q2_t3[4];
    for (int i=0; i<g_nq1; i++) q1_t3[i] = ((g_q1[i].g17_c - g17_q1_c) >> 29) & 7u;
    for (int i=0; i<g_nq2; i++) q2_t3[i] = ((g_q2[i].g17_c - (g17_q1_c - 8u)) >> 29) & 7u;

    u64 ok=0, fail=0;
    u32 a0_buf[16], g0_buf[16], a1b_buf[16], e0_buf[16], m0_buf[16];
    S2Job s2q[512];

    for (;;) {
        u64 est = __atomic_fetch_add(&g_ent_idx, g_rc.chunk, __ATOMIC_RELAXED);
        if (est >= g_rc.n_entries) break;
        u64 een = est + g_rc.chunk; if (een > g_rc.n_entries) een = g_rc.n_entries;
        for (u64 ei = est; ei < een; ei++) {
            u32 M0[16] = {0x20261201u, (u32)ei, (u32)(ei >> 32), 0};
            u32 cv[8];
#ifdef __ARM_FEATURE_SHA2
            if (g_rc.use_hw_cv) compress39_hw_sha256(IV256, M0, cv); else compress39_scalar_unrolled(IV256, M0, cv);
#else
            compress39_scalar_unrolled(IV256, M0, cv);
#endif
            u32 T2_0 = S0(cv[0]) + MJ(cv[0], cv[1], cv[2]);
            u32 k0 = -T2_0 - cv[7] - S1(cv[4]) - CH(cv[4], cv[5], cv[6]) - K39[0];
            u32 c_cv = c16_base - k0 + cv[6] + K39[1];
            u64 rs = 0x77CC55AA00000001ULL ^ (ei * 0x9e3779b97f4a7c15ULL);
            int got_r18 = 0;

            for (int base = 0; base < B && !got_r18; base += 16) {
                int wlen = (B - base < 16) ? (B - base) : 16;
                for (int i=0; i<wlen; i++) {
                    u32 a0 = (u32)sm64(&rs);
                    u32 e0 = a0 + cv[3] - T2_0;
                    u32 m0 = S0(a0) + MJ(a0, cv[0], cv[1]);
                    u32 f1 = m0 + S1(e0) + CH(e0, cv[4], cv[5]);
                    u32 g0 = c_cv + f1 - a0;
                    a0_buf[i]=a0; g0_buf[i]=g0; a1b_buf[i]=f1+cv[6]+K39[1]; e0_buf[i]=e0; m0_buf[i]=m0;
                    __builtin_prefetch(&g_s1_flat[blk_s1(g0) << 5], 0, 0);
                }
                int ns2 = 0;
                for (int i=0; i<wlen; i++) {
                    u32 g0=g0_buf[i], g0s=slot_s1(g0), a1b=a1b_buf[i], amask=g_act5_mask[g0s];
                    const u32 *line = &g_s1_flat[blk_s1(g0) << 5];
#ifdef __ARM_NEON
                    uint32x4_t va1b = vdupq_n_u32(a1b), vemp = vdupq_n_u32(EMPTY_U32);
                    for (u32 s=0; s<32; s+=4) {
                        u32 sub_a = (amask >> s) & 0xFu;
                        if (!sub_a) continue;
                        uint32x4_t vw1 = vld1q_u32(line + s);
                        uint32x4_t vgv = vld1q_u32(&g_gv9_5[g0s][s]);
                        u32 f9m = neon_inF9_mask4(vsubq_u32(vgv, vaddq_u32(vw1, va1b))) & sub_a;
                        if (f9m) {
                            uint32x4_t ne = vmvnq_u32(vceqq_u32(vw1, vemp));
                            static const uint32_t bits[4] = {1u, 2u, 4u, 8u};
                            f9m &= vaddvq_u32(vandq_u32(ne, vld1q_u32(bits)));
                            while (f9m) {
                                u32 j = (u32)__builtin_ctz(f9m); f9m &= f9m - 1u;
                                u32 sl = s + j, w1 = line[sl], a1 = w1 + a1b;
                                u32 e1 = cv[2] + a1 - m0_buf[i];
                                u32 c2 = -S0(a1) - MJ(a1, a0_buf[i], cv[0]) - cv[5] - S1(e1) - CH(e1, e0_buf[i], cv[4]) - K39[2];
                                if (ns2 < 512) {
                                    s2q[ns2++] = (S2Job){a0_buf[i], a1, w1, c2, g_v5[g0s][sl]};
                                    u32 g17 = g17_q1_c - c2 - w1;
                                    __builtin_prefetch(&g_s2_blk[blk_s2(g17)], 0, 0);
                                    if (mode == 3 && ((g17 & 8u) == 0u))
                                        __builtin_prefetch(&g_s2_blk[blk_s2(g17 - 8u)], 0, 0);
                                }
                            }
                        }
                    }
#endif
                }
                for (int qi=0; qi<ns2 && !got_r18; qi++) {
                    const S2Job *j = &s2q[qi];
                    u32 g17 = g17_q1_c - j->c2 - j->w1;
                    const S2Block *bl = &g_s2_blk[blk_s2(g17)];
                    u32 b3 = (g17 >> 3) & 1u, t3 = g17 >> 29;
                    if (mode == 0) {
                        /* Exact-g10 (64 E11s, 1 slot only!) */
                        check_s2_slot(cv, j, bl, b3 | (t3 << 1), &g_q1[0], 0, &ok, &fail, &got_r18);
                    } else {
                        /* All Q#1 groups (top-3 bits [29..31] in SAME line, 100% same-line!) */
                        for (int gi=0; gi<g_nq1 && !got_r18; gi++)
                            check_s2_slot(cv, j, bl, b3 | (((t3 + q1_t3[gi]) & 7u) << 1), &g_q1[gi], r0_only, &ok, &fail, &got_r18);
                        if (mode >= 2) {
                            if (b3 == 1u) {
                                /* g17 - 8 flips bit 3 from 1->0: ALREADY IN THE EXACT SAME 128B LINE! */
                                for (int gi=0; gi<g_nq2 && !got_r18; gi++)
                                    check_s2_slot(cv, j, bl, 0u | (((t3 + q2_t3[gi]) & 7u) << 1), &g_q2[gi], r0_only, &ok, &fail, &got_r18);
                            } else if (mode == 3) {
                                /* bit 3 == 0 -> borrow into bit 4 -> fetch 2nd prefetched line (50% of hits -> 1.50 lines avg!) */
                                u32 g17_2 = g17 - 8u;
                                const S2Block *bl2 = &g_s2_blk[blk_s2(g17_2)];
                                u32 t3_2 = g17_2 >> 29;
                                for (int gi=0; gi<g_nq2 && !got_r18; gi++)
                                    check_s2_slot(cv, j, bl2, 1u | (((t3_2 + q2_t3[gi]) & 7u) << 1), &g_q2[gi], 0, &ok, &fail, &got_r18);
                            }
                        }
                    }
                }
            }
        }
    }
    wr->ok = ok; wr->fail = fail; return NULL;
}

static void run_bench(int nt, const char *name, int mode, int B, int hw_cv, int a1hit, u64 n_ent,
                      double sc_ns, double hw_ns, double pt_m, double pt_l, int print_wit) {
    double q1_s=0, q2_s=0;
    for (int i=0; i<g_nq1; i++) q1_s += g_q1[i].sum_t5;
    for (int i=0; i<g_nq2; i++) q2_s += g_q2[i].sum_t5;
    const double P1R = 0.63367278;
    double eff_T = 0.0;
    if (mode == 0) eff_T = g_q1[0].sum_t5 * P1R;
    else if (mode == 1) eff_T = q1_s * P1R;
    else if (mode == 2) eff_T = (q1_s + 0.5 * q2_s) * P1R;
    else if (mode == 3) eff_T = (q1_s + q2_s) * P1R;
    else if (mode == 4) eff_T = (q1_s + 0.5 * q2_s) * P1R * P1R;

    g_rc = (RunCfg){mode, B, hw_cv, a1hit, print_wit, n_ent, 128};
    g_ent_idx = 0; g_wit_cnt = 0;
    pthread_t th[16]; WRes wr[16]; double t0 = now_sec();
    for (int t=0; t<nt; t++) { wr[t]=(WRes){t,0,0}; pthread_create(&th[t], NULL, worker_fn, &wr[t]); }
    u64 ok=0, fail=0;
    for (int t=0; t<nt; t++) { pthread_join(th[t], NULL); ok+=wr[t].ok; fail+=wr[t].fail; }
    double dt = now_sec() - t0;

    u64 tot_a0 = n_ent * (u64)B;
    double ns_a0 = (dt * 1e9) / (double)tot_a0;
    double p_pref = (9.0/128.0) * (65.0/4096.0) * (eff_T / 4294967296.0);
    double exp_h = (double)tot_a0 * p_pref;
    double abs_m = -log2(p_pref) + pt_m, abs_l = -log2(p_pref) + pt_l;
    double c_sc = ns_a0 / sc_ns, c_hw = ns_a0 / hw_ns;
    printf("[%-31s] %5.2f ns/a0 (%6.1f M/s) | effT=%9.0f | ABS=2^%.2f | SC=2^%.2f (LCB 2^%.2f) | HW=2^%.2f (LCB 2^%.2f) | hits=%5llu/%5llu (exp %6.1f, r=%.3f)\n",
           name, ns_a0, 1000.0/ns_a0, eff_T, abs_m,
           abs_m + log2(c_sc), abs_l + log2(c_sc), abs_m + log2(c_hw), abs_l + log2(c_hw),
           (unsigned long long)ok, (unsigned long long)(ok+fail), exp_h, (double)ok / exp_h);
    fflush(stdout);
    if (fail != 0) { fprintf(stderr, "FATAL fail=%llu!\n", (unsigned long long)fail); exit(1); }
}

int main(void) {
    int nt = 10;
    init_monster(nt);
    double sc_ns = bench_sha39(nt, 0, 160000000ULL);
    double hw_ns = bench_sha39(nt, 1, 800000000ULL);
    printf("\n[CAL] 10-core M1 Max Baselines: Unrolled Scalar SHA-39 = %.2f ns/comp (%.2f M/s) | ARMv8 HW SHA256H = %.2f ns/comp (%.2f M/s)\n",
           sc_ns, 1000.0/sc_ns, hw_ns, 1000.0/hw_ns);
    build_tables(nt);

    /* Use Monster #1's EXACT measured 8-seed matched c101 SMC tail from exp_r39_17e:
       p_tail = 2^-74.3531 (99% Student-t LCB = 2^-74.5350)! Strictly honest & conservative! */
    const double PT_M = 74.3531, PT_L = 74.5350;
    printf("\n=== MONSTER #1 (E12=0x95dfb2a8) LIVE BENCHMARKS (8-seed SMC p_tail=2^-74.3531, 99%% LCB=2^-74.5350) ===\n");
    run_bench(nt, "0. Exact-g10 (64 E11s, sc CV)",  0, 256, 0, 0, 500000ULL, sc_ns, hw_ns, PT_M, PT_L, 1);
    run_bench(nt, "1. Q1-Only (192 E11s, 1L, sc)",   1, 256, 0, 0, 500000ULL, sc_ns, hw_ns, PT_M, PT_L, 0);
    run_bench(nt, "2. DoublePerm 1-Line (384, sc)",  2, 256, 0, 0, 500000ULL, sc_ns, hw_ns, PT_M, PT_L, 0);
    run_bench(nt, "3. DoublePerm 1.5-Line (384,sc)", 3, 256, 0, 0, 500000ULL, sc_ns, hw_ns, PT_M, PT_L, 0);
    run_bench(nt, "4. DoublePerm 1-Line A1hit(sc)",  2, 256, 0, 1, 500000ULL, sc_ns, hw_ns, PT_M, PT_L, 0);
    run_bench(nt, "5. DoublePerm 1.5L A1hit (sc)",   3, 256, 0, 1, 500000ULL, sc_ns, hw_ns, PT_M, PT_L, 0);
    run_bench(nt, "6. DoublePerm 1-Line A1hit(HW)",  2, 256, 1, 1, 500000ULL, sc_ns, hw_ns, PT_M, PT_L, 0);
    run_bench(nt, "7. DoublePerm 1.5L A1hit (HW)",   3, 256, 1, 1, 500000ULL, sc_ns, hw_ns, PT_M, PT_L, 0);
    run_bench(nt, "8. 32G-PureFlat 1-Line (384,sc)", 4, 256, 0, 0, 500000ULL, sc_ns, hw_ns, PT_M, PT_L, 0);

    free(g_s1_flat); free(g_s2_blk); free(g_s2_ovf2);
    return 0;
}
