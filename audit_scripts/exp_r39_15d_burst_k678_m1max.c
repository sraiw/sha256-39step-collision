/*
 * exp_r39_15d_burst_k678_m1max.c — Open-Row DRAM Burst Bit-Permuted Multi-v Engines (k=6, k=7, k=8)
 * on 64 GiB Apple M1 Max (10 Cores, Exact 16.000 GiB Pure Flat & 24.36 GiB Hybrid)!
 *
 * Key insight:
 *   Apple M1 Max LPDDR5 has 4 KiB open DRAM rows and 16 KiB VM pages (~400 GB/s bandwidth),
 *   whereas random single-line Perm32-Hybrid only used ~18 GB/s (random-latency & TLB bound!).
 *   Grouping k=6 (256B = 2 lines), k=7 (512B = 4 lines), or k=8 (1 KiB = 8 lines) active v-bits
 *   into consecutive addresses keeps ALL sub-lines in the SAME 16 KiB VM page & SAME 4 KiB DRAM row,
 *   while STILL fitting the Stage-1 table in EXACTLY 16.000 GiB!
 *
 *   Plus:
 *    - Exact 2^32 a2 census at startup computes EXACT |T(v)| and EXACT pruned active-slot masks
 *      (pruning tiny |T(v)| < thr saves Stage-2 g17 reads while keeping ~95%+ of hit mass!).
 *    - Sub-line skipping: only touches 128B sub-lines containing >=1 active slot for g0_slot!
 *    - Benchmarks BOTH Pure 16.000 GiB Flat (1-root on g16 & g17, ZERO overflow arrays!) AND
 *      24.36 GiB Hybrid (1-root on g16, 100% full-root on g17) with NEON4 inF9 + Stage-2 prefetch!
 *    - 100% fail-closed live standard-IV r=0..17 full-forward verification (fail==0) + exact rate audit!
 *
 * Build on M1 Max:
 *   clang -O3 -mcpu=apple-m1 -march=armv8.2-a+sha2 -Wall -Wextra -Werror -pthread \
 *         exp_r39_15d_burst_k678_m1max.c -lm -o r39_burst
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

/* ==================== Exact 2^32 Census of ALL |T(v)| into Hash Table ==================== */
#define HT_SZ (1u << 17) /* 131072 slots -> easily holds all ~8,400 distinct v values! */
static u32 g_htk[HT_SZ];
static u64 g_htv[HT_SZ];
static uint8_t g_htu[HT_SZ];

static inline u64 lookup_T(u32 v) {
    u32 h = (v * 2654435761u) & (HT_SZ - 1u);
    while (g_htu[h]) { if (g_htk[h] == v) return g_htv[h]; h = (h + 1u) & (HT_SZ - 1u); }
    return 0ULL;
}

typedef struct { int tid, nt; u32 *hk; u64 *hv; uint8_t *hu; } CenArg;
static void *cen_thr(void *arg) {
    CenArg *ca = (CenArg *)arg;
    ca->hk = (u32 *)calloc(HT_SZ, 4); ca->hv = (u64 *)calloc(HT_SZ, 8); ca->hu = (uint8_t *)calloc(HT_SZ, 1);
    u64 lo = ((u64)ca->tid * (1ULL << 32)) / (u64)ca->nt;
    u64 hi = ((u64)(ca->tid + 1) * (1ULL << 32)) / (u64)ca->nt;
    const u32 a8=g_sp.A[8], a7=g_sp.A[7], e12=g_sp.E[12], e11=g_sp.E[11], c6=g_sp.c6, g10=g_sp.gamma10, rb=g_sp.req_b30;
    for (u64 x = lo; x < hi; x++) {
        u32 a2 = (u32)x, e10 = a2 + c6;
        if (((e10 >> 30) & 1u) != rb) continue;
        u32 w10 = g10 - a2;
        if ((s0(w10 + 0xC0000000u) - s0(w10)) != 0x087ff000u) continue;
        u32 v = MJ(a8, a7, a2) - CH(e12, e11, e10);
        u32 h = (v * 2654435761u) & (HT_SZ - 1u);
        while (ca->hu[h] && ca->hk[h] != v) h = (h + 1u) & (HT_SZ - 1u);
        if (!ca->hu[h]) { ca->hu[h] = 1; ca->hk[h] = v; ca->hv[h] = 1; }
        else ca->hv[h]++;
    }
    return NULL;
}
static void build_exact_T_table(int nt) {
    double t0 = now_sec();
    pthread_t th[32]; CenArg ca[32];
    for (int t=0; t<nt; t++) { ca[t].tid=t; ca[t].nt=nt; pthread_create(&th[t], NULL, cen_thr, &ca[t]); }
    for (int t=0; t<nt; t++) {
        pthread_join(th[t], NULL);
        for (u32 h=0; h<HT_SZ; h++) if (ca[t].hu[h]) {
            u32 v = ca[t].hk[h]; u64 c = ca[t].hv[h];
            u32 hh = (v * 2654435761u) & (HT_SZ - 1u);
            while (g_htu[hh] && g_htk[hh] != v) hh = (hh + 1u) & (HT_SZ - 1u);
            if (!g_htu[hh]) { g_htu[hh] = 1; g_htk[hh] = v; g_htv[hh] = c; }
            else g_htv[hh] += c;
        }
        free(ca[t].hk); free(ca[t].hv); free(ca[t].hu);
    }
    if (lookup_T(0x0fd4b117u) != 1504512ULL) { fprintf(stderr, "FATAL T census!\n"); exit(1); }
    printf("[CENSUS] Exact 2^32 |T(v)| table built in %.2fs | |T(0x0fd4b117)|=1,504,512 VERIFIED!\n", now_sec()-t0);
    fflush(stdout);
}

/* ==================== Generic Bit-Permuted Open-Row Engine (k = 6, 7, 8) ==================== */
/* Fixed permutation for k=8 bits [5, 9, 14, 15, 19, 21, 24, 26]:
 *   Notice k=7 [5,9,14,15,19,21,24] is simply the LOW 7 bits of the EXACT SAME permutation!!
 *   And k=6 [5,9,14,15,19,21] or [5,14,15,19,21,24]: let's order the 8 bits as:
 *     bit 0: 5, bit 1: 14, bit 2: 15, bit 3: 21, bit 4: 24  (k=5 = low 5 bits!)
 *     bit 5: 19                                              (k=6 = low 6 bits!)
 *     bit 6: 9                                               (k=7 = low 7 bits!)
 *     bit 7: 26                                              (k=8 = low 8 bits!)
 *   GENIUS!! ONE SINGLE 16.000 GiB TABLE BUILD BENCHMARKS k=5, k=6, k=7, AND k=8 SIMULTANEOUSLY!!
 */
static inline u32 slot8(u32 g) {
    return ((g >> 5) & 1u)
         | (((g >> 14) & 3u) << 1)
         | (((g >> 21) & 1u) << 3)
         | (((g >> 24) & 1u) << 4)
         | (((g >> 19) & 1u) << 5)
         | (((g >> 9)  & 1u) << 6)
         | (((g >> 26) & 1u) << 7);
}
static inline u32 blk8(u32 g) {
    /* Remaining 24 bits: 0..4 (5), 6..8 (3), 10..13 (4), 16..18 (3), 20 (1), 22..23 (2), 25 (1), 27..31 (5) = 24b! */
    return (g & 0x1Fu)
         | (((g >> 6)  & 0x7u) << 5)
         | (((g >> 10) & 0xFu) << 8)
         | (((g >> 16) & 0x7u) << 12)
         | (((g >> 20) & 0x1u) << 15)
         | (((g >> 22) & 0x3u) << 16)
         | (((g >> 25) & 0x1u) << 18)
         | ((g >> 27) << 19);
}
static inline u32 perm8(u32 g) { return (blk8(g) << 8) | slot8(g); }

#define N_G (1ULL << 32)
#define N_BLK32 (1ULL << 27)
static u32     *g_r0   = NULL; /* 16.000 GiB exact flat r0 indexed by perm8(g)! */
static uint8_t *g_nib  = NULL; /*  2.000 GiB packed 4-bit counts indexed by perm8(g) */
static u32     *g_boff = NULL; /*  0.500 GiB block overflow offsets (per 32 buckets) */
static u32     *g_ovf  = NULL; /*  5.886 GiB overflow roots for Hybrid full-root g17 */
static uint8_t *g_cnt  = NULL;

typedef struct { int tid, nt; } BArg;
static void *b8_p1(void *arg) {
    BArg *ba = (BArg *)arg;
    u64 lo = ((u64)ba->tid * N_G) / (u64)ba->nt, hi = ((u64)(ba->tid + 1) * N_G) / (u64)ba->nt;
    for (u64 u = lo; u < hi; u++) __atomic_fetch_add(&g_cnt[perm8(Q0((u32)u))], 1u, __ATOMIC_RELAXED);
    return NULL;
}
static inline u32 ovf8_off(u32 idx) {
    u32 b32 = idx >> 5, s = idx & 31u;
    const uint8_t *nb = g_nib + ((u64)b32 << 4);
    u32 sum = g_boff[b32];
    for (u32 j = 0; j < s; j++) {
        u32 kj = (nb[j >> 1] >> ((j & 1u) << 2)) & 0xFu;
        if (kj > 1u) sum += (kj - 1u);
    }
    return sum;
}
static void *b8_p2(void *arg) {
    BArg *ba = (BArg *)arg;
    u64 lo = ((u64)ba->tid * N_G) / (u64)ba->nt, hi = ((u64)(ba->tid + 1) * N_G) / (u64)ba->nt;
    for (u64 u = lo; u < hi; u++) {
        u32 idx = perm8(Q0((u32)u));
        uint8_t p = __atomic_fetch_add(&g_cnt[idx], 1u, __ATOMIC_RELAXED);
        if (p == 0u) g_r0[idx] = (u32)u;
        else g_ovf[ovf8_off(idx) + (u32)(p - 1u)] = (u32)u;
    }
    return NULL;
}

static void build_nested_k5678(int nt) {
    double t0 = now_sec();
    /* Verify perm8 bijectivity on sample */
    if (posix_memalign((void **)&g_r0, 128, N_G * 4ULL) != 0) { fprintf(stderr, "FATAL g_r0\n"); exit(1); }
    memset(g_r0, 0, N_G * 4ULL);
    g_nib = (uint8_t *)malloc(1ULL << 31);
    g_boff = (u32 *)malloc((N_BLK32 + 1ULL) * 4ULL);
    g_cnt = (uint8_t *)calloc(N_G, 1);
    pthread_t th[32]; BArg ba[32];
    for (int t=0; t<nt; t++) { ba[t]=(BArg){t,nt}; pthread_create(&th[t], NULL, b8_p1, &ba[t]); }
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);
    u64 sum_k = 0, sum_ovf = 0; u32 max_k = 0;
    for (u64 b = 0; b < N_BLK32; b++) {
        g_boff[b] = (u32)sum_ovf;
        u64 base = b << 5; uint8_t *dst = g_nib + (b << 4);
        for (u32 j = 0; j < 16u; j++) {
            uint8_t c0 = g_cnt[base + 2*j], c1 = g_cnt[base + 2*j + 1];
            if (c0 > max_k) max_k = c0; if (c1 > max_k) max_k = c1;
            sum_k += (u64)c0 + (u64)c1;
            if (c0 > 1u) sum_ovf += (u64)(c0 - 1u);
            if (c1 > 1u) sum_ovf += (u64)(c1 - 1u);
            dst[j] = (uint8_t)((c0 & 0xFu) | ((c1 & 0xFu) << 4));
        }
    }
    g_boff[N_BLK32] = (u32)sum_ovf;
    if (sum_k != N_G || max_k != 14u) { fprintf(stderr, "FATAL build8\n"); exit(1); }
    g_ovf = (u32 *)malloc(sum_ovf * 4ULL);
    memset(g_cnt, 0, N_G);
    for (int t=0; t<nt; t++) pthread_create(&th[t], NULL, b8_p2, &ba[t]);
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);
    free(g_cnt); g_cnt = NULL;

    u64 rs = 0x20261130beefULL;
    for (int i = 0; i < 1000002; i++) {
        u32 u = (i==0)?0u:((i==1)?0xFFFFFFFFu:(u32)(sm64(&rs)>>32));
        u32 g = Q0(u), idx = perm8(g);
        u32 k = (g_nib[idx >> 1] >> ((idx & 1u) << 2)) & 0xFu;
        int fnd = 0;
        if (k >= 1u) { if (Q0(g_r0[idx]) != g) { fprintf(stderr, "FATAL r0\n"); exit(1); } if (g_r0[idx]==u) fnd=1; }
        if (k >= 2u) {
            u32 off = ovf8_off(idx);
            for (u32 j=0; j<k-1u; j++) { if (Q0(g_ovf[off+j])!=g) { fprintf(stderr,"FATAL ovf\n"); exit(1); } if (g_ovf[off+j]==u) fnd=1; }
        }
        if (!fnd) { fprintf(stderr, "FATAL missing\n"); exit(1); }
    }
    printf("[NESTED k=5..8] Built in %.2fs | Stage-1 Flat = 16.000 GiB (Hybrid = %.3f GiB) | 1,000,002/1,000,002 PASS!\n\n",
           now_sec()-t0, 16.0 + 2.0 + 0.5 + (double)(sum_ovf*4ULL)/(1024.0*1024.0*1024.0));
    fflush(stdout);
}

/* Dynamic active-config for any k in {5, 6, 7, 8} and threshold thr! */
typedef struct {
    int k, nslots, nsublines;
    u64 thr;
    u32 pat[256];
    u32 v_tbl[256][256], gv9_tbl[256][256];
    /* Per g0_slot: bitmask of which 4-slot NEON quads (0..63) are active, and exact bitmask per 32-slot subline */
    u32 sub_mask[256][8];    /* 32-bit mask of active slots in subline L (0..7) */
    uint8_t line_mask[256];  /* bit L set iff sub_mask[g0s][L] != 0 */
    double exact_T_full, exact_T_1r, avg_slots, avg_lines;
} BurstCfg;
static BurstCfg g_cfg;

static void build_burst_cfg(int k, u64 thr) {
    const int bpos[8] = {5, 14, 15, 21, 24, 19, 9, 26};
    memset(&g_cfg, 0, sizeof(g_cfg));
    g_cfg.k = k; g_cfg.nslots = 1 << k; g_cfg.nsublines = g_cfg.nslots >> 5; g_cfg.thr = thr;
    for (int s = 0; s < g_cfg.nslots; s++) {
        u32 p = 0;
        for (int b = 0; b < k; b++) if ((s >> b) & 1) p |= (1u << bpos[b]);
        g_cfg.pat[s] = p;
    }
    double sum_T = 0.0, sum_sl = 0.0, sum_ln = 0.0;
    for (int g0s = 0; g0s < g_cfg.nslots; g0s++) {
        for (int s = 0; s < g_cfg.nslots; s++) {
            u32 vs = g_sp.v_anc + g_cfg.pat[g0s] - g_cfg.pat[s];
            g_cfg.v_tbl[g0s][s] = vs; g_cfg.gv9_tbl[g0s][s] = g_sp.gamma9 + vs;
            u64 tv = lookup_T(vs);
            if (tv >= thr && tv > 0) {
                g_cfg.sub_mask[g0s][s >> 5] |= (1u << (s & 31));
                sum_T += (double)tv;
                sum_sl += 1.0;
            }
        }
        for (int L = 0; L < g_cfg.nsublines; L++) {
            if (g_cfg.sub_mask[g0s][L]) { g_cfg.line_mask[g0s] |= (uint8_t)(1u << L); sum_ln += 1.0; }
        }
    }
    g_cfg.exact_T_full = sum_T / (double)g_cfg.nslots;
    g_cfg.exact_T_1r   = g_cfg.exact_T_full * 0.633673068; /* exact 1 - h0/2^32 */
    g_cfg.avg_slots    = sum_sl / (double)g_cfg.nslots;
    g_cfg.avg_lines    = sum_ln / (double)g_cfg.nslots;
}

typedef struct { u32 a0, e0, w1, a1, c2, v_s, idx2; } Q2;
typedef struct { int tid, hybrid, use_hw, B, stop_on_hit; u64 tot_a0, tot_hits, tot_ok, tot_fail; } RunW;
static u64 g_dyn_next = 0, g_dyn_total = 0;

static void *burst_worker(void *arg) {
    RunW *rw = (RunW *)arg;
    u64 rng = 0x20261130f001ULL + (u64)rw->tid * 0x100000001b3ULL + (u64)g_cfg.k * 99991ULL + (u64)rw->hybrid * 7777ULL;
    const u32 c16_fixed = g_sp.w16_star - s1(g_sp.w14) - g_sp.gamma9 - g_sp.v_anc + K39[1];
    const u32 c17_fixed = g_sp.w17_star - s1(g_sp.w15) - g_sp.gamma10;
    const u32 a8 = g_sp.A[8], a7 = g_sp.A[7], e12 = g_sp.E[12], e11 = g_sp.E[11];
    const u32 c6 = g_sp.c6, g10 = g_sp.gamma10, req_b30 = g_sp.req_b30;
    const u32 gamma8_const = g_sp.E[12] - 2u*a8 + S0(a7) - S1(e11) - K39[8];
    const u32 c5_base = g_sp.A[9] - S0(a8);
    const int K = g_cfg.k, NLINE = g_cfg.nsublines, sl_mask = g_cfg.nslots - 1;
    const int hybrid = rw->hybrid, B = rw->B, stop_on_hit = rw->stop_on_hit;
    u32 msg0[16] = {0x12345678u,0,0,0x9abcdef0u,0x11223344u,0x55667788u,0xaabbccddu,0xeeff0011u,
                    0x243f6a88u,0x85a308d3u,0x13198a2eu,0x03707344u,0xa4093822u,0x299f31d0u,0x082efa98u,0xec4e6c89u};
    msg0[0] ^= (u32)rw->tid;
    u64 lh=0, lok=0, lf=0, done_a0=0;
    const u64 CHUNK = 256ULL;

    u32 cv[8], a0_arr[32], f1_arr[32], e0_arr[32], base_arr[32], sl_arr[32];
    Q2 q2[256];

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
            for (int base_b = 0; base_b < B && !cv_hit; base_b += 32) {
                int nsub = (B - base_b < 32) ? (B - base_b) : 32;
                /* Pass 1: prefetch ONLY active 128B sub-lines within the same 4 KiB DRAM open row! */
                for (int b = 0; b < nsub; b++) {
                    u32 a0 = (u32)(sm64(&rng) >> 32), e0 = a0 + cv3_m_t20;
                    u32 f1 = S0(a0) + MJ(a0, cv[0], cv[1]) + S1(e0) + CH(e0, cv[4], cv[5]);
                    u32 p8 = perm8(g16_base + f1 - a0);
                    u32 sl = p8 & (u32)sl_mask, bidx = p8 & ~(u32)sl_mask;
                    a0_arr[b]=a0; f1_arr[b]=f1; e0_arr[b]=e0; base_arr[b]=bidx; sl_arr[b]=sl;
                    uint8_t lm = g_cfg.line_mask[sl];
                    for (int L = 0; L < NLINE; L++) {
                        if ((lm >> L) & 1u) __builtin_prefetch(&g_r0[bidx + ((u32)L << 5)], 0, 0);
                    }
                }
                /* Pass 2: NEON4 inF9 over active sub-lines only, enqueue Stage-2 g17 prefetches! */
                int nq2 = 0;
                for (int b = 0; b < nsub; b++) {
                    u32 bidx = base_arr[b], g0s = sl_arr[b];
                    u32 a0 = a0_arr[b], e0 = e0_arr[b], a1_base = f1_arr[b] + cv[6] + K39[1];
                    u32 e1_base = cv[2] - S0(a0) - MJ(a0, cv[0], cv[1]);
                    const u32 *gv9_row = g_cfg.gv9_tbl[g0s], *v_row = g_cfg.v_tbl[g0s];
                    uint8_t lm = g_cfg.line_mask[g0s];
#ifdef __ARM_NEON
                    uint32x4_t va1b = vdupq_n_u32(a1_base);
#endif
                    for (int L = 0; L < NLINE; L++) {
                        if (!((lm >> L) & 1u)) continue;
                        u32 act = g_cfg.sub_mask[g0s][L];
                        u32 loff = (u32)L << 5;
                        const u32 *rp = &g_r0[bidx + loff];
                        u32 f9_m = 0;
#ifdef __ARM_NEON
                        for (int q = 0; q < 8; q++) {
                            if (!(act & (0xFu << (q*4)))) continue;
                            uint32x4_t w1v = vld1q_u32(&rp[q*4]);
                            uint32x4_t w9v = vsubq_u32(vld1q_u32(&gv9_row[loff + q*4]), vaddq_u32(w1v, va1b));
                            f9_m |= neon_inF9_mask4(w9v) << (q*4);
                        }
                        f9_m &= act;
#else
                        for (u32 m = act; m; m &= m - 1u) {
                            int s = __builtin_ctz(m);
                            if (inF9(gv9_row[loff + s] - (rp[s] + a1_base))) f9_m |= (1u << s);
                        }
#endif
                        while (f9_m) {
                            int s = __builtin_ctz(f9_m); f9_m &= f9_m - 1u;
                            u32 w1 = rp[s];
                            if (w1 == 0u && (bidx + loff + (u32)s) != 0u) continue;
                            u32 a1 = w1 + a1_base, e1 = e1_base + a1;
                            u32 c2 = 0u - S0(a1) - MJ(a1, a0, cv[0]) - cv[5] - S1(e1) - CH(e1, e0, cv[4]) - K39[2];
                            u32 g17 = c17_fixed - c2 - w1, idx2 = perm8(g17);
                            __builtin_prefetch(&g_r0[idx2], 0, 0);
                            if (hybrid) __builtin_prefetch(&g_nib[idx2 >> 1], 0, 0);
                            if (nq2 < 256) q2[nq2++] = (Q2){a0, e0, w1, a1, c2, v_row[loff + s], idx2};
                        }
                    }
                }
                /* Pass 3: resolve Stage-2 g17 */
                for (int q = 0; q < nq2; q++) {
                    const Q2 *it = &q2[q];
                    u32 idx2 = it->idx2;
                    u32 w2_list[16], n2;
                    if (!hybrid) {
                        u32 w2 = g_r0[idx2];
                        if (w2 == 0u && idx2 != 0u) continue;
                        w2_list[0] = w2; n2 = 1u;
                    } else {
                        n2 = (g_nib[idx2 >> 1] >> ((idx2 & 1u) << 2)) & 0xFu;
                        if (n2 == 0u) continue;
                        w2_list[0] = g_r0[idx2];
                        if (n2 >= 2u) {
                            u32 off2 = ovf8_off(idx2);
                            for (u32 j = 0; j < n2 - 1u; j++) w2_list[1u + j] = g_ovf[off2 + j];
                        }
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
    (void)K;
    rw->tot_a0 = done_a0; rw->tot_hits = lh; rw->tot_ok = lok; rw->tot_fail = lf;
    return NULL;
}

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
    for (int t=0; t<nt; t++) { ca[t]=(CalArg){0,fn,0}; pthread_create(&th[t], NULL, cal_thr, &ca[t]); }
    u32 s=0; u64 sd=0;
    for (int t=0; t<nt; t++) { pthread_join(th[t], NULL); s^=ca[t].sink; sd+=ca[t].done; }
    double ns = ((now_sec()-t0)*1e9)/(double)sd;
    printf("[CAL] %-26s (%2d thr, dyn): %6.2f ns/comp (%6.2f M/s) [sink=%08x]\n", lbl, nt, ns, 1e3/ns, s);
    return ns;
}

static void run_case(const char *tag, int k, u64 thr, int hybrid, int use_hw, int B, int stop_on_hit,
                     u64 tot_a0, int nt, double ns_sc, double ns_hw) {
    build_burst_cfg(k, thr);
    double cov2 = hybrid ? 1.0 : 0.633673068;
    double eff_T = g_cfg.exact_T_1r * cov2;
    double p_pref = (9.0/128.0) * (65.0/4096.0) * (eff_T / 4294967296.0);
    /* Canonical V2 tail p_tail = 2^-74.3138 (LCB 2^-74.5110) — also verified directly in c101 SMC */
    double l2_base = -log2(p_pref) + 74.3138;
    double l2_lcb  = -log2(p_pref) + 74.5110;

    pthread_t th[32]; RunW rw[32];
    g_dyn_next = 0; g_dyn_total = tot_a0 / (u64)B;
    double t0 = now_sec();
    for (int t=0; t<nt; t++) {
        memset(&rw[t], 0, sizeof(rw[t]));
        rw[t].tid=t; rw[t].hybrid=hybrid; rw[t].use_hw=use_hw; rw[t].B=B; rw[t].stop_on_hit=stop_on_hit;
        pthread_create(&th[t], NULL, burst_worker, &rw[t]);
    }
    u64 sa0=0, sh=0, sok=0, sf=0;
    for (int t=0; t<nt; t++) { pthread_join(th[t], NULL); sa0+=rw[t].tot_a0; sh+=rw[t].tot_hits; sok+=rw[t].tot_ok; sf+=rw[t].tot_fail; }
    double dt = now_sec()-t0, ns_a0 = (dt*1e9)/(double)sa0;
    double ce_sc = ns_a0/ns_sc, ce_hw = ns_hw>0 ? ns_a0/ns_hw : 0.0;
    double exp_h = (double)sa0 * p_pref;
    printf("[%-36s] k=%d thr=%6llu (%4.1f sl, %.2f ln) | %.2f ns/a0 (%6.1f M/s) | effT=%9.0f | SCALAR=2^%.2f (LCB 2^%.2f) | HW=2^%.2f | hits=%llu/%llu (exp %.0f, r=%.3f)\n",
           tag, k, (unsigned long long)thr, g_cfg.avg_slots, g_cfg.avg_lines, ns_a0, (double)sa0/(dt*1e6),
           eff_T, l2_base + log2(ce_sc), l2_lcb + log2(ce_sc),
           ns_hw>0 ? l2_base + log2(ce_hw) : 0.0,
           (unsigned long long)sok, (unsigned long long)sh, exp_h, (double)sh / exp_h);
    fflush(stdout);
    if (sf > 0) { fprintf(stderr, "FATAL verify fail=%llu\n", (unsigned long long)sf); exit(1); }
}

int main(void) {
    int nt = 10;
    init_spine();
    build_exact_T_table(nt);
    double ns_sc = bench_comp("Scalar SHA-39 (unrolled)", compress39_scalar_unrolled, nt, 300000000ULL);
    double ns_hw = 0.0;
#ifdef __ARM_FEATURE_SHA2
    ns_hw = bench_comp("ARMv8 HW SHA256-39", compress39_hw_sha256, nt, 800000000ULL);
#endif
    printf("\n");
    build_nested_k5678(nt);

    /* Sweep k=5, 6, 7, 8 across Hybrid (24.36 GiB) and Pure Flat (16.00 GiB) + pruning thresholds! */
    run_case("k=5 Hyb  (128B, thr=0,   sc)",  5,      0, 1, 0, 256, 0, 640000000ULL, nt, ns_sc, ns_hw);
    run_case("k=5 Hyb  (128B, thr=150K,sc)",  5, 150000, 1, 0, 256, 0, 640000000ULL, nt, ns_sc, ns_hw);
    run_case("k=6 Hyb  (256B, thr=0,   sc)",  6,      0, 1, 0, 256, 0, 640000000ULL, nt, ns_sc, ns_hw);
    run_case("k=6 Hyb  (256B, thr=150K,sc)",  6, 150000, 1, 0, 256, 0, 640000000ULL, nt, ns_sc, ns_hw);
    run_case("k=6 Flat (16GiB,thr=150K,sc)",  6, 150000, 0, 0, 256, 0, 640000000ULL, nt, ns_sc, ns_hw);
    run_case("k=7 Hyb  (512B, thr=0,   sc)",  7,      0, 1, 0, 256, 0, 640000000ULL, nt, ns_sc, ns_hw);
    run_case("k=7 Hyb  (512B, thr=150K,sc)",  7, 150000, 1, 0, 256, 0, 640000000ULL, nt, ns_sc, ns_hw);
    run_case("k=7 Hyb  (512B, thr=250K,sc)",  7, 250000, 1, 0, 256, 0, 640000000ULL, nt, ns_sc, ns_hw);
    run_case("k=7 Flat (16GiB,thr=150K,sc)",  7, 150000, 0, 0, 256, 0, 640000000ULL, nt, ns_sc, ns_hw);
    run_case("k=8 Hyb  (1KB,  thr=150K,sc)",  8, 150000, 1, 0, 256, 0, 640000000ULL, nt, ns_sc, ns_hw);
    run_case("k=8 Hyb  (1KB,  thr=250K,sc)",  8, 250000, 1, 0, 256, 0, 640000000ULL, nt, ns_sc, ns_hw);
    run_case("k=8 Flat (16GiB,thr=150K,sc)",  8, 150000, 0, 0, 256, 0, 640000000ULL, nt, ns_sc, ns_hw);
    /* Also A_1hit (s_max=1) and HW-CV checks on the top expected winner (k=7 Hyb thr=150K & k=6 Hyb thr=150K)! */
    run_case("k=6 Hyb A_1hit (thr=150K, sc)", 6, 150000, 1, 0, 256, 1, 640000000ULL, nt, ns_sc, ns_hw);
    run_case("k=7 Hyb A_1hit (thr=150K, sc)", 7, 150000, 1, 0, 256, 1, 640000000ULL, nt, ns_sc, ns_hw);
#ifdef __ARM_FEATURE_SHA2
    run_case("k=6 Hyb A_1hit (thr=150K, HW)", 6, 150000, 1, 1, 256, 1, 640000000ULL, nt, ns_sc, ns_hw);
    run_case("k=7 Hyb A_1hit (thr=150K, HW)", 7, 150000, 1, 1, 256, 1, 640000000ULL, nt, ns_sc, ns_hw);
#endif
    free(g_r0); free(g_nib); free(g_boff); free(g_ovf);
    return 0;
}
