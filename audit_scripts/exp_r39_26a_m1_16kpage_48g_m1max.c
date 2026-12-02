/*
 * exp_r39_26a_m1_16kpage_48g_m1max.c — Monster #1 (E12=0x95dfb2a8, 99.94% in Q1+Q2)
 * 48.014 GiB 16-KiB-PAGE SPARSE ACTIVE-LINE ENGINE ON 10-CORE APPLE M1 MAX:
 *   - STAGE 1: 32.014 GiB Perm16-Full [19,22,28,14] + Page-Local [17,20,5,23,9,29] (100% root retention!)
 *     All k=4..10 hypercube slots sit inside ONE 16 KiB VM page (ZERO extra hardware page walks!),
 *     prefetching ONLY active 128B Perm16Blk lines and testing active NEON4 lanes + SWAR overflow!
 *   - STAGE 2: 16.000 GiB SelfTag 16-Way Flat [3,29,30,31] (90.4769% retention, zero spill, 4 NEON loads!)
 *   - Full 4-wide NEON4 a_0 setup + NEON4 perm_ordc + fail-closed standard-IV verification (fail=0).
 *
 * Build & Run (M1 Max):
 *   clang -O3 -mcpu=apple-m1 -march=armv8.2-a+sha2 -pthread -Wall -Wextra -Werror \
 *         audit_scripts/exp_r39_26a_m1_16kpage_48g_m1max.c -lm -o /tmp/r39_26a && /tmp/r39_26a
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#include <arm_neon.h>

typedef uint32_t u32;
typedef uint64_t u64;
typedef uint8_t  u8;
typedef uint16_t u16;

static const u32 K39[39] = {
 0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
 0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
 0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
 0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
 0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu
};
static const u32 IV256[8] = {
 0x6a09e667u,0xbb67ae85u,0x3c6ef372u,0xa54ff53au,0x510e527fu,0x9b05688cu,0x1f83d9abu,0x5be0cd19u
};
static const u32 DL16[16] = {0,0,0,0,0,0,0,0, 0x40000000u,0xf7801000u,0xc0000000u,0x0601dcd4u,0xffefe800u,0,0,0};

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
static inline int inF10(u32 w) { return (s0(w + 0xc0000000u) - s0(w)) == 0x087ff000u; }

#define NEON_ROR(x, n) vorrq_u32(vshrq_n_u32((x), (n)), vshlq_n_u32((x), 32 - (n)))
static inline uint32x4_t neon_S0(uint32x4_t x) { return veorq_u32(veorq_u32(NEON_ROR(x, 2), NEON_ROR(x, 13)), NEON_ROR(x, 22)); }
static inline uint32x4_t neon_S1(uint32x4_t x) { return veorq_u32(veorq_u32(NEON_ROR(x, 6), NEON_ROR(x, 11)), NEON_ROR(x, 25)); }
static inline uint32x4_t neon_s0(uint32x4_t x) { return veorq_u32(veorq_u32(NEON_ROR(x, 7), NEON_ROR(x, 18)), vshrq_n_u32(x, 3)); }
static inline uint32x4_t neon_CH(uint32x4_t e, uint32x4_t f, uint32x4_t g) { return vbslq_u32(e, f, g); }
static inline uint32x4_t neon_MJ(uint32x4_t a, uint32x4_t b, uint32x4_t c) { return vbslq_u32(veorq_u32(a, b), c, a); }

static inline u32 neon_inF9_mask4(uint32x4_t w) {
    uint32x4_t d = vsubq_u32(neon_s0(vaddq_u32(w, vdupq_n_u32(0xf7801000u))), neon_s0(w));
    uint32x4_t eq = vceqq_u32(d, vdupq_n_u32(0x03010000u));
    static const uint32_t bits[4] = {1u, 2u, 4u, 8u};
    return vaddvq_u32(vandq_u32(eq, vld1q_u32(bits)));
}
static inline u32 neon_inF10_mask4(uint32x4_t w) {
    uint32x4_t d = vsubq_u32(neon_s0(vaddq_u32(w, vdupq_n_u32(0xc0000000u))), neon_s0(w));
    uint32x4_t eq = vceqq_u32(d, vdupq_n_u32(0x087ff000u));
    static const uint32_t bits[4] = {1u, 2u, 4u, 8u};
    return vaddvq_u32(vandq_u32(eq, vld1q_u32(bits)));
}

/* ==================== 10-bit Bijection: [19,22,28,14, 17,20,5,23,9,29] ==================== */
static inline u32 perm_ordc(u32 g) {
    u32 lo = ((g >> 19) & 1u) | (((g >> 22) & 1u) << 1) | (((g >> 28) & 1u) << 2) | (((g >> 14) & 1u) << 3)
           | (((g >> 17) & 1u) << 4) | (((g >> 20) & 1u) << 5) | (((g >>  5) & 1u) << 6) | (((g >> 23) & 1u) << 7)
           | (((g >>  9) & 1u) << 8) | (((g >> 29) & 1u) << 9);
    u32 top = (g & 0x1Fu) | (((g >> 6) & 7u) << 5) | (((g >> 10) & 0xFu) << 8) | (((g >> 15) & 3u) << 12)
            | (((g >> 18) & 1u) << 14) | (((g >> 21) & 1u) << 15) | (((g >> 24) & 0xFu) << 16) | ((g >> 30) << 20);
    return (top << 10) | lo;
}
static inline u32 unperm_ordc(u32 p) {
    u32 lo = p & 0x3FFu, t = p >> 10;
    return (t & 0x1Fu) | (((lo >> 6) & 1u) << 5) | (((t >> 5) & 7u) << 6) | (((lo >> 8) & 1u) << 9)
         | (((t >> 8) & 0xFu) << 10) | (((lo >> 3) & 1u) << 14) | (((t >> 12) & 3u) << 15)
         | (((lo >> 4) & 1u) << 17) | (((t >> 14) & 1u) << 18) | ((lo & 1u) << 19) | (((lo >> 5) & 1u) << 20)
         | (((t >> 15) & 1u) << 21) | (((lo >> 1) & 1u) << 22) | (((lo >> 7) & 1u) << 23)
         | (((t >> 16) & 0xFu) << 24) | (((lo >> 2) & 1u) << 28) | (((lo >> 9) & 1u) << 29) | ((t >> 20) << 30);
}
static inline u32 pat_ordc(u32 s) {
    return ((s & 1u) << 19) | (((s >> 1) & 1u) << 22) | (((s >> 2) & 1u) << 28) | (((s >> 3) & 1u) << 14)
         | (((s >> 4) & 1u) << 17) | (((s >> 5) & 1u) << 20) | (((s >> 6) & 1u) <<  5) | (((s >> 7) & 1u) << 23)
         | (((s >> 8) & 1u) <<  9) | (((s >> 9) & 1u) << 29);
}
static inline uint32x4_t neon_perm_ordc(uint32x4_t g) {
    uint32x4_t lo = vandq_u32(vshrq_n_u32(g, 19), vdupq_n_u32(1u));
    lo = vorrq_u32(lo, vshlq_n_u32(vandq_u32(vshrq_n_u32(g, 22), vdupq_n_u32(1u)), 1));
    lo = vorrq_u32(lo, vshlq_n_u32(vandq_u32(vshrq_n_u32(g, 28), vdupq_n_u32(1u)), 2));
    lo = vorrq_u32(lo, vshlq_n_u32(vandq_u32(vshrq_n_u32(g, 14), vdupq_n_u32(1u)), 3));
    lo = vorrq_u32(lo, vshlq_n_u32(vandq_u32(vshrq_n_u32(g, 17), vdupq_n_u32(1u)), 4));
    lo = vorrq_u32(lo, vshlq_n_u32(vandq_u32(vshrq_n_u32(g, 20), vdupq_n_u32(1u)), 5));
    lo = vorrq_u32(lo, vshlq_n_u32(vandq_u32(vshrq_n_u32(g,  5), vdupq_n_u32(1u)), 6));
    lo = vorrq_u32(lo, vshlq_n_u32(vandq_u32(vshrq_n_u32(g, 23), vdupq_n_u32(1u)), 7));
    lo = vorrq_u32(lo, vshlq_n_u32(vandq_u32(vshrq_n_u32(g,  9), vdupq_n_u32(1u)), 8));
    lo = vorrq_u32(lo, vshlq_n_u32(vandq_u32(vshrq_n_u32(g, 29), vdupq_n_u32(1u)), 9));

    uint32x4_t top = vandq_u32(g, vdupq_n_u32(0x1Fu));
    top = vorrq_u32(top, vshlq_n_u32(vandq_u32(vshrq_n_u32(g,  6), vdupq_n_u32(7u)),   5));
    top = vorrq_u32(top, vshlq_n_u32(vandq_u32(vshrq_n_u32(g, 10), vdupq_n_u32(0xFu)), 8));
    top = vorrq_u32(top, vshlq_n_u32(vandq_u32(vshrq_n_u32(g, 15), vdupq_n_u32(3u)),  12));
    top = vorrq_u32(top, vshlq_n_u32(vandq_u32(vshrq_n_u32(g, 18), vdupq_n_u32(1u)),  14));
    top = vorrq_u32(top, vshlq_n_u32(vandq_u32(vshrq_n_u32(g, 21), vdupq_n_u32(1u)),  15));
    top = vorrq_u32(top, vshlq_n_u32(vandq_u32(vshrq_n_u32(g, 24), vdupq_n_u32(0xFu)),16));
    top = vorrq_u32(top, vshlq_n_u32(vshrq_n_u32(g, 30), 20));
    return vorrq_u32(vshlq_n_u32(top, 10), lo);
}

static inline u32 slot_s2(u32 g) { return ((g >> 3) & 1u) | ((g >> 29) << 1); }
static inline u32 blk_s2(u32 g)  { return (g & 7u) | (((g >> 4) & 0x01FFFFFFu) << 3); }
static inline u32 idx_s2(u32 g)  { return (blk_s2(g) << 4) | slot_s2(g); }

static double now_sec(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (double)ts.tv_sec + 1e-9*(double)ts.tv_nsec; }
static inline u64 sm64(u64 *s) { u64 z=(*s+=0x9e3779b97f4a7c15ULL); z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31); }

#define SHA_R(a,b,c,d,e,f,g,h,w,k) do { \
    u32 _t1 = (h) + S1(e) + CH(e,f,g) + (k) + (w); \
    u32 _t2 = S0(a) + MJ(a,b,c); \
    (d) += _t1; (h) = _t1 + _t2; \
} while (0)
#define W_UP(i) (W[(i)&15] = s1(W[((i)-2)&15]) + W[((i)-7)&15] + s0(W[((i)-15)&15]) + W[(i)&15])

static void sha256_r39_scalar(const u32 iv[8], const u32 msg[16], u32 out[8]) {
    u32 W[16]; memcpy(W, msg, 64);
    u32 a=iv[0],b=iv[1],c=iv[2],d=iv[3],e=iv[4],f=iv[5],g=iv[6],h=iv[7];
    SHA_R(a,b,c,d,e,f,g,h,W[0],K39[0]);   SHA_R(h,a,b,c,d,e,f,g,W[1],K39[1]);
    SHA_R(g,h,a,b,c,d,e,f,W[2],K39[2]);   SHA_R(f,g,h,a,b,c,d,e,W[3],K39[3]);
    SHA_R(e,f,g,h,a,b,c,d,W[4],K39[4]);   SHA_R(d,e,f,g,h,a,b,c,W[5],K39[5]);
    SHA_R(c,d,e,f,g,h,a,b,W[6],K39[6]);   SHA_R(b,c,d,e,f,g,h,a,W[7],K39[7]);
    SHA_R(a,b,c,d,e,f,g,h,W[8],K39[8]);   SHA_R(h,a,b,c,d,e,f,g,W[9],K39[9]);
    SHA_R(g,h,a,b,c,d,e,f,W[10],K39[10]); SHA_R(f,g,h,a,b,c,d,e,W[11],K39[11]);
    SHA_R(e,f,g,h,a,b,c,d,W[12],K39[12]); SHA_R(d,e,f,g,h,a,b,c,W[13],K39[13]);
    SHA_R(c,d,e,f,g,h,a,b,W[14],K39[14]); SHA_R(b,c,d,e,f,g,h,a,W[15],K39[15]);
    SHA_R(a,b,c,d,e,f,g,h,W_UP(16),K39[16]); SHA_R(h,a,b,c,d,e,f,g,W_UP(17),K39[17]);
    SHA_R(g,h,a,b,c,d,e,f,W_UP(18),K39[18]); SHA_R(f,g,h,a,b,c,d,e,W_UP(19),K39[19]);
    SHA_R(e,f,g,h,a,b,c,d,W_UP(20),K39[20]); SHA_R(d,e,f,g,h,a,b,c,W_UP(21),K39[21]);
    SHA_R(c,d,e,f,g,h,a,b,W_UP(22),K39[22]); SHA_R(b,c,d,e,f,g,h,a,W_UP(23),K39[23]);
    SHA_R(a,b,c,d,e,f,g,h,W_UP(24),K39[24]); SHA_R(h,a,b,c,d,e,f,g,W_UP(25),K39[25]);
    SHA_R(g,h,a,b,c,d,e,f,W_UP(26),K39[26]); SHA_R(f,g,h,a,b,c,d,e,W_UP(27),K39[27]);
    SHA_R(e,f,g,h,a,b,c,d,W_UP(28),K39[28]); SHA_R(d,e,f,g,h,a,b,c,W_UP(29),K39[29]);
    SHA_R(c,d,e,f,g,h,a,b,W_UP(30),K39[30]); SHA_R(b,c,d,e,f,g,h,a,W_UP(31),K39[31]);
    SHA_R(a,b,c,d,e,f,g,h,W_UP(32),K39[32]); SHA_R(h,a,b,c,d,e,f,g,W_UP(33),K39[33]);
    SHA_R(g,h,a,b,c,d,e,f,W_UP(34),K39[34]); SHA_R(f,g,h,a,b,c,d,e,W_UP(35),K39[35]);
    SHA_R(e,f,g,h,a,b,c,d,W_UP(36),K39[36]); SHA_R(d,e,f,g,h,a,b,c,W_UP(37),K39[37]);
    SHA_R(c,d,e,f,g,h,a,b,W_UP(38),K39[38]);
    out[0]=iv[0]+b; out[1]=iv[1]+c; out[2]=iv[2]+d; out[3]=iv[3]+e;
    out[4]=iv[4]+f; out[5]=iv[5]+g; out[6]=iv[6]+h; out[7]=iv[7]+a;
}

static inline void sha256_r39_hw(const u32 iv[8], const u32 msg[16], u32 out[8]) {
    uint32x4_t s_a = vld1q_u32(iv), s_b = vld1q_u32(iv + 4);
    uint32x4_t m0 = vld1q_u32(msg), m1 = vld1q_u32(msg+4), m2 = vld1q_u32(msg+8), m3 = vld1q_u32(msg+12);
    uint32x4_t t, s_tmp;
#define HW4(v, off) do { t=vaddq_u32((v),vld1q_u32(K39+(off))); s_tmp=s_a; s_a=vsha256hq_u32(s_a,s_b,t); s_b=vsha256h2q_u32(s_b,s_tmp,t); } while (0)
#define MSG4(a,b,c,d) do { (a)=vsha256su1q_u32(vsha256su0q_u32((a),(b)),(c),(d)); } while (0)
    HW4(m0, 0);  MSG4(m0,m1,m2,m3); HW4(m1, 4);  MSG4(m1,m2,m3,m0);
    HW4(m2, 8);  MSG4(m2,m3,m0,m1); HW4(m3, 12); MSG4(m3,m0,m1,m2);
    HW4(m0, 16); MSG4(m0,m1,m2,m3); HW4(m1, 20); MSG4(m1,m2,m3,m0);
    HW4(m2, 24); MSG4(m2,m3,m0,m1); HW4(m3, 28); MSG4(m3,m0,m1,m2);
    HW4(m0, 32); MSG4(m0,m1,m2,m3);
    u32 st[8], w36[4]; vst1q_u32(st, s_a); vst1q_u32(st+4, s_b); vst1q_u32(w36, m1);
    u32 a=st[0],b=st[1],c=st[2],d=st[3],e=st[4],f=st[5],g=st[6],h=st[7];
    SHA_R(a,b,c,d,e,f,g,h,w36[0],K39[36]); SHA_R(h,a,b,c,d,e,f,g,w36[1],K39[37]); SHA_R(g,h,a,b,c,d,e,f,w36[2],K39[38]);
    out[0]=iv[0]+f; out[1]=iv[1]+g; out[2]=iv[2]+h; out[3]=iv[3]+a;
    out[4]=iv[4]+b; out[5]=iv[5]+c; out[6]=iv[6]+d; out[7]=iv[7]+e;
}

/* ==================== Tables: S1 32.014 GiB (Perm16-Full) + S2 16.000 GiB (16-Way Flat) ==================== */
#define EMPTY_U32 0xFFFFFFFFu
#define NBLK16    (1ULL << 28)

typedef struct { u32 r0[16]; u8 nib[8]; u32 spill_off; u32 ovf[13]; } __attribute__((aligned(128))) Perm16Blk;

static Perm16Blk *g_s1_blk = NULL;
static u32 *g_s1_spill = NULL;
static u64 g_s1_nspill = 0;
static u32 *g_s2_r0 = NULL;

typedef struct { int tid, nt; u64 kept; } BArg;
static u64 g_spill_tot[16];

static void *s1_pass1(void *arg) {
    BArg *a = (BArg *)arg;
    u64 lo = ((u64)a->tid * (1ULL << 32)) / (u64)a->nt, hi = ((u64)(a->tid + 1) * (1ULL << 32)) / (u64)a->nt;
    Perm16Blk *blks = g_s1_blk;
    for (u64 u = lo; u < hi; u++) {
        if ((u32)u == EMPTY_U32) continue;
        u32 idx = perm_ordc(Q0((u32)u));
        __atomic_fetch_add(&blks[idx >> 4].r0[idx & 15u], 1u, __ATOMIC_RELAXED);
    }
    return NULL;
}
static void *s1_pass2(void *arg) {
    BArg *a = (BArg *)arg;
    u64 lo = ((u64)a->tid * NBLK16) / (u64)a->nt, hi = ((u64)(a->tid + 1) * NBLK16) / (u64)a->nt;
    Perm16Blk *blks = g_s1_blk; u64 sp = 0;
    for (u64 b = lo; b < hi; b++) {
        Perm16Blk *p = &blks[b]; u32 tot_e = 0;
        for (int s = 0; s < 16; s += 2) {
            u8 e0 = p->r0[s] > 1u ? (u8)(p->r0[s] - 1u) : 0;
            u8 e1 = p->r0[s+1] > 1u ? (u8)(p->r0[s+1] - 1u) : 0;
            p->r0[s] = EMPTY_U32; p->r0[s+1] = EMPTY_U32;
            p->nib[s >> 1] = (u8)(e0 | (e1 << 4));
            tot_e += e0 + e1;
        }
        for (int j = 0; j < 13; j++) p->ovf[j] = EMPTY_U32;
        if (tot_e > 13u) { p->spill_off = (u32)sp; sp += (tot_e - 13u); } else p->spill_off = 0u;
    }
    g_spill_tot[a->tid] = sp; return NULL;
}
static void *s1_pass2b(void *arg) {
    BArg *a = (BArg *)arg;
    u64 lo = ((u64)a->tid * NBLK16) / (u64)a->nt, hi = ((u64)(a->tid + 1) * NBLK16) / (u64)a->nt;
    u32 add = 0; for (int t = 0; t < a->tid; t++) add += (u32)g_spill_tot[t];
    if (!add) return NULL;
    Perm16Blk *blks = g_s1_blk;
    for (u64 b = lo; b < hi; b++) {
        u32 tot_e = 0; for (int i = 0; i < 8; i++) tot_e += (blks[b].nib[i] & 0xFu) + (blks[b].nib[i] >> 4);
        if (tot_e > 13u) blks[b].spill_off += add;
    }
    return NULL;
}
static void *s1_pass3(void *arg) {
    BArg *a = (BArg *)arg;
    u64 lo = ((u64)a->tid * (1ULL << 32)) / (u64)a->nt, hi = ((u64)(a->tid + 1) * (1ULL << 32)) / (u64)a->nt;
    Perm16Blk *blks = g_s1_blk; u32 *spill = g_s1_spill;
    for (u64 u = lo; u < hi; u++) {
        if ((u32)u == EMPTY_U32) continue;
        u32 idx = perm_ordc(Q0((u32)u)), b = idx >> 4, s = idx & 15u;
        Perm16Blk *p = &blks[b]; u32 exp = EMPTY_U32;
        if (__atomic_compare_exchange_n(&p->r0[s], &exp, (u32)u, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) continue;
        u32 off = 0; for (u32 j = 0; j < s; j++) { u8 nb = p->nib[j>>1]; off += (j&1u)?(nb>>4):(nb&0xFu); }
        u8 nb = p->nib[s>>1]; u32 ec = (s&1u)?(nb>>4):(nb&0xFu);
        for (u32 k = 0; k < ec; k++) {
            u32 oi = off + k, oe = EMPTY_U32;
            u32 *dst = (oi < 13u) ? &p->ovf[oi] : &spill[p->spill_off + (oi - 13u)];
            if (__atomic_compare_exchange_n(dst, &oe, (u32)u, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) break;
        }
    }
    return NULL;
}

static void *s2_pass1(void *arg) {
    BArg *a = (BArg *)arg;
    u64 lo = ((u64)a->tid * (1ULL << 32)) / (u64)a->nt, hi = ((u64)(a->tid + 1) * (1ULL << 32)) / (u64)a->nt;
    u32 *r0 = g_s2_r0; u64 kept = 0;
    for (u64 u = lo; u < hi; u++) {
        if ((u32)u == EMPTY_U32) continue;
        u32 idx = idx_s2(Q0((u32)u)), exp = EMPTY_U32;
        if (__atomic_compare_exchange_n(&r0[idx], &exp, (u32)u, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) kept++;
    }
    a->kept = kept; return NULL;
}
static void *s2_pass2_16(void *arg) {
    BArg *a = (BArg *)arg;
    u64 lo = ((u64)a->tid * (1ULL << 32)) / (u64)a->nt, hi = ((u64)(a->tid + 1) * (1ULL << 32)) / (u64)a->nt;
    u32 *r0 = g_s2_r0; u64 kept = 0;
    for (u64 u = lo; u < hi; u++) {
        if ((u32)u == EMPTY_U32) continue;
        u32 idx = idx_s2(Q0((u32)u));
        if (r0[idx] == (u32)u) continue;
        u32 base = idx & ~15u;
        for (u32 d = 1u; d < 16u; d++) {
            u32 dst = base | ((idx + d) & 15u), exp = EMPTY_U32;
            if (__atomic_compare_exchange_n(&r0[dst], &exp, (u32)u, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) { kept++; break; }
        }
    }
    a->kept = kept; return NULL;
}

static inline u32 swar_nib_off(u64 nib64, u32 s) {
    if (!s) return 0u;
    u64 m = nib64 & ((1ULL << (s << 2)) - 1ULL);
    m = (m & 0x0F0F0F0F0F0F0F0FULL) + ((m >> 4) & 0x0F0F0F0F0F0F0F0FULL);
    return (u32)((m * 0x0101010101010101ULL) >> 56);
}

static void self_test_neon(void) {
    u64 rs = 0x202626a0ULL;
    for (int i = 0; i < 100000; i++) {
        u32 a[4], b[4], c[4], out[4];
        for (int j = 0; j < 4; j++) { a[j] = (u32)sm64(&rs); b[j] = (u32)sm64(&rs); c[j] = (u32)sm64(&rs); }
        uint32x4_t va = vld1q_u32(a), vb = vld1q_u32(b), vc = vld1q_u32(c);
        vst1q_u32(out, neon_S0(va)); for (int j=0;j<4;j++) if (out[j] != S0(a[j])) { fprintf(stderr,"NEON S0!\n"); exit(1); }
        vst1q_u32(out, neon_S1(va)); for (int j=0;j<4;j++) if (out[j] != S1(a[j])) { fprintf(stderr,"NEON S1!\n"); exit(1); }
        vst1q_u32(out, neon_CH(va,vb,vc)); for (int j=0;j<4;j++) if (out[j] != CH(a[j],b[j],c[j])) { fprintf(stderr,"NEON CH!\n"); exit(1); }
        vst1q_u32(out, neon_MJ(va,vb,vc)); for (int j=0;j<4;j++) if (out[j] != MJ(a[j],b[j],c[j])) { fprintf(stderr,"NEON MJ!\n"); exit(1); }
        vst1q_u32(out, neon_perm_ordc(va)); for (int j=0;j<4;j++) if (out[j] != perm_ordc(a[j])) { fprintf(stderr,"NEON perm_ordc!\n"); exit(1); }
        for (int j=0;j<4;j++) if (unperm_ordc(perm_ordc(a[j])) != a[j]) { fprintf(stderr,"unperm_ordc!\n"); exit(1); }
        u32 m9 = neon_inF9_mask4(va), e9 = 0, m10 = neon_inF10_mask4(va), e10 = 0;
        for (int j=0;j<4;j++) { if (inF9(a[j])) e9|=(1u<<j); if (inF10(a[j])) e10|=(1u<<j); }
        if (m9 != e9 || m10 != e10) { fprintf(stderr,"NEON F9/F10!\n"); exit(1); }
    }
    printf("[SELF-TEST] 100,000x4 NEON4 S0/S1/CH/MJ/perm_ordc/inF9/inF10 + bijections: PASS!\n");
}

static u64 build_tables(int nt) {
    self_test_neon();
    double t0 = now_sec();
    if (posix_memalign((void **)&g_s1_blk, 128, NBLK16 * sizeof(Perm16Blk)) != 0) { fprintf(stderr, "OOM S1\n"); exit(1); }
    memset(g_s1_blk, 0, NBLK16 * sizeof(Perm16Blk));
    pthread_t th[16]; BArg ba[16];
    for (int t = 0; t < nt; t++) { ba[t] = (BArg){t, nt, 0}; pthread_create(&th[t], NULL, s1_pass1, &ba[t]); }
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
    for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, s1_pass2, &ba[t]);
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
    g_s1_nspill = 0; for (int t = 0; t < nt; t++) g_s1_nspill += g_spill_tot[t];
    for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, s1_pass2b, &ba[t]);
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
    g_s1_spill = (u32 *)malloc((g_s1_nspill + 64) * 4);
    memset(g_s1_spill, 0xFF, (g_s1_nspill + 64) * 4);
    for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, s1_pass3, &ba[t]);
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);

    u64 rs = 0x202626a1ULL;
    for (int i = 0; i < 1000002; i++) {
        u32 u = (i == 0) ? 0u : (i == 1) ? 0xFFFFFFFEu : (u32)sm64(&rs);
        if (u == EMPTY_U32) u = 42u;
        u32 idx = perm_ordc(Q0(u)), b = idx >> 4, s = idx & 15u;
        const Perm16Blk *p = &g_s1_blk[b];
        u64 nib64; memcpy(&nib64, p->nib, 8);
        if (swar_nib_off(nib64, s) != ({u32 o=0; for(u32 j=0;j<s;j++){u8 x=p->nib[j>>1]; o+=(j&1u)?(x>>4):(x&0xFu);} o;})) { fprintf(stderr,"SWAR\n"); exit(1); }
        int ok = (p->r0[s] == u);
        if (!ok) {
            u32 ec = (u32)((nib64 >> (s << 2)) & 0xFu), off = swar_nib_off(nib64, s);
            for (u32 k = 0; k < ec; k++) {
                u32 oi = off + k;
                u32 v = (oi < 13u) ? p->ovf[oi] : g_s1_spill[p->spill_off + (oi - 13u)];
                if (v == u) { ok = 1; break; }
            }
        }
        if (!ok) { fprintf(stderr, "FATAL S1 self-test!\n"); exit(1); }
    }
    printf("[BUILD] S1 Perm16-Full (ordC 100%%)   : %.3f GiB (spill=%llu) in %.2fs | 1M self-test PASS!\n",
           (NBLK16 * 128.0 + g_s1_nspill * 4.0) / 1073741824.0, (unsigned long long)g_s1_nspill, now_sec() - t0);

    t0 = now_sec();
    if (posix_memalign((void **)&g_s2_r0, 128, (1ULL << 34)) != 0) { fprintf(stderr, "OOM S2\n"); exit(1); }
    memset(g_s2_r0, 0xFF, (1ULL << 34));
    for (int t = 0; t < nt; t++) { ba[t] = (BArg){t, nt, 0}; pthread_create(&th[t], NULL, s2_pass1, &ba[t]); }
    u64 k1 = 0; for (int t = 0; t < nt; t++) { pthread_join(th[t], NULL); k1 += ba[t].kept; }
    for (int t = 0; t < nt; t++) { ba[t] = (BArg){t, nt, 0}; pthread_create(&th[t], NULL, s2_pass2_16, &ba[t]); }
    u64 k2 = 0; for (int t = 0; t < nt; t++) { pthread_join(th[t], NULL); k2 += ba[t].kept; }
    u64 kept_s2 = k1 + k2;
    rs = 0x202626a2ULL;
    for (int i = 0; i < 1000002; i++) {
        u32 idx = (i == 0) ? 0u : (i == 1) ? 0xFFFFFFF0u : ((u32)sm64(&rs) & ~15u);
        for (int j = 0; j < 16; j++) {
            u32 w = g_s2_r0[idx + (u32)j];
            if (w != EMPTY_U32 && (idx_s2(Q0(w)) & ~15u) != idx) { fprintf(stderr, "FATAL S2 owner!\n"); exit(1); }
        }
    }
    printf("[BUILD] S2 16-Way Flat [3,29,30,31]   : 16.000 GiB in %.2fs | kept=%llu (%.4f%%) | TOTAL = %.3f GiB\n",
           now_sec() - t0, (unsigned long long)kept_s2, 100.0*(double)kept_s2/4294967296.0,
           (17179869184.0 + NBLK16 * 128.0 + g_s1_nspill * 4.0) / 1073741824.0);
    return kept_s2;
}

/* ==================== Monster #1 Spine & Sparse-Block Plan ==================== */
static u32 Av0[22], Av1[22], Ev0[22], Ev1[22], Wv0[18], Wv1[18], dA_mod[22], dE_mod[22], dW_mod[18], ds0_11;
static u32 M1_A[22], M1_E[22], M1_G9, M1_S1W14, M1_S1W15, M1_W16, M1_W17, M1_G17_Q1, M1_G17_Q2;

typedef struct { u32 e11, a7, c6, g10, w11, rb; } Sib;
typedef struct { u32 g10; u8 top3; int n_sib; Sib sibs[128]; } G10Grp;
static G10Grp g_q1[4], g_q2[4];
static u32 g_q_g10[2][4] __attribute__((aligned(16)));
static u8  g_s2_sl[2][2][8][4];

static int v_is_active_m1(u32 v, const Sib *all, int nall) {
    u32 a8 = M1_A[8], e12 = M1_E[12];
    for (int i = 0; i < nall; i++) {
        u32 a7 = all[i].a7, e11 = all[i].e11, c6 = all[i].c6, rb = all[i].rb; u32 feas = 1u;
        for (int b = 0; b < 32 && feas; b++) {
            int a8b=(a8>>b)&1, a7b=(a7>>b)&1, e12b=(e12>>b)&1, e11b=(e11>>b)&1, c6b=(c6>>b)&1, vb=(v>>b)&1; u32 nf = 0;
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
        if (feas) return 1;
    }
    return 0;
}

typedef struct {
    u8  blk_rel;
    u16 slot_mask;
    u64 nib_mask;
    u8  n_chunks;
    u8  chunk_idx[4];
    u8  lane_mask[4];
    u32 w9_base[16] __attribute__((aligned(16)));
    u32 v_val[16];
} ActBlkPlan;

typedef struct {
    int n_act_blks;
    ActBlkPlan blks[64]; /* up to 64 Perm16Blks for k<=10 */
} SparsePlan;

static SparsePlan *g_plans[7]; /* indexed by k - 4 for k=4..10 */
static const u32 M1_ANC = 0x286df117u;

static void init_m1_spine_and_plans(void) {
    const u32 CV[8] = {0xaa79ff87u,0x65c5bb49u,0xd0a84bfdu,0x90ccc398u,0xfac64fb6u,0x4ff7998au,0xb1af5ec5u,0xaa1ed4d5u};
    const u32 MX[16] = {0x8334d670u,0x3813877eu,0xf19d46d5u,0x77556fc4u,0x902f98c7u,0x0500282cu,0xa4235533u,0x9100e365u,
                        0xa76f5fe2u,0x5eb3226du,0xdd603088u,0x00a467b3u,0xa95af91eu,0xb06304adu,0x43660038u,0xd80d950fu};
    u32 W0[18], W1[18];
    for (int i = 0; i < 16; i++) { W0[i] = MX[i]; W1[i] = MX[i] + DL16[i]; }
    for (int i = 16; i < 18; i++) {
        W0[i] = s1(W0[i-2]) + W0[i-7] + s0(W0[i-15]) + W0[i-16];
        W1[i] = s1(W1[i-2]) + W1[i-7] + s0(W1[i-15]) + W1[i-16];
    }
    for (int j = 0; j < 4; j++) { Av0[3-j] = Av1[3-j] = CV[j]; Ev0[3-j] = Ev1[3-j] = CV[4+j]; }
    for (int r = 0; r < 18; r++) {
        int i = r + 4;
        u32 e0 = Av0[i-4] + Ev0[i-4] + S1(Ev0[i-1]) + CH(Ev0[i-1],Ev0[i-2],Ev0[i-3]) + K39[r] + W0[r];
        Av0[i] = e0 - Av0[i-4] + S0(Av0[i-1]) + MJ(Av0[i-1],Av0[i-2],Av0[i-3]); Ev0[i] = e0;
        u32 e1 = Av1[i-4] + Ev1[i-4] + S1(Ev1[i-1]) + CH(Ev1[i-1],Ev1[i-2],Ev1[i-3]) + K39[r] + W1[r];
        Av1[i] = e1 - Av1[i-4] + S0(Av1[i-1]) + MJ(Av1[i-1],Av1[i-2],Av1[i-3]); Ev1[i] = e1;
        Wv0[r] = W0[r]; Wv1[r] = W1[r]; dW_mod[r] = W1[r] - W0[r];
    }
    for (int i = 0; i < 22; i++) { dA_mod[i] = Av1[i] - Av0[i]; dE_mod[i] = Ev1[i] - Ev0[i]; }
    ds0_11 = s0(Wv1[11]) - s0(Wv0[11]);

    for (int i = 14; i < 22; i++) M1_A[i] = Av0[i];
    for (int i = 18; i < 22; i++) M1_E[i] = Ev0[i];
    M1_E[17]=0xa87dbd19u; M1_E[16]=0xbc4a3994u; M1_E[15]=0xff00d825u;
    M1_E[14]=0x1e3b4ffdu; M1_E[13]=0x2c210e77u; M1_E[12]=0x95dfb2a8u;
    for (int k = 17; k >= 12; k--) M1_A[k-4] = M1_E[k] - M1_A[k] + S0(M1_A[k-1]) + MJ(M1_A[k-1], M1_A[k-2], M1_A[k-3]);
    u32 Wc[18];
    for (int r = 12; r <= 17; r++) { int i = r + 4; Wc[r] = M1_E[i] - M1_A[i-4] - M1_E[i-4] - S1(M1_E[i-1]) - CH(M1_E[i-1], M1_E[i-2], M1_E[i-3]) - K39[r]; }
    M1_W16 = Wv0[16]; M1_W17 = Wv0[17]; M1_S1W14 = s1(Wc[14]); M1_S1W15 = s1(Wc[15]);
    M1_G9 = M1_E[13] - 2u*M1_A[9] + S0(M1_A[8]) - S1(M1_E[12]) - K39[9];
    M1_G17_Q1 = M1_W17 - M1_S1W15 - 0x057acc2bu; M1_G17_Q2 = M1_W17 - M1_S1W15 - 0x057acc33u;

    u32 e13 = M1_E[13], e13_1 = e13 + dE_mod[13], e14 = M1_E[14], e14_1 = e14 + dE_mod[14];
    u32 e12 = M1_E[12], e12_1 = e12 + 0x40000000u;
    u32 req_dCH10 = ((e14_1 - S1(e13_1)) - (e14 - S1(e13))) - dW_mod[10];
    u32 w11_base = M1_E[15] - M1_A[11] - S1(e14) - CH(e14, e13, e12) - K39[11];
    u32 a7_base = S0(M1_A[10]) + MJ(M1_A[10], M1_A[9], M1_A[8]) - M1_A[11];
    u32 a10_m_s0a9 = M1_A[10] - S0(M1_A[9]), g10_base = e14 - M1_A[10] - S1(e13) - K39[10];

    Sib all[1024]; int nall = 0, nq1 = 0, nq2 = 0;
    memset(g_q1, 0, sizeof(g_q1)); memset(g_q2, 0, sizeof(g_q2));
    for (u64 w = 0; w < (1ULL << 32); w++) {
        u32 w11 = (u32)w; if ((s0(w11 + dW_mod[11]) - s0(w11)) != ds0_11) continue;
        u32 e11 = w11_base - w11; if ((CH(e13_1, e12_1, e11) - CH(e13, e12, e11)) != req_dCH10) continue;
        u32 a7 = e11 + a7_base, c6 = a10_m_s0a9 - MJ(M1_A[9], M1_A[8], a7);
        u32 g10 = g10_base - c6 - CH(e13, e12, e11); u32 lo = g10 & 0x0FFFFFFFu;
        if (lo != 0x057acc2bu && lo != 0x057acc33u) continue;
        Sib s = {e11, a7, c6, g10, w11, (e11 >> 30) & 1u}; all[nall++] = s;
        G10Grp *arr = (lo == 0x057acc2bu) ? g_q1 : g_q2; int *cnt = (lo == 0x057acc2bu) ? &nq1 : &nq2;
        int f = -1; for (int j = 0; j < *cnt; j++) if (arr[j].g10 == g10) { f = j; break; }
        if (f < 0) { f = (*cnt)++; arr[f].g10 = g10; arr[f].top3 = (u8)(g10 >> 29); arr[f].n_sib = 0; }
        arr[f].sibs[arr[f].n_sib++] = s;
    }
    for (int gi = 0; gi < 4; gi++) {
        g_q_g10[0][gi] = g_q1[gi].g10; g_q_g10[1][gi] = g_q2[gi].g10;
        for (int b3 = 0; b3 < 2; b3++) for (int bt = 0; bt < 8; bt++) {
            g_s2_sl[0][b3][bt][gi] = (u8)((u32)b3 | ((((u32)bt - (u32)g_q1[gi].top3) & 7u) << 1));
            g_s2_sl[1][b3][bt][gi] = (u8)((u32)b3 | ((((u32)bt - (u32)g_q2[gi].top3) & 7u) << 1));
        }
    }

    /* Cache unique v -> active bool! Using small open-addressed hash table so building k=4..10 takes < 0.2s! */
    const u32 HTS = 1u << 20;
    u32 *ht_v = (u32 *)malloc(HTS * 4); u8 *ht_f = (u8 *)calloc(HTS, 1); /* 1=empty, 2=active, 3=inactive -> use ht_st: 0=empty */
    for (int k = 4; k <= 10; k++) {
        int N = 1 << k, NB = N >> 4;
        g_plans[k - 4] = (SparsePlan *)calloc((size_t)N, sizeof(SparsePlan));
        double sum_act_blks = 0, sum_act_slots = 0, sum_act_chunks = 0;
        for (int s0 = 0; s0 < N; s0++) {
            SparsePlan *sp = &g_plans[k - 4][s0];
            u32 p0 = pat_ordc((u32)s0);
            for (int br = 0; br < NB; br++) {
                ActBlkPlan bp; memset(&bp, 0, sizeof(bp)); bp.blk_rel = (u8)br;
                for (int sl = 0; sl < 16; sl++) {
                    int sr = (br << 4) | sl;
                    u32 v = M1_ANC + p0 - pat_ordc((u32)sr);
                    bp.v_val[sl] = v; bp.w9_base[sl] = M1_G9 + v;
                    u32 h = (v * 2654435761u) & (HTS - 1u); int act = 0;
                    for (;;) {
                        if (ht_f[h] == 0u) {
                            act = v_is_active_m1(v, all, nall);
                            ht_v[h] = v; ht_f[h] = act ? 2u : 1u; break;
                        }
                        if (ht_v[h] == v) { act = (ht_f[h] == 2u); break; }
                        h = (h + 1u) & (HTS - 1u);
                    }
                    if (act) {
                        bp.slot_mask |= (u16)(1u << sl);
                        bp.nib_mask  |= (0xFULL << (sl << 2));
                    }
                }
                if (bp.slot_mask) {
                    for (int c = 0; c < 4; c++) {
                        u8 lm = (u8)((bp.slot_mask >> (c << 2)) & 0xFu);
                        if (lm) { bp.chunk_idx[bp.n_chunks] = (u8)c; bp.lane_mask[bp.n_chunks] = lm; bp.n_chunks++; sum_act_chunks++; }
                    }
                    sum_act_slots += (double)__builtin_popcount((u32)bp.slot_mask);
                    sp->blks[sp->n_act_blks++] = bp;
                }
            }
            sum_act_blks += (double)sp->n_act_blks;
        }
        printf("[PLAN ordC k=%2d] page_blks=%2d (%5d B) | avg_act_blks=%5.2f | avg_act_chunks=%5.2f | avg_act_slots=%6.2f/%d\n",
               k, NB, NB * 128, sum_act_blks / N, sum_act_chunks / N, sum_act_slots / N, N);
    }
    free(ht_v); free(ht_f);
}

static int verify_hit_m1(const u32 cv1[8], u32 a0, u32 a1, u32 a2, u32 w0, u32 w1, u32 w2, const Sib *sib) {
    u32 A0[22], E0[22], W0[18], W1[18];
    for (int j = 0; j < 4; j++) { A0[3-j]=cv1[j]; E0[3-j]=cv1[4+j]; }
    A0[4]=a0; A0[5]=a1; A0[6]=a2; A0[7]=sib->a7;
    for (int i = 8; i < 22; i++) A0[i] = M1_A[i];
    E0[11]=sib->e11; for (int i = 12; i < 22; i++) E0[i] = M1_E[i];
    W0[0]=w0; W0[1]=w1; W0[2]=w2;
    for (int r = 0; r < 3; r++) {
        int i = r + 4;
        u32 t1 = E0[i-4] + S1(E0[i-1]) + CH(E0[i-1],E0[i-2],E0[i-3]) + K39[r] + W0[r];
        u32 t2 = S0(A0[i-1]) + MJ(A0[i-1],A0[i-2],A0[i-3]);
        E0[i] = A0[i-4] + t1; if ((t1 + t2) != A0[i]) return 0;
    }
    for (int r = 3; r <= 6; r++) { int i = r + 4; E0[i] = A0[i-4] + A0[i] - S0(A0[i-1]) - MJ(A0[i-1],A0[i-2],A0[i-3]); }
    for (int r = 3; r < 16; r++) { int i = r + 4; W0[r] = E0[i] - A0[i-4] - E0[i-4] - S1(E0[i-1]) - CH(E0[i-1],E0[i-2],E0[i-3]) - K39[r]; }
    for (int i = 0; i < 16; i++) W1[i] = W0[i] + DL16[i];
    for (int i = 16; i < 18; i++) {
        W0[i] = s1(W0[i-2]) + W0[i-7] + s0(W0[i-15]) + W0[i-16];
        W1[i] = s1(W1[i-2]) + W1[i-7] + s0(W1[i-15]) + W1[i-16];
    }
    if (W0[16] != M1_W16 || W0[17] != M1_W17) return 0;
    if (!inF8(W0[8]) || !inF9(W0[9]) || !inF10(W0[10])) return 0;
    u32 af0[22], ef0[22], af1[22], ef1[22];
    for (int j = 0; j < 4; j++) { af0[3-j]=af1[3-j]=cv1[j]; ef0[3-j]=ef1[3-j]=cv1[4+j]; }
    for (int r = 0; r < 18; r++) {
        int i = r + 4;
        u32 t10 = ef0[i-4] + S1(ef0[i-1]) + CH(ef0[i-1],ef0[i-2],ef0[i-3]) + K39[r] + W0[r];
        ef0[i] = af0[i-4] + t10; af0[i] = t10 + S0(af0[i-1]) + MJ(af0[i-1],af0[i-2],af0[i-3]);
        u32 t11 = ef1[i-4] + S1(ef1[i-1]) + CH(ef1[i-1],ef1[i-2],ef1[i-3]) + K39[r] + W1[r];
        ef1[i] = af1[i-4] + t11; af1[i] = t11 + S0(af1[i-1]) + MJ(af1[i-1],af1[i-2],af1[i-3]);
    }
    for (int i = 14; i < 22; i++) if (af0[i] != Av0[i] || af1[i] != Av1[i]) return 0;
    for (int i = 16; i < 22; i++) if (ef0[i] != Ev0[i] || ef1[i] != Ev1[i]) return 0;
    return 1;
}

typedef struct { int k, s2_mode, pd1, B, use_hwcv; u32 n_ent; u64 seed; } ModeCfg;
static ModeCfg g_cfg;
static volatile u32 g_next_ent = 0;
static u64 g_tot_a0 = 0, g_tot_hits = 0, g_tot_fail = 0;
static pthread_mutex_t g_stat_mtx = PTHREAD_MUTEX_INITIALIZER;
typedef struct { u32 a0, e0, w0, a1, w1, c2, g17_q1, g17_q2, v; } S2Job;

static inline void check_sib_list(const u32 cv1[8], const S2Job *jb, u32 w2, const G10Grp *grp, u64 *hits, u64 *fail) {
    u32 a2 = w2 - jb->c2;
    for (int si = 0; si < grp->n_sib; si++) {
        const Sib *sb = &grp->sibs[si]; u32 e10 = a2 + sb->c6;
        if (((e10 >> 30) & 1u) != sb->rb) continue;
        if ((MJ(M1_A[8], sb->a7, a2) - CH(M1_E[12], sb->e11, e10)) != jb->v) continue;
        u32 e8 = jb->a0 + M1_A[8] - S0(sb->a7) - MJ(sb->a7, a2, jb->a1);
        u32 e9 = jb->a1 + M1_A[9] - S0(M1_A[8]) - MJ(M1_A[8], sb->a7, a2);
        u32 w8 = M1_E[12] - M1_A[8] - e8 - S1(sb->e11) - CH(sb->e11, e10, e9) - K39[8];
        if (!inF8(w8)) continue;
        if (verify_hit_m1(cv1, jb->a0, jb->a1, a2, jb->w0, jb->w1, w2, sb)) (*hits)++; else (*fail)++;
    }
}

static inline __attribute__((always_inline)) void check_s2_flat16(
    const u32 cv1[8], const S2Job *jb, u32 g17_base, int q_idx, const G10Grp *grps,
    u32 b, u32 b3, u64 *hits, u64 *fail)
{
    const u32 *r0 = g_s2_r0 + ((u64)b << 4);
    const u8 *sl = g_s2_sl[q_idx][b3][g17_base >> 29];
    uint32x4_t v0 = vld1q_u32(r0), v1 = vld1q_u32(r0 + 4), v2 = vld1q_u32(r0 + 8), v3 = vld1q_u32(r0 + 12);
    for (int gi = 0; gi < 4; gi++) {
        uint32x4_t vg = vdupq_n_u32(g_q_g10[q_idx][gi] + jb->c2);
        u32 m16 = neon_inF10_mask4(vsubq_u32(vg, v0))
                | (neon_inF10_mask4(vsubq_u32(vg, v1)) << 4)
                | (neon_inF10_mask4(vsubq_u32(vg, v2)) << 8)
                | (neon_inF10_mask4(vsubq_u32(vg, v3)) << 12);
        if (__builtin_expect(m16 != 0u, 0)) {
            u32 want = sl[gi];
            while (m16) {
                int lane = __builtin_ctz(m16); m16 &= m16 - 1u;
                u32 w2 = r0[lane]; if (w2 == EMPTY_U32) continue;
                if (slot_s2(Q0(w2)) != want) continue;
                check_sib_list(cv1, jb, w2, &grps[gi], hits, fail);
            }
        }
    }
}

static void *bench_thr(void *arg) {
    (void)arg;
    const int k = g_cfg.k, s2m = g_cfg.s2_mode, pd1 = g_cfg.pd1, B = g_cfg.B, use_hwcv = g_cfg.use_hwcv;
    const u32 nblks_k = 1u << (k - 4);
    const u32 blk_align = ~(nblks_k - 1u);
    const u32 s0_mask = (1u << k) - 1u;
    const SparsePlan *plans = g_plans[k - 4];
    const int PD2 = 12;

    u32 a0_arr[1024] __attribute__((aligned(16))), e0_arr[1024] __attribute__((aligned(16)));
    u32 w0_arr[1024] __attribute__((aligned(16))), w1_off_arr[1024] __attribute__((aligned(16)));
    u32 blk_arr[1024] __attribute__((aligned(16))), s0_arr[1024] __attribute__((aligned(16)));
    S2Job s2q[8192];
    u64 l_a0 = 0, l_hits = 0, l_fail = 0;

    static const u32 step4[4] = {0u, 0x9e3779b9u, 0x3c6ef372u, 0xdaa66d2bu};
    const uint32x4_t v_step0 = vld1q_u32(step4), v_step4 = vdupq_n_u32(0x78dde6e4u);
    const uint32x4_t v_balign = vdupq_n_u32(blk_align), v_smask = vdupq_n_u32(s0_mask);

    for (;;) {
        u32 ei = __atomic_fetch_add(&g_next_ent, 1u, __ATOMIC_RELAXED);
        if (ei >= g_cfg.n_ent) break;

        u32 m0[16] = {0}; m0[0] = (u32)g_cfg.seed; m0[1] = ei;
        u32 cv1[8];
        if (use_hwcv) sha256_r39_hw(IV256, m0, cv1); else sha256_r39_scalar(IV256, m0, cv1);

        u32 t2_0 = S0(cv1[0]) + MJ(cv1[0], cv1[1], cv1[2]);
        u32 k0 = 0u - t2_0 - cv1[7] - S1(cv1[4]) - CH(cv1[4], cv1[5], cv1[6]) - K39[0];
        u32 g16_c = M1_W16 - M1_S1W14 - M1_G9 - M1_ANC - k0 + cv1[6] + K39[1];
        u32 c2_c = 0u - cv1[5] - K39[2];

        u64 rs = g_cfg.seed ^ ((u64)ei * 0x9e3779b97f4a7c15ULL);
        uint32x4_t va0 = vaddq_u32(vdupq_n_u32((u32)sm64(&rs)), v_step0);
        const uint32x4_t v_e0c = vdupq_n_u32(cv1[3] - t2_0);
        const uint32x4_t v_cv0 = vdupq_n_u32(cv1[0]), v_cv1 = vdupq_n_u32(cv1[1]);
        const uint32x4_t v_cv4 = vdupq_n_u32(cv1[4]), v_cv5 = vdupq_n_u32(cv1[5]);
        const uint32x4_t v_k0  = vdupq_n_u32(k0), v_w1c = vdupq_n_u32(cv1[6] + K39[1]), v_g16c = vdupq_n_u32(g16_c);
        for (int i = 0; i < B; i += 4) {
            uint32x4_t ve0 = vaddq_u32(va0, v_e0c);
            uint32x4_t vf1 = vaddq_u32(vaddq_u32(neon_S0(va0), neon_MJ(va0, v_cv0, v_cv1)),
                                       vaddq_u32(neon_S1(ve0), neon_CH(ve0, v_cv4, v_cv5)));
            uint32x4_t vidx = neon_perm_ordc(vsubq_u32(vaddq_u32(v_g16c, vf1), va0));
            vst1q_u32(a0_arr + i, va0); vst1q_u32(e0_arr + i, ve0);
            vst1q_u32(w0_arr + i, vaddq_u32(va0, v_k0)); vst1q_u32(w1_off_arr + i, vaddq_u32(vf1, v_w1c));
            vst1q_u32(blk_arr + i, vandq_u32(vshrq_n_u32(vidx, 4), v_balign));
            vst1q_u32(s0_arr + i,  vandq_u32(vidx, v_smask));
            va0 = vaddq_u32(va0, v_step4);
        }

        if (pd1 > 0) {
            for (int p = 0; p < pd1 && p < B; p++) {
                u32 bb = blk_arr[p]; const SparsePlan *sp = &plans[s0_arr[p]];
                for (int bi = 0; bi < sp->n_act_blks; bi++) __builtin_prefetch(&g_s1_blk[bb + sp->blks[bi].blk_rel], 0, 0);
            }
        }

        int ns2 = 0;
        for (int i = 0; i < B; i++) {
            if (pd1 > 0 && i + pd1 < B) {
                u32 pbb = blk_arr[i + pd1]; const SparsePlan *psp = &plans[s0_arr[i + pd1]];
                for (int bi = 0; bi < psp->n_act_blks; bi++) __builtin_prefetch(&g_s1_blk[pbb + psp->blks[bi].blk_rel], 0, 0);
            }
            const u32 bb = blk_arr[i];
            const SparsePlan *sp = &plans[s0_arr[i]];
            const u32 w1_off = w1_off_arr[i];
            const uint32x4_t v_w1off = vdupq_n_u32(w1_off);
            const int nb = sp->n_act_blks;
            for (int bi = 0; bi < nb; bi++) {
                const ActBlkPlan *bp = &sp->blks[bi];
                const Perm16Blk *p = &g_s1_blk[bb + bp->blk_rel];
                for (int ci = 0; ci < bp->n_chunks; ci++) {
                    u32 off = (u32)bp->chunk_idx[ci] << 2;
                    uint32x4_t vw9c = vsubq_u32(vld1q_u32(bp->w9_base + off), v_w1off);
                    uint32x4_t vw1  = vld1q_u32(p->r0 + off);
                    u32 m4 = neon_inF9_mask4(vsubq_u32(vw9c, vw1)) & (u32)bp->lane_mask[ci];
                    if (__builtin_expect(m4 != 0u, 0)) {
                        while (m4) {
                            int lane = __builtin_ctz(m4); m4 &= m4 - 1u;
                            u32 w1 = p->r0[off + (u32)lane];
                            if (w1 == EMPTY_U32 || ns2 >= 8192) continue;
                            u32 a1 = w1 + w1_off, a0 = a0_arr[i], e0 = e0_arr[i];
                            u32 e1 = cv1[2] + a1 - S0(a0) - MJ(a0, cv1[0], cv1[1]);
                            u32 c2 = c2_c - S0(a1) - MJ(a1, a0, cv1[0]) - S1(e1) - CH(e1, e0, cv1[4]);
                            u32 g1 = M1_G17_Q1 - c2 - w1, g2 = M1_G17_Q2 - c2 - w1;
                            s2q[ns2++] = (S2Job){a0, e0, w0_arr[i], a1, w1, c2, g1, g2, bp->v_val[off + (u32)lane]};
                            __builtin_prefetch(&g_s2_r0[(u64)blk_s2(g1) << 4], 0, 0);
                            if (s2m && !((g1 >> 3) & 1u)) __builtin_prefetch(&g_s2_r0[(u64)blk_s2(g2) << 4], 0, 0);
                        }
                    }
                }
                u64 nib64; memcpy(&nib64, p->nib, 8);
                if (nib64 & bp->nib_mask) {
                    u16 sm = bp->slot_mask;
                    while (sm) {
                        int s = __builtin_ctz(sm); sm &= (u16)(sm - 1);
                        u32 ec = (u32)((nib64 >> (s << 2)) & 0xFu);
                        if (!ec) continue;
                        u32 off = swar_nib_off(nib64, (u32)s), w9c = bp->w9_base[s] - w1_off;
                        for (u32 ok = 0; ok < ec; ok++) {
                            u32 oi = off + ok, w1 = (oi < 13u) ? p->ovf[oi] : g_s1_spill[p->spill_off + (oi - 13u)];
                            if (inF9(w9c - w1) && ns2 < 8192) {
                                u32 a1 = w1 + w1_off, a0 = a0_arr[i], e0 = e0_arr[i];
                                u32 e1 = cv1[2] + a1 - S0(a0) - MJ(a0, cv1[0], cv1[1]);
                                u32 c2 = c2_c - S0(a1) - MJ(a1, a0, cv1[0]) - S1(e1) - CH(e1, e0, cv1[4]);
                                u32 g1 = M1_G17_Q1 - c2 - w1, g2 = M1_G17_Q2 - c2 - w1;
                                s2q[ns2++] = (S2Job){a0, e0, w0_arr[i], a1, w1, c2, g1, g2, bp->v_val[s]};
                                __builtin_prefetch(&g_s2_r0[(u64)blk_s2(g1) << 4], 0, 0);
                                if (s2m && !((g1 >> 3) & 1u)) __builtin_prefetch(&g_s2_r0[(u64)blk_s2(g2) << 4], 0, 0);
                            }
                        }
                    }
                }
            }
        }

        if (B > 256) {
            for (int p = 0; p < PD2 && p < ns2; p++) {
                __builtin_prefetch(&g_s2_r0[(u64)blk_s2(s2q[p].g17_q1) << 4], 0, 0);
                if (s2m && !((s2q[p].g17_q1 >> 3) & 1u)) __builtin_prefetch(&g_s2_r0[(u64)blk_s2(s2q[p].g17_q2) << 4], 0, 0);
            }
        }
        for (int q = 0; q < ns2; q++) {
            if (B > 256 && q + PD2 < ns2) {
                __builtin_prefetch(&g_s2_r0[(u64)blk_s2(s2q[q + PD2].g17_q1) << 4], 0, 0);
                if (s2m && !((s2q[q + PD2].g17_q1 >> 3) & 1u)) __builtin_prefetch(&g_s2_r0[(u64)blk_s2(s2q[q + PD2].g17_q2) << 4], 0, 0);
            }
            const S2Job *jb = &s2q[q];
            u32 b1 = blk_s2(jb->g17_q1), b3 = (jb->g17_q1 >> 3) & 1u;
            check_s2_flat16(cv1, jb, jb->g17_q1, 0, g_q1, b1, b3, &l_hits, &l_fail);
            if (b3 == 1u) check_s2_flat16(cv1, jb, jb->g17_q2, 1, g_q2, b1, 0u, &l_hits, &l_fail);
            else if (s2m) check_s2_flat16(cv1, jb, jb->g17_q2, 1, g_q2, blk_s2(jb->g17_q2), 1u, &l_hits, &l_fail);
        }
        l_a0 += (u64)B;
    }
    pthread_mutex_lock(&g_stat_mtx);
    g_tot_a0 += l_a0; g_tot_hits += l_hits; g_tot_fail += l_fail;
    pthread_mutex_unlock(&g_stat_mtx);
    return NULL;
}

static double g_ns_sc = 0, g_ns_hw = 0;
typedef struct { int tid, hw; u64 n; u32 sink; } CalArg;
static void *cal_thr(void *arg) {
    CalArg *a = (CalArg *)arg; u32 msg[16] = {0}, out[8]; u32 s = 0; msg[2] = (u32)a->tid;
    for (u64 i = 0; i < a->n; i++) { msg[0] = (u32)i; msg[1] = (u32)(i >> 32); if (a->hw) sha256_r39_hw(IV256, msg, out); else sha256_r39_scalar(IV256, msg, out); s ^= out[0]; }
    a->sink = s; return NULL;
}
static void calibrate(int nt) {
    u32 m[16]={1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}, os[8], oh[8];
    sha256_r39_scalar(IV256, m, os); sha256_r39_hw(IV256, m, oh);
    if (memcmp(os, oh, 32) != 0) { fprintf(stderr, "FATAL HW != SC!\n"); exit(1); }
    pthread_t th[16]; CalArg ca[16];
    double t0 = now_sec(); u64 nsc = 25000000ULL;
    for (int t = 0; t < nt; t++) { ca[t] = (CalArg){t, 0, nsc, 0}; pthread_create(&th[t], NULL, cal_thr, &ca[t]); }
    u32 sk = 0; for (int t = 0; t < nt; t++) { pthread_join(th[t], NULL); sk ^= ca[t].sink; }
    g_ns_sc = ((now_sec() - t0) * 1e9) / (double)(nsc * (u64)nt);
    t0 = now_sec(); u64 nhw = 150000000ULL;
    for (int t = 0; t < nt; t++) { ca[t] = (CalArg){t, 1, nhw, 0}; pthread_create(&th[t], NULL, cal_thr, &ca[t]); }
    for (int t = 0; t < nt; t++) { pthread_join(th[t], NULL); sk ^= ca[t].sink; }
    g_ns_hw = ((now_sec() - t0) * 1e9) / (double)(nhw * (u64)nt);
    printf("[CAL] 10-core M1 Max unthrottled: Scalar=%.2f ns/comp (%.2f M/s) | ARMv8 HW=%.2f ns/comp (%.2f M/s) [sink=%08x]\n",
           g_ns_sc, 1e3/g_ns_sc, g_ns_hw, 1e3/g_ns_hw, sk);
}

static void run_mode(const char *name, int k, int s2m, int pd1, int B, int use_hwcv, u32 n_ent, u64 seed, double exact_T, int nt) {
    g_cfg = (ModeCfg){k, s2m, pd1, B, use_hwcv, n_ent, seed};
    g_next_ent = 0; g_tot_a0 = g_tot_hits = g_tot_fail = 0;
    double t0 = now_sec();
    pthread_t th[16];
    for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, bench_thr, NULL);
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
    double dt = now_sec() - t0;
    double ns = (dt * 1e9) / (double)g_tot_a0, mps = (double)g_tot_a0 / (dt * 1e6);
    const double PTAIL = 74.3531, PTAIL_LCB = 74.5350;
    double abs_b = 9.807707 + (32.0 - log2(exact_T)) + PTAIL;
    double sc_b  = abs_b + log2(ns / g_ns_sc), hw_b = abs_b + log2(ns / g_ns_hw);
    double sc_lcb = sc_b + (PTAIL_LCB - PTAIL), hw_lcb = hw_b + (PTAIL_LCB - PTAIL);
    double exp_hits = (double)g_tot_a0 * (9.0/128.0) * (65.0/4096.0) * (exact_T / 4294967296.0);
    printf("  %-34s | %5.2f ns (%6.1f M/s) | ABS 2^%.2f | SC 2^%.2f (LCB 2^%.2f) | HW 2^%.2f (LCB 2^%.2f) | hits=%llu (exp=%.0f r=%.3f) fail=%llu\n",
           name, ns, mps, abs_b, sc_b, sc_lcb, hw_b, hw_lcb,
           (unsigned long long)g_tot_hits, exp_hits,
           exp_hits > 0 ? (double)g_tot_hits / exp_hits : 0.0, (unsigned long long)g_tot_fail);
    if (g_tot_fail != 0) { fprintf(stderr, "FATAL FAIL-CLOSED FAILURE!\n"); exit(1); }
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    const int NT = 10;
    printf("========================================================================================================================\n");
    printf("  EXP R39-26a: MONSTER #1 16-KiB-PAGE SPARSE ACTIVE-LINE (32G Perm16 S1 + 16G Flat16 S2 = 48.014 GiB M1 MAX)\n");
    printf("========================================================================================================================\n");
    calibrate(NT);
    init_m1_spine_and_plans();
    build_tables(NT);

    /* Unbiased 20M full-space MC Q0-measured exact 1.5L kept masses (task-8384): */
    const double m4 = 150.63e6, m5 = 229.30e6, m6 = 345.85e6, m7 = 513.80e6, m8 = 743.05e6, m9 = 1062.40e6, m10 = 1433.43e6;

    printf("\n=== LIVE FAIL-CLOSED BENCHMARKS: k=4..10 SPARSE 16-KiB PAGE (B=512, PD=20) ===\n");
    run_mode("Warmup k=5 1.5L (256B page)",     5, 1, 20, 512, 1,  30000, 0x202626a0ULL, m5,  NT);
    run_mode("M1 k=4  1.5L (1 blk  128B sc)",  4, 1, 20, 512, 0,  60000, 0x202626b0ULL, m4,  NT);
    run_mode("M1 k=5  1.5L (2 blks 256B sc)",  5, 1, 20, 512, 0,  60000, 0x202626b1ULL, m5,  NT);
    run_mode("M1 k=6  1.5L (4 blks 512B sc)",  6, 1, 20, 512, 0,  60000, 0x202626b2ULL, m6,  NT);
    run_mode("M1 k=7  1.5L (8 blks 1KiB sc)",  7, 1, 20, 512, 0,  60000, 0x202626b3ULL, m7,  NT);
    run_mode("M1 k=8  1.5L (16blk 2KiB sc)",   8, 1, 20, 512, 0,  40000, 0x202626b4ULL, m8,  NT);
    run_mode("M1 k=9  1.5L (32blk 4KiB sc)",   9, 1, 20, 512, 0,  30000, 0x202626b5ULL, m9,  NT);
    run_mode("M1 k=10 1.5L (64blk 8KiB sc)",  10, 1, 20, 512, 0,  20000, 0x202626b6ULL, m10, NT);

    /* High-confidence 100K-entry PD sweep on the top k winner(s): */
    printf("\n=== PD TUNING + 100K-ENTRY VERIFIED CHAMPION CHECKS (k=6, 7, 8, 9) ===\n");
    run_mode("M1 k=7 1.5L B=256 PD=16 sc",     7, 1, 16, 256, 0, 100000, 0x202626c0ULL, m7,  NT);
    run_mode("M1 k=7 1.5L B=512 PD=24 sc",     7, 1, 24, 512, 0, 100000, 0x202626c1ULL, m7,  NT);
    run_mode("M1 k=8 1.5L B=256 PD=16 sc",     8, 1, 16, 256, 0, 100000, 0x202626c2ULL, m8,  NT);
    run_mode("M1 k=8 1.5L B=512 PD=24 sc",     8, 1, 24, 512, 0, 100000, 0x202626c3ULL, m8,  NT);
    run_mode("M1 k=9 1.5L B=256 PD=16 sc",     9, 1, 16, 256, 0,  80000, 0x202626c4ULL, m9,  NT);
    run_mode("M1 k=9 1.5L B=512 PD=24 HW",     9, 1, 24, 512, 1,  80000, 0x202626c5ULL, m9,  NT);

    printf("\n[26a] COMPLETE — ZERO FAILURES!\n");
    return 0;
}
