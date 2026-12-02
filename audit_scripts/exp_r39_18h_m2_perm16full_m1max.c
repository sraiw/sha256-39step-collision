/*
 * exp_r39_18h_m2_perm16full_m1max.c — Monster #2 (E12=0x95dbb2a8, 2,048 E[11] siblings!)
 * Zero-Stall Contiguous NEON Stage-1 (Nested k=5,6,7: [5,9,14,22,23] + 17 + 18, 16.000 GiB Flat)
 * + Single-Read Inline Perm16-Full Stage-2 ([18,29,30,31], 32.014 GiB, 100% Full-Root!)
 * Total RSS = 48.014 GiB (ZERO compression, ZERO tmp arrays) on 10-core 64 GiB Apple M1 Max!
 *
 * Exact 2^32 Masses (exp_r39_18f):
 *   M2 k=5  (1L S1): 4Q = 184.78M 1R (291.60M FULL) | 8Q = 241.15M 1R (380.56M FULL)
 *   M2 k=6a (2L S1): 4Q = 289.35M 1R (456.63M FULL) | 8Q = 376.46M 1R (594.09M FULL)
 *   M2 k=7  (4L S1): 4Q = 453.60M 1R (715.82M FULL) | 8Q = 588.28M 1R (928.36M FULL)
 *
 * Build & Run (M1 Max):
 *   clang -O3 -mcpu=apple-m1 -march=armv8.2-a+sha2 -pthread -Wall -Wextra -Werror \
 *         exp_r39_18h_m2_perm16full_m1max.c -lm -o ~/work/r39_18h && ~/work/r39_18h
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

static inline uint32x4_t neon_s0(uint32x4_t x) {
    uint32x4_t r7  = vorrq_u32(vshrq_n_u32(x, 7),  vshlq_n_u32(x, 25));
    uint32x4_t r18 = vorrq_u32(vshrq_n_u32(x, 18), vshlq_n_u32(x, 14));
    return veorq_u32(veorq_u32(r7, r18), vshrq_n_u32(x, 3));
}
static inline u32 neon_inF9_mask4(uint32x4_t w) {
    uint32x4_t d = vsubq_u32(neon_s0(vaddq_u32(w, vdupq_n_u32(0xf7801000u))), neon_s0(w));
    uint32x4_t eq = vceqq_u32(d, vdupq_n_u32(0x03010000u));
    static const uint32_t bits[4] = {1u, 2u, 4u, 8u};
    return vaddvq_u32(vandq_u32(eq, vld1q_u32(bits)));
}

static double now_sec(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (double)ts.tv_sec + 1e-9*(double)ts.tv_nsec; }
static inline u64 sm64(u64 *s) { u64 z=(*s+=0x9e3779b97f4a7c15ULL); z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31); }

/* ==================== Unrolled Scalar & ARMv8 HW SHA-39 ==================== */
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
#define HW4(v, off) do { \
    t = vaddq_u32((v), vld1q_u32(K39 + (off))); \
    s_tmp = s_a; s_a = vsha256hq_u32(s_a, s_b, t); s_b = vsha256h2q_u32(s_b, s_tmp, t); \
} while (0)
#define MSG4(a,b,c,d) do { (a) = vsha256su1q_u32(vsha256su0q_u32((a),(b)), (c), (d)); } while (0)
    HW4(m0, 0);  MSG4(m0,m1,m2,m3);
    HW4(m1, 4);  MSG4(m1,m2,m3,m0);
    HW4(m2, 8);  MSG4(m2,m3,m0,m1);
    HW4(m3, 12); MSG4(m3,m0,m1,m2);
    HW4(m0, 16); MSG4(m0,m1,m2,m3);
    HW4(m1, 20); MSG4(m1,m2,m3,m0);
    HW4(m2, 24); MSG4(m2,m3,m0,m1);
    HW4(m3, 28); MSG4(m3,m0,m1,m2);
    HW4(m0, 32); MSG4(m0,m1,m2,m3);
    u32 st[8], w36[4]; vst1q_u32(st, s_a); vst1q_u32(st+4, s_b); vst1q_u32(w36, m1);
    u32 a=st[0],b=st[1],c=st[2],d=st[3],e=st[4],f=st[5],g=st[6],h=st[7];
    SHA_R(a,b,c,d,e,f,g,h,w36[0],K39[36]);
    SHA_R(h,a,b,c,d,e,f,g,w36[1],K39[37]);
    SHA_R(g,h,a,b,c,d,e,f,w36[2],K39[38]);
    out[0]=iv[0]+f; out[1]=iv[1]+g; out[2]=iv[2]+h; out[3]=iv[3]+a;
    out[4]=iv[4]+b; out[5]=iv[5]+c; out[6]=iv[6]+d; out[7]=iv[7]+e;
}

/* ==================== Monster #2 Nested Stage-1 (k=5,6,7) & Stage-2 (Perm16-Full) Bijections ==================== */
/* Stage-1 Nested k=5..7:
   bits 0..4 (k=5, 32 slots = 1 line): [5, 9, 14, 22, 23]
   bit  5    (k=6, 64 slots = 2 lines): bit 17
   bit  6    (k=7, 128 slots = 4 lines): bit 18
   bits 7..31 (top25): [0..4, 6..8, 10..13, 15..16, 19..21, 24..31] */
static inline u32 perm_s1(u32 g) {
    u32 lo7 = ((g >> 5) & 1u) | (((g >> 9) & 1u) << 1) | (((g >> 14) & 1u) << 2)
            | (((g >> 22) & 3u) << 3) | (((g >> 17) & 3u) << 5);
    u32 top25 = (g & 0x1Fu) | (((g >> 6) & 7u) << 5) | (((g >> 10) & 15u) << 8)
              | (((g >> 15) & 3u) << 12) | (((g >> 19) & 7u) << 14) | ((g >> 24) << 17);
    return (top25 << 7) | lo7;
}
static inline u32 unperm_s1(u32 idx) {
    u32 lo = idx & 0x7Fu, t = idx >> 7;
    return (t & 0x1Fu) | ((lo & 1u) << 5) | (((t >> 5) & 7u) << 6) | (((lo >> 1) & 1u) << 9)
         | (((t >> 8) & 15u) << 10) | (((lo >> 2) & 1u) << 14) | (((t >> 12) & 3u) << 15)
         | (((lo >> 5) & 3u) << 17) | (((t >> 14) & 7u) << 19) | (((lo >> 3) & 3u) << 22)
         | ((t >> 17) << 24);
}
static inline u32 pat_s1_7(u32 s) {
    return ((s & 1u) << 5) | (((s >> 1) & 1u) << 9) | (((s >> 2) & 1u) << 14)
         | (((s >> 3) & 3u) << 22) | (((s >> 5) & 3u) << 17);
}

/* Stage-2 Perm16-Full [18, 29, 30, 31] -> 16 slots inline in ONE 128B cache line! */
static inline u32 slot_s2(u32 g) { return ((g >> 18) & 1u) | ((g >> 29) << 1); }
static inline u32 blk_s2(u32 g)  { return (g & 0x3FFFFu) | (((g >> 19) & 0x3FFu) << 18); }
static inline u32 unperm_s2(u32 b, u32 s) {
    return (b & 0x3FFFFu) | ((s & 1u) << 18) | (((b >> 18) & 0x3FFu) << 19) | ((s >> 1) << 29);
}

/* ==================== Tables: S1 Flat (16.000 GiB) + S2 Perm16-Full (32.014 GiB) ==================== */
#define EMPTY_U32 0xFFFFFFFFu
#define NBLK16    (1ULL << 28) /* 268,435,456 blocks of 16 slots */

typedef struct {
    u32 r0[16];    /* 64 B: inline first root for each of 16 slots */
    u8  nib[8];    /*  8 B: 4-bit extra count (k - 1) per slot */
    u32 spill_off; /*  4 B: index into g_s2_spill if sum(extra) > 13 */
    u32 ovf[13];   /* 52 B: inline overflow roots (handles 99.6% of blocks in ONE 128B line!) */
} __attribute__((aligned(128))) Perm16Blk; /* 128 bytes EXACTLY -> 32.000 GiB! */

static u32 *g_s1_r0 = NULL;          /* 16.000 GiB */
static Perm16Blk *g_s2_blk = NULL;   /* 32.000 GiB */
static u32 *g_s2_spill = NULL;       /* ~0.014 GiB */
static u64 g_s2_nspill = 0;

/* Build S2 Perm16-Full FIRST (32.014 GiB, using r0[] in-place for Pass 1 -> ZERO tmp RAM!) */
typedef struct { int tid, nt; } BArg;
static u64 g_spill_tot[16];

static void *s2_pass1(void *arg) {
    BArg *a = (BArg *)arg;
    u64 lo = ((u64)a->tid * (1ULL << 32)) / (u64)a->nt, hi = ((u64)(a->tid + 1) * (1ULL << 32)) / (u64)a->nt;
    Perm16Blk *blks = g_s2_blk;
    for (u64 u = lo; u < hi; u++) {
        if ((u32)u == EMPTY_U32) continue;
        u32 g = Q0((u32)u), b = blk_s2(g), s = slot_s2(g);
        __atomic_fetch_add(&blks[b].r0[s], 1u, __ATOMIC_RELAXED);
    }
    return NULL;
}
static void *s2_pass2(void *arg) {
    BArg *a = (BArg *)arg;
    u64 lo = ((u64)a->tid * NBLK16) / (u64)a->nt, hi = ((u64)(a->tid + 1) * NBLK16) / (u64)a->nt;
    Perm16Blk *blks = g_s2_blk;
    u64 sp = 0;
    for (u64 b = lo; b < hi; b++) {
        Perm16Blk *p = &blks[b];
        u32 tot_e = 0;
        for (int s = 0; s < 16; s += 2) {
            u8 e0 = p->r0[s] > 1u ? (u8)(p->r0[s] - 1u) : 0;
            u8 e1 = p->r0[s+1] > 1u ? (u8)(p->r0[s+1] - 1u) : 0;
            p->r0[s] = EMPTY_U32; p->r0[s+1] = EMPTY_U32;
            p->nib[s >> 1] = (u8)(e0 | (e1 << 4));
            tot_e += e0 + e1;
        }
        for (int j = 0; j < 13; j++) p->ovf[j] = EMPTY_U32;
        if (tot_e > 13u) { p->spill_off = (u32)sp; sp += (tot_e - 13u); }
        else p->spill_off = 0u;
    }
    g_spill_tot[a->tid] = sp;
    return NULL;
}
static void *s2_pass2b(void *arg) {
    BArg *a = (BArg *)arg;
    u64 lo = ((u64)a->tid * NBLK16) / (u64)a->nt, hi = ((u64)(a->tid + 1) * NBLK16) / (u64)a->nt;
    u32 add = 0; for (int t = 0; t < a->tid; t++) add += (u32)g_spill_tot[t];
    if (!add) return NULL;
    Perm16Blk *blks = g_s2_blk;
    for (u64 b = lo; b < hi; b++) {
        u32 tot_e = 0; for (int i = 0; i < 8; i++) tot_e += (blks[b].nib[i] & 0xFu) + (blks[b].nib[i] >> 4);
        if (tot_e > 13u) blks[b].spill_off += add;
    }
    return NULL;
}
static void *s2_pass3(void *arg) {
    BArg *a = (BArg *)arg;
    u64 lo = ((u64)a->tid * (1ULL << 32)) / (u64)a->nt, hi = ((u64)(a->tid + 1) * (1ULL << 32)) / (u64)a->nt;
    Perm16Blk *blks = g_s2_blk; u32 *spill = g_s2_spill;
    for (u64 u = lo; u < hi; u++) {
        if ((u32)u == EMPTY_U32) continue;
        u32 g = Q0((u32)u), b = blk_s2(g), s = slot_s2(g);
        Perm16Blk *p = &blks[b];
        u32 exp = EMPTY_U32;
        if (__atomic_compare_exchange_n(&p->r0[s], &exp, (u32)u, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) continue;
        u32 off = 0;
        for (u32 j = 0; j < s; j++) { u8 nb = p->nib[j>>1]; off += (j&1u)?(nb>>4):(nb&0xFu); }
        u8 nb = p->nib[s>>1]; u32 ec = (s&1u)?(nb>>4):(nb&0xFu);
        for (u32 k = 0; k < ec; k++) {
            u32 idx = off + k, oe = EMPTY_U32;
            u32 *dst = (idx < 13u) ? &p->ovf[idx] : &spill[p->spill_off + (idx - 13u)];
            if (__atomic_compare_exchange_n(dst, &oe, (u32)u, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) break;
        }
    }
    return NULL;
}
static void *s1_fill_thr(void *arg) {
    BArg *a = (BArg *)arg;
    u64 lo = ((u64)a->tid * (1ULL << 32)) / (u64)a->nt, hi = ((u64)(a->tid + 1) * (1ULL << 32)) / (u64)a->nt;
    u32 *r0 = g_s1_r0;
    for (u64 u = lo; u < hi; u++) {
        if ((u32)u == EMPTY_U32) continue;
        u32 idx = perm_s1(Q0((u32)u));
        if (r0[idx] == EMPTY_U32) r0[idx] = (u32)u;
    }
    return NULL;
}

static void build_tables(int nt) {
    /* Self-test bijections */
    for (u32 i = 0; i < 100000; i++) {
        u32 g = i * 2654435761u;
        if (unperm_s1(perm_s1(g)) != g || unperm_s2(blk_s2(g), slot_s2(g)) != g) {
            fprintf(stderr, "FATAL bijection!\n"); exit(1);
        }
    }
    /* 1. Build Stage-2 Perm16-Full (32.014 GiB) FIRST! */
    double t0 = now_sec();
    if (posix_memalign((void **)&g_s2_blk, 128, NBLK16 * sizeof(Perm16Blk)) != 0) { fprintf(stderr, "OOM S2\n"); exit(1); }
    memset(g_s2_blk, 0, NBLK16 * sizeof(Perm16Blk));
    pthread_t th[16]; BArg ba[16];
    for (int t = 0; t < nt; t++) { ba[t] = (BArg){t, nt}; pthread_create(&th[t], NULL, s2_pass1, &ba[t]); }
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
    for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, s2_pass2, &ba[t]);
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
    g_s2_nspill = 0; for (int t = 0; t < nt; t++) g_s2_nspill += g_spill_tot[t];
    for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, s2_pass2b, &ba[t]);
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
    g_s2_spill = (u32 *)malloc((g_s2_nspill + 64) * 4);
    memset(g_s2_spill, 0xFF, (g_s2_nspill + 64) * 4);
    for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, s2_pass3, &ba[t]);
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);

    /* Self-test S2: 1,000,002 exact lookups! */
    u64 rs = 0x2026120199ULL;
    for (int i = 0; i < 1000002; i++) {
        u32 u = (i == 0) ? 0u : (i == 1) ? 0xFFFFFFFEu : (u32)sm64(&rs);
        if (u == EMPTY_U32) u = 42u;
        u32 g = Q0(u), b = blk_s2(g), s = slot_s2(g);
        const Perm16Blk *p = &g_s2_blk[b];
        int ok = (p->r0[s] == u);
        if (!ok) {
            u8 nb = p->nib[s>>1]; u32 ec = (s&1u)?(nb>>4):(nb&0xFu);
            if (ec) {
                u32 off = 0; for (u32 j = 0; j < s; j++) { u8 x = p->nib[j>>1]; off += (j&1u)?(x>>4):(x&0xFu); }
                for (u32 k = 0; k < ec; k++) {
                    u32 idx = off + k;
                    u32 v = (idx < 13u) ? p->ovf[idx] : g_s2_spill[p->spill_off + (idx - 13u)];
                    if (v == u) { ok = 1; break; }
                }
            }
        }
        if (!ok) { fprintf(stderr, "FATAL S2 self-test u=%08x\n", u); exit(1); }
    }
    printf("[BUILD] S2 Perm16-Full [18,29,30,31]: %.3f GiB (spill=%llu) in %.2fs | 1,000,002/1,000,002 PASS!\n",
           (NBLK16 * 128.0 + g_s2_nspill * 4.0) / 1073741824.0, (unsigned long long)g_s2_nspill, now_sec() - t0);

    /* 2. Build Stage-1 Flat (16.000 GiB) -> Total 48.014 GiB! */
    t0 = now_sec();
    if (posix_memalign((void **)&g_s1_r0, 128, (1ULL << 32) * 4) != 0) { fprintf(stderr, "OOM S1\n"); exit(1); }
    memset(g_s1_r0, 0xFF, (1ULL << 32) * 4);
    for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, s1_fill_thr, &ba[t]);
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
    /* Self-test S1 */
    for (int i = 0; i < 1000002; i++) {
        u32 u = (i == 0) ? 0u : (i == 1) ? 0xFFFFFFFEu : (u32)sm64(&rs);
        if (u == EMPTY_U32) u = 42u;
        u32 g = Q0(u), w = g_s1_r0[perm_s1(g)];
        if (w == EMPTY_U32 || Q0(w) != g) { fprintf(stderr, "FATAL S1 self-test u=%08x\n", u); exit(1); }
    }
    printf("[BUILD] S1 Nested-k5..7 Flat: 16.000 GiB in %.2fs | 1,000,002/1,000,002 PASS! | TOTAL = %.3f GiB\n",
           now_sec() - t0, (NBLK16 * 128.0 + g_s2_nspill * 4.0 + 4294967296.0 * 4.0) / 1073741824.0);
}

/* ==================== Monster #2 Spine, 8 Quads & Zero-Stall Chunk Masks ==================== */
static u32 Av0[22], Av1[22], Ev0[22], Ev1[22], Wv0[18], Wv1[18];
static u32 dA_mod[22], dE_mod[22], dW_mod[18], ds0_11;
static u32 M2_A[22], M2_E[22], M2_G9, M2_S1W14, M2_S1W15, M2_W16, M2_W17;
static const u32 M2_ANC = 0x2877f117u;

typedef struct { u32 e11, a7, c6, g10, w11, rb; } Sib;
typedef struct { u32 g10; u8 top3; int n_sib; Sib sibs[128]; } G10Grp;
/* 8 Quads organized as 4 bit-18 pairs:
   Pair 0: 057acc2b & 057ecc2b (Q1+Q2)
   Pair 1: 04bacc2b & 04becc2b (Q3+Q4)
   Pair 2: 057acc33 & 057ecc33 (Q5+Q6)
   Pair 3: 04bacc33 & 04becc33 (Q7+Q8) */
static const u32 PAIR_LO_A[4] = {0x057acc2bu, 0x04bacc2bu, 0x057acc33u, 0x04bacc33u};
static const u32 PAIR_LO_B[4] = {0x057ecc2bu, 0x04becc2bu, 0x057ecc33u, 0x04becc33u};
static u32 PAIR_G17_A[4], PAIR_G17_B[4];
static G10Grp g_pair_A[4][4], g_pair_B[4][4];
static int g_pair_nA[4], g_pair_nB[4];

/* Fast feasibility check for v across Monster #2's 8-Quad siblings */
static int v_is_active_m2(u32 v, const Sib *all, int nall) {
    u32 a8 = M2_A[8], e12 = M2_E[12];
    for (int i = 0; i < nall; i++) {
        u32 a7 = all[i].a7, e11 = all[i].e11, c6 = all[i].c6, rb = all[i].rb;
        u32 feas = 1u;
        for (int b = 0; b < 32 && feas; b++) {
            int a8b=(a8>>b)&1, a7b=(a7>>b)&1, e12b=(e12>>b)&1, e11b=(e11>>b)&1, c6b=(c6>>b)&1, vb=(v>>b)&1;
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
        if (feas) return 1;
    }
    return 0;
}

/* Precomputed DIRECT-NEON tables (ZERO gather!):
   For each s0 in 0..(2^k-1):
   - w9_base[128]: M2_G9 + v_s (aligned 16B for direct vld1q_u32!)
   - v_val[128]:   v_s
   - act_mask[32]: 4-bit active lane mask for each 4-word aligned NEON chunk c=0..(2^(k-2)-1)!
   - active_chunks[32] + n_chunks: ONLY visit chunks with act_mask[c] != 0! */
typedef struct {
    u32 w9_base[128] __attribute__((aligned(16)));
    u32 v_val[128]   __attribute__((aligned(16)));
    u8  lane_mask[32];
    u8  act_chunks[32];
    int n_chunks;
} ChunkPlan;

static ChunkPlan g_plan5[32], g_plan6[64], g_plan7[128];

static void init_m2_spine(void) {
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

    for (int i = 14; i < 22; i++) M2_A[i] = Av0[i];
    for (int i = 18; i < 22; i++) M2_E[i] = Ev0[i];
    M2_E[17]=0xa87dbd19u; M2_E[16]=0xbc4a3994u; M2_E[15]=0xff00d825u;
    M2_E[14]=0x1e3b4ffdu; M2_E[13]=0x2c210e77u; M2_E[12]=0x95dbb2a8u; /* MONSTER #2! */
    for (int k = 17; k >= 12; k--) M2_A[k-4] = M2_E[k] - M2_A[k] + S0(M2_A[k-1]) + MJ(M2_A[k-1], M2_A[k-2], M2_A[k-3]);
    u32 Wc[18];
    for (int r = 12; r <= 17; r++) {
        int i = r + 4;
        Wc[r] = M2_E[i] - M2_A[i-4] - M2_E[i-4] - S1(M2_E[i-1]) - CH(M2_E[i-1], M2_E[i-2], M2_E[i-3]) - K39[r];
    }
    M2_W16 = Wv0[16]; M2_W17 = Wv0[17];
    M2_S1W14 = s1(Wc[14]); M2_S1W15 = s1(Wc[15]);
    M2_G9 = M2_E[13] - 2u*M2_A[9] + S0(M2_A[8]) - S1(M2_E[12]) - K39[9];
    for (int p = 0; p < 4; p++) {
        PAIR_G17_A[p] = M2_W17 - M2_S1W15 - PAIR_LO_A[p];
        PAIR_G17_B[p] = M2_W17 - M2_S1W15 - PAIR_LO_B[p];
    }

    u32 e13 = M2_E[13], e13_1 = e13 + dE_mod[13], e14 = M2_E[14], e14_1 = e14 + dE_mod[14];
    u32 e12 = M2_E[12], e12_1 = e12 + 0x40000000u;
    u32 req_dCH10 = ((e14_1 - S1(e13_1)) - (e14 - S1(e13))) - dW_mod[10];
    u32 w11_base = M2_E[15] - M2_A[11] - S1(e14) - CH(e14, e13, e12) - K39[11];
    u32 a7_base = S0(M2_A[10]) + MJ(M2_A[10], M2_A[9], M2_A[8]) - M2_A[11];
    u32 a10_m_s0a9 = M2_A[10] - S0(M2_A[9]), g10_base = e14 - M2_A[10] - S1(e13) - K39[10];

    Sib *all = (Sib *)malloc(4096 * sizeof(Sib)); int nall = 0, n8q = 0;
    memset(g_pair_nA, 0, sizeof(g_pair_nA)); memset(g_pair_nB, 0, sizeof(g_pair_nB));
    for (u64 w = 0; w < (1ULL << 32); w++) {
        u32 w11 = (u32)w;
        if ((s0(w11 + dW_mod[11]) - s0(w11)) != ds0_11) continue;
        u32 e11 = w11_base - w11;
        if ((CH(e13_1, e12_1, e11) - CH(e13, e12, e11)) != req_dCH10) continue;
        u32 a7 = e11 + a7_base, c6 = a10_m_s0a9 - MJ(M2_A[9], M2_A[8], a7);
        u32 g10 = g10_base - c6 - CH(e13, e12, e11);
        Sib s = {e11, a7, c6, g10, w11, (e11 >> 30) & 1u};
        all[nall++] = s;
        u32 lo = g10 & 0x0FFFFFFFu;
        for (int p = 0; p < 4; p++) {
            if (lo == PAIR_LO_A[p]) {
                int f = -1; for (int j = 0; j < g_pair_nA[p]; j++) if (g_pair_A[p][j].g10 == g10) { f = j; break; }
                if (f < 0) { f = g_pair_nA[p]++; g_pair_A[p][f].g10 = g10; g_pair_A[p][f].top3 = (u8)(g10 >> 29); g_pair_A[p][f].n_sib = 0; }
                g_pair_A[p][f].sibs[g_pair_A[p][f].n_sib++] = s; n8q++;
            } else if (lo == PAIR_LO_B[p]) {
                int f = -1; for (int j = 0; j < g_pair_nB[p]; j++) if (g_pair_B[p][j].g10 == g10) { f = j; break; }
                if (f < 0) { f = g_pair_nB[p]++; g_pair_B[p][f].g10 = g10; g_pair_B[p][f].top3 = (u8)(g10 >> 29); g_pair_B[p][f].n_sib = 0; }
                g_pair_B[p][f].sibs[g_pair_B[p][f].n_sib++] = s; n8q++;
            }
        }
    }
    printf("[M2-INIT] Monster #2 (E12=0x95dbb2a8, W12=0x%08x): %d total E11s, %d in 8 Quads (groups: %d/%d, %d/%d, %d/%d, %d/%d)\n",
           Wc[12], nall, n8q, g_pair_nA[0], g_pair_nB[0], g_pair_nA[1], g_pair_nB[1],
           g_pair_nA[2], g_pair_nB[2], g_pair_nA[3], g_pair_nB[3]);

    /* Precompute direct-NEON chunk plans for k=5, 6, 7! */
    ChunkPlan *plans[3] = {g_plan5, g_plan6, g_plan7};
    for (int ki = 0; ki < 3; ki++) {
        int k = 5 + ki, N = 1 << k, NC = N >> 2;
        double avg_act = 0, avg_chk = 0;
        for (int s0 = 0; s0 < N; s0++) {
            ChunkPlan *cp = &plans[ki][s0];
            memset(cp, 0, sizeof(*cp));
            u32 p0 = pat_s1_7((u32)s0);
            for (int c = 0; c < NC; c++) {
                u8 lm = 0;
                for (int lane = 0; lane < 4; lane++) {
                    int sr = (c << 2) | lane;
                    u32 v = M2_ANC + p0 - pat_s1_7((u32)sr);
                    cp->v_val[sr] = v;
                    cp->w9_base[sr] = M2_G9 + v;
                    if (v_is_active_m2(v, all, nall)) { lm |= (u8)(1u << lane); avg_act += 1.0; }
                }
                cp->lane_mask[c] = lm;
                if (lm) { cp->act_chunks[cp->n_chunks++] = (u8)c; avg_chk += 1.0; }
            }
        }
        printf("  k=%d (%3d slots = %d line%s): avg active slots = %.2f/%d, active NEON4 chunks = %.2f/%d\n",
               k, N, N/32, N==32?"":"s", avg_act/(double)N, N, avg_chk/(double)N, NC);
    }
    free(all);
}

/* ==================== Fail-Closed Full-Forward Verification & Paired Witness Printer ==================== */
static int g_witness_printed = 0;
static pthread_mutex_t g_wit_mtx = PTHREAD_MUTEX_INITIALIZER;

static int verify_hit_m2(const u32 cv1[8], u32 m0_seed, u32 ei, u32 a0, u32 a1, u32 a2, u32 w0, u32 w1, u32 w2, const Sib *sib, int save_wit, u32 out_W0[16]) {
    u32 A0[22], E0[22], W0[18], W1[18];
    for (int j = 0; j < 4; j++) { A0[3-j]=cv1[j]; E0[3-j]=cv1[4+j]; }
    A0[4]=a0; A0[5]=a1; A0[6]=a2; A0[7]=sib->a7;
    for (int i = 8; i < 22; i++) A0[i] = M2_A[i];
    E0[11]=sib->e11; for (int i = 12; i < 22; i++) E0[i] = M2_E[i];
    W0[0]=w0; W0[1]=w1; W0[2]=w2;
    for (int r = 0; r < 3; r++) {
        int i = r + 4;
        u32 t1 = E0[i-4] + S1(E0[i-1]) + CH(E0[i-1],E0[i-2],E0[i-3]) + K39[r] + W0[r];
        u32 t2 = S0(A0[i-1]) + MJ(A0[i-1],A0[i-2],A0[i-3]);
        E0[i] = A0[i-4] + t1;
        if ((t1 + t2) != A0[i]) return 0;
    }
    for (int r = 3; r <= 6; r++) {
        int i = r + 4;
        E0[i] = A0[i-4] + A0[i] - S0(A0[i-1]) - MJ(A0[i-1],A0[i-2],A0[i-3]);
    }
    for (int r = 3; r < 16; r++) {
        int i = r + 4;
        W0[r] = E0[i] - A0[i-4] - E0[i-4] - S1(E0[i-1]) - CH(E0[i-1],E0[i-2],E0[i-3]) - K39[r];
    }
    for (int i = 0; i < 16; i++) W1[i] = W0[i] + DL16[i];
    for (int i = 16; i < 18; i++) {
        W0[i] = s1(W0[i-2]) + W0[i-7] + s0(W0[i-15]) + W0[i-16];
        W1[i] = s1(W1[i-2]) + W1[i-7] + s0(W1[i-15]) + W1[i-16];
    }
    if (W0[16] != M2_W16 || W0[17] != M2_W17) return 0;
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
    if (save_wit && out_W0) memcpy(out_W0, W0, 64);
    (void)m0_seed; (void)ei;
    return 1;
}

/* ==================== Benchmark Engine ==================== */
typedef struct { int k, n_pairs, pd1, use_hwcv; u32 n_ent; u64 seed; } ModeCfg;
static ModeCfg g_cfg;
static volatile u32 g_next_ent = 0;
static u64 g_tot_a0 = 0, g_tot_hits = 0, g_tot_fail = 0;
static pthread_mutex_t g_stat_mtx = PTHREAD_MUTEX_INITIALIZER;

typedef struct { u32 a0, e0, w0, a1, w1, c2, v; } S2Job;

static inline void check_s2_quad(const u32 cv1[8], u32 m0_seed, u32 ei, const S2Job *jb, u32 g17_base,
                                 const G10Grp *grps, int ngrp, u32 b, u32 b18, u64 *hits, u64 *fail) {
    const Perm16Blk *p = &g_s2_blk[b];
    u32 base_t3 = g17_base >> 29;
    for (int gi = 0; gi < ngrp; gi++) {
        const G10Grp *grp = &grps[gi];
        u32 t3 = (base_t3 - (u32)grp->top3) & 7u;
        u32 slot = b18 | (t3 << 1);
        u32 w2 = p->r0[slot];
        if (w2 == EMPTY_U32) continue;
        u32 a2 = w2 - jb->c2;
        if (inF10(grp->g10 - a2)) {
            int found_in_grp = 0; u32 w_first[16], e11_first = 0, w11_first = 0;
            for (int si = 0; si < grp->n_sib; si++) {
                const Sib *sb = &grp->sibs[si];
                u32 e10 = a2 + sb->c6;
                if (((e10 >> 30) & 1u) != sb->rb) continue;
                if ((MJ(M2_A[8], sb->a7, a2) - CH(M2_E[12], sb->e11, e10)) != jb->v) continue;
                u32 e8 = jb->a0 + M2_A[8] - S0(sb->a7) - MJ(sb->a7, a2, jb->a1);
                u32 e9 = jb->a1 + M2_A[9] - S0(M2_A[8]) - MJ(M2_A[8], sb->a7, a2);
                u32 w8 = M2_E[12] - M2_A[8] - e8 - S1(sb->e11) - CH(sb->e11, e10, e9) - K39[8];
                if (!inF8(w8)) continue;
                u32 cur_w[16];
                if (verify_hit_m2(cv1, m0_seed, ei, jb->a0, jb->a1, a2, jb->w0, jb->w1, w2, sb, !g_witness_printed, cur_w)) {
                    (*hits)++;
                    if (!g_witness_printed) {
                        if (!found_in_grp) { memcpy(w_first, cur_w, 64); e11_first = sb->e11; w11_first = sb->w11; found_in_grp = 1; }
                        else {
                            pthread_mutex_lock(&g_wit_mtx);
                            if (!g_witness_printed) {
                                g_witness_printed = 1;
                                printf("\n  [PAIRED MONSTER #2 STANDARD-IV WITNESSES] M0=[0x%08x, 0x%08x, 0..] g10=0x%08x v=0x%08x\n",
                                       m0_seed, ei, grp->g10, jb->v);
                                printf("    CV1  = [%08x, %08x, %08x, %08x, %08x, %08x, %08x, %08x]\n",
                                       cv1[0],cv1[1],cv1[2],cv1[3],cv1[4],cv1[5],cv1[6],cv1[7]);
                                printf("    M1_A (E11=%08x W11=%08x) = [%08x,%08x,%08x,%08x,%08x,%08x,%08x,%08x, %08x,%08x,%08x,%08x,%08x,%08x,%08x,%08x]\n",
                                       e11_first, w11_first, w_first[0],w_first[1],w_first[2],w_first[3],w_first[4],w_first[5],w_first[6],w_first[7],
                                       w_first[8],w_first[9],w_first[10],w_first[11],w_first[12],w_first[13],w_first[14],w_first[15]);
                                printf("    M1_B (E11=%08x W11=%08x) = [%08x,%08x,%08x,%08x,%08x,%08x,%08x,%08x, %08x,%08x,%08x,%08x,%08x,%08x,%08x,%08x]\n\n",
                                       sb->e11, sb->w11, cur_w[0],cur_w[1],cur_w[2],cur_w[3],cur_w[4],cur_w[5],cur_w[6],cur_w[7],
                                       cur_w[8],cur_w[9],cur_w[10],cur_w[11],cur_w[12],cur_w[13],cur_w[14],cur_w[15]);
                            }
                            pthread_mutex_unlock(&g_wit_mtx);
                        }
                    }
                } else (*fail)++;
            }
        }
        /* Inline overflow roots (99.6% inside THE SAME 128B line!) */
        u8 nb = p->nib[slot>>1]; u32 ec = (slot&1u)?(nb>>4):(nb&0xFu);
        if (ec) {
            u32 off = 0; for (u32 j = 0; j < slot; j++) { u8 x = p->nib[j>>1]; off += (j&1u)?(x>>4):(x&0xFu); }
            for (u32 k = 0; k < ec; k++) {
                u32 idx = off + k;
                u32 w2o = (idx < 13u) ? p->ovf[idx] : g_s2_spill[p->spill_off + (idx - 13u)];
                u32 a2o = w2o - jb->c2;
                if (!inF10(grp->g10 - a2o)) continue;
                for (int si = 0; si < grp->n_sib; si++) {
                    const Sib *sb = &grp->sibs[si];
                    u32 e10 = a2o + sb->c6;
                    if (((e10 >> 30) & 1u) != sb->rb) continue;
                    if ((MJ(M2_A[8], sb->a7, a2o) - CH(M2_E[12], sb->e11, e10)) != jb->v) continue;
                    u32 e8 = jb->a0 + M2_A[8] - S0(sb->a7) - MJ(sb->a7, a2o, jb->a1);
                    u32 e9 = jb->a1 + M2_A[9] - S0(M2_A[8]) - MJ(M2_A[8], sb->a7, a2o);
                    u32 w8 = M2_E[12] - M2_A[8] - e8 - S1(sb->e11) - CH(sb->e11, e10, e9) - K39[8];
                    if (!inF8(w8)) continue;
                    if (verify_hit_m2(cv1, m0_seed, ei, jb->a0, jb->a1, a2o, jb->w0, jb->w1, w2o, sb, 0, NULL)) (*hits)++;
                    else (*fail)++;
                }
            }
        }
    }
}

static void *bench_thr(void *arg) {
    (void)arg;
    const int k = g_cfg.k, npairs = g_cfg.n_pairs, pd1 = g_cfg.pd1, use_hwcv = g_cfg.use_hwcv;
    const u32 nlines = 1u << (k - 5);
    const u32 blk_align = ~(nlines - 1u);
    const u32 s0_mask = (1u << k) - 1u;
    const ChunkPlan *plans = (k == 5) ? g_plan5 : (k == 6) ? g_plan6 : g_plan7;
    const int B = 256;

    u32 a0_arr[256], e0_arr[256], w0_arr[256], w1_off_arr[256], blk_arr[256], s0_arr[256];
    S2Job s2q[2048];
    u64 l_a0 = 0, l_hits = 0, l_fail = 0;

    for (;;) {
        u32 ei = __atomic_fetch_add(&g_next_ent, 1u, __ATOMIC_RELAXED);
        if (ei >= g_cfg.n_ent) break;

        u32 m0[16] = {0}; m0[0] = (u32)g_cfg.seed; m0[1] = ei;
        u32 cv1[8];
        if (use_hwcv) sha256_r39_hw(IV256, m0, cv1);
        else sha256_r39_scalar(IV256, m0, cv1);

        u32 t2_0 = S0(cv1[0]) + MJ(cv1[0], cv1[1], cv1[2]);
        u32 k0 = 0u - t2_0 - cv1[7] - S1(cv1[4]) - CH(cv1[4], cv1[5], cv1[6]) - K39[0];
        u32 g16_c = M2_W16 - M2_S1W14 - M2_G9 - M2_ANC - k0 + cv1[6] + K39[1];
        u32 c2_c = 0u - cv1[5] - K39[2];

        u64 rs = g_cfg.seed ^ ((u64)ei * 0x9e3779b97f4a7c15ULL);
        for (int i = 0; i < B; i++) {
            u32 a0 = (u32)sm64(&rs);
            u32 e0 = a0 + cv1[3] - t2_0;
            u32 f1 = S0(a0) + MJ(a0, cv1[0], cv1[1]) + S1(e0) + CH(e0, cv1[4], cv1[5]);
            u32 idx = perm_s1(g16_c + f1 - a0);
            a0_arr[i] = a0; e0_arr[i] = e0; w0_arr[i] = a0 + k0;
            w1_off_arr[i] = f1 + cv1[6] + K39[1];
            blk_arr[i] = (idx >> 5) & blk_align;
            s0_arr[i]  = idx & s0_mask;
        }
        if (pd1 > 0) {
            for (int p = 0; p < pd1 && p < B; p++) {
                u64 b = blk_arr[p];
                for (u32 l = 0; l < nlines; l++) __builtin_prefetch(g_s1_r0 + ((b + l) << 5), 0, 0);
            }
        }

        int ns2 = 0;
        for (int i = 0; i < B; i++) {
            if (pd1 > 0 && i + pd1 < B) {
                u64 pb = blk_arr[i + pd1];
                for (u32 l = 0; l < nlines; l++) __builtin_prefetch(g_s1_r0 + ((pb + l) << 5), 0, 0);
            }
            const u32 *r0_base = g_s1_r0 + ((u64)blk_arr[i] << 5);
            const ChunkPlan *cp = &plans[s0_arr[i]];
            const u32 w1_off = w1_off_arr[i];
            const uint32x4_t v_w1off = vdupq_n_u32(w1_off);
            const uint32x4_t v_empty = vdupq_n_u32(EMPTY_U32);
            const int nc = cp->n_chunks;
            for (int ci = 0; ci < nc; ci++) {
                u32 c = cp->act_chunks[ci], off = c << 2;
                uint32x4_t vw1 = vld1q_u32(r0_base + off); /* ZERO GATHER! */
                uint32x4_t va1 = vaddq_u32(vw1, v_w1off);
                uint32x4_t vw9 = vsubq_u32(vld1q_u32(cp->w9_base + off), va1);
                u32 m4 = neon_inF9_mask4(vw9) & (u32)cp->lane_mask[c];
                if (__builtin_expect(m4 != 0u, 0)) {
                    uint32x4_t vne = vmvnq_u32(vceqq_u32(vw1, v_empty));
                    u32 ok[4]; vst1q_u32(ok, vne);
                    for (int lane = 0; lane < 4; lane++) {
                        if (((m4 >> lane) & 1u) && ok[lane] && ns2 < 2048) {
                            u32 w1 = r0_base[off + lane], a1 = w1 + w1_off;
                            u32 a0 = a0_arr[i], e0 = e0_arr[i];
                            u32 e1 = cv1[2] + a1 - S0(a0) - MJ(a0, cv1[0], cv1[1]);
                            u32 c2 = c2_c - S0(a1) - MJ(a1, a0, cv1[0]) - S1(e1) - CH(e1, e0, cv1[4]);
                            s2q[ns2++] = (S2Job){a0, e0, w0_arr[i], a1, w1, c2, cp->v_val[off + lane]};
                            u32 cw = c2 + w1;
                            for (int pr = 0; pr < npairs; pr++) {
                                u32 ga = PAIR_G17_A[pr] - cw;
                                __builtin_prefetch(&g_s2_blk[blk_s2(ga)], 0, 0);
                                if (!((ga >> 18) & 1u)) {
                                    u32 gb = PAIR_G17_B[pr] - cw;
                                    __builtin_prefetch(&g_s2_blk[blk_s2(gb)], 0, 0);
                                }
                            }
                        }
                    }
                }
            }
        }

        /* Drain Stage-2 queue (1.5 single-read lines per Quad pair!) */
        for (int q = 0; q < ns2; q++) {
            const S2Job *jb = &s2q[q];
            u32 cw = jb->c2 + jb->w1;
            for (int pr = 0; pr < npairs; pr++) {
                u32 ga = PAIR_G17_A[pr] - cw;
                u32 gb = PAIR_G17_B[pr] - cw;
                u32 ba = blk_s2(ga), b18a = (ga >> 18) & 1u;
                check_s2_quad(cv1, (u32)g_cfg.seed, ei, jb, ga, g_pair_A[pr], g_pair_nA[pr], ba, b18a, &l_hits, &l_fail);
                if (b18a == 1u) {
                    /* 50% case: Quad B sits in THE EXACT SAME 128B cache line ba at bit18=0! */
                    check_s2_quad(cv1, (u32)g_cfg.seed, ei, jb, gb, g_pair_B[pr], g_pair_nB[pr], ba, 0u, &l_hits, &l_fail);
                } else {
                    /* 50% case: Quad B sits in line bb at bit18=1! */
                    check_s2_quad(cv1, (u32)g_cfg.seed, ei, jb, gb, g_pair_B[pr], g_pair_nB[pr], blk_s2(gb), 1u, &l_hits, &l_fail);
                }
            }
        }
        l_a0 += (u64)B;
    }
    pthread_mutex_lock(&g_stat_mtx);
    g_tot_a0 += l_a0; g_tot_hits += l_hits; g_tot_fail += l_fail;
    pthread_mutex_unlock(&g_stat_mtx);
    return NULL;
}

/* ==================== Unthrottled 10-Core Calibration ==================== */
static double g_ns_sc = 0, g_ns_hw = 0;
typedef struct { int tid, hw; u64 n; u32 sink; } CalArg;
static void *cal_thr(void *arg) {
    CalArg *a = (CalArg *)arg;
    u32 msg[16] = {0}, out[8]; u32 s = 0; msg[2] = (u32)a->tid;
    for (u64 i = 0; i < a->n; i++) {
        msg[0] = (u32)i; msg[1] = (u32)(i >> 32);
        if (a->hw) sha256_r39_hw(IV256, msg, out); else sha256_r39_scalar(IV256, msg, out);
        s ^= out[0];
    }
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

static void run_mode(const char *name, int k, int npairs, int pd1, int use_hwcv, u32 n_ent, u64 seed, double exact_T_1r, int nt) {
    g_cfg = (ModeCfg){k, npairs, pd1, use_hwcv, n_ent, seed};
    g_next_ent = 0; g_tot_a0 = g_tot_hits = g_tot_fail = 0;
    double t0 = now_sec();
    pthread_t th[16];
    for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, bench_thr, NULL);
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
    double dt = now_sec() - t0;
    double ns = (dt * 1e9) / (double)g_tot_a0;
    double mps = (double)g_tot_a0 / (dt * 1e6);
    /* Monster #2 8-seed matched c101 SMC from exp_r39_17e: p_tail = 2^-74.3461, 99% LCB = 2^-74.5509 */
    const double PTAIL = 74.3461, PTAIL_LCB = 74.5509;
    double abs_b = 9.807707 + (32.0 - log2(exact_T_1r)) + PTAIL;
    double sc_b  = abs_b + log2(ns / g_ns_sc);
    double hw_b  = abs_b + log2(ns / g_ns_hw);
    double sc_lcb = sc_b + (PTAIL_LCB - PTAIL);
    double hw_lcb = hw_b + (PTAIL_LCB - PTAIL);
    double exp_hits = (double)g_tot_a0 * (9.0/128.0) * (65.0/4096.0) * (exact_T_1r / 4294967296.0);
    printf("  %-30s | %5.2f ns (%6.1f M/s) | ABS 2^%.2f | SC 2^%.2f (LCB 2^%.2f) | HW 2^%.2f (LCB 2^%.2f) | hits=%llu/%llu (exp=%.0f r=%.3f) fail=%llu\n",
           name, ns, mps, abs_b, sc_b, sc_lcb, hw_b, hw_lcb,
           (unsigned long long)g_tot_hits, (unsigned long long)g_tot_hits, exp_hits,
           exp_hits > 0 ? (double)g_tot_hits / exp_hits : 0.0, (unsigned long long)g_tot_fail);
    if (g_tot_fail != 0) { fprintf(stderr, "FATAL FAIL-CLOSED FAILURE!\n"); exit(1); }
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    const int NT = 10;
    printf("==============================================================================================================\n");
    printf("  EXP R39-18h: MONSTER #2 (E12=0x95dbb2a8, 2048 E11s) ZERO-STALL NEON + PERM16-FULL S2 (48.01 GiB, k=5,6,7)\n");
    printf("==============================================================================================================\n");
    calibrate(NT);
    init_m2_spine();
    build_tables(NT);

    printf("\n[WARMUP & PD TUNING on k=5 4Q (184.78M 1R)]...\n");
    run_mode("Warmup k=5 4Q PD=8",  5, 2,  8, 1,  30000, 0x20261220ULL, 184.78e6, NT);
    run_mode("Tune   k=5 4Q PD=0",  5, 2,  0, 0,  80000, 0x20261221ULL, 184.78e6, NT);
    run_mode("Tune   k=5 4Q PD=8",  5, 2,  8, 0,  80000, 0x20261222ULL, 184.78e6, NT);
    run_mode("Tune   k=5 4Q PD=12", 5, 2, 12, 0,  80000, 0x20261223ULL, 184.78e6, NT);

    printf("\n=== LIVE FAIL-CLOSED MONSTER #2 BENCHMARKS ON 10-CORE 64 GiB APPLE M1 MAX (B=256) ===\n");
    run_mode("M2 k=5  2Q (1.5L S2, PD=8)",  5, 1,  8, 0, 120000, 0x20261230ULL, 129.27e6, NT);
    run_mode("M2 k=5  4Q (3.0L S2, PD=8)",  5, 2,  8, 0, 120000, 0x20261231ULL, 184.78e6, NT);
    run_mode("M2 k=5  8Q (6.0L S2, PD=8)",  5, 4,  8, 0, 120000, 0x20261232ULL, 241.15e6, NT);
    run_mode("M2 k=5  8Q (6.0L S2, HW CV)", 5, 4,  8, 1, 120000, 0x20261233ULL, 241.15e6, NT);

    run_mode("M2 k=6a 4Q (3.0L S2, PD=8)",  6, 2,  8, 0, 100000, 0x20261234ULL, 289.35e6, NT);
    run_mode("M2 k=6a 8Q (6.0L S2, PD=8)",  6, 4,  8, 0, 100000, 0x20261235ULL, 376.46e6, NT);
    run_mode("M2 k=6a 8Q (6.0L S2, HW CV)", 6, 4,  8, 1, 100000, 0x20261236ULL, 376.46e6, NT);

    run_mode("M2 k=7  4Q (3.0L S2, PD=8)",  7, 2,  8, 0,  80000, 0x20261237ULL, 453.60e6, NT);
    run_mode("M2 k=7  8Q (6.0L S2, PD=8)",  7, 4,  8, 0,  80000, 0x20261238ULL, 588.28e6, NT);
    run_mode("M2 k=7  8Q (6.0L S2, HW CV)", 7, 4,  8, 1,  80000, 0x20261239ULL, 588.28e6, NT);

    printf("\n[18h] ALL MONSTER #2 MODES COMPLETE — ZERO FAILURES!\n");
    return 0;
}
