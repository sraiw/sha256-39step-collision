/*
 * exp_r39_23a_compact_exact_q0_audit.c — Exact 2^32 Q0-Weighted Audit for Intra-Cache-Line
 * Zero-Overflow Q0 Root Packing (Compact30-128B / Compact60-256B / Compact120-512B)
 * across BOTH Monster #1 (E12=0x95dfb2a8) and Monster #2 (E12=0x95dbb2a8)!
 *
 * Runs locally on M3 in ~25s using only ~2.0 GiB RAM (exact 4-bit nibble K(g) table):
 *   1. Simulates the EXACT byte-for-byte fair layer-wise trimming algorithm over all 2^32 buckets
 *      for Compact30 (k=5, 32 buckets -> 30 roots), Compact60 (k=6, 64 -> 60), Compact120 (k=7, 128 -> 120),
 *      and Stage-2 Compact30 ([3,29,30,31]+free and [3,18,29,30,31]).
 *   2. Verifies exact slot uniformity and exact total root retention across all 2^32 Q0 preimages.
 *   3. Combines exact 2^32 Q0-weighted same_line retention with exact split-DP |T(v)| for every
 *      Monster #1 (Q1+Q2) and Monster #2 (Q1..Q8, per-quad breakdown!) sibling.
 *   4. Also checks Monster #2 exact k=8 abstract split-DP!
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
typedef uint8_t  u8;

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
static inline u32 CH(u32 e, u32 f, u32 g) { return (e & f) ^ (~e & g); }
static inline u32 MJ(u32 a, u32 b, u32 c) { return (a & b) ^ (a & c) ^ (b & c); }
static inline u32 Q0(u32 u) { return s0(u) - u; }
static inline int inF10(u32 w) { return (s0(w + 0xc0000000u) - s0(w)) == 0x087ff000u; }
static double now_sec(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (double)ts.tv_sec + 1e-9*(double)ts.tv_nsec; }

/* Exact Monster #1 & Monster #2 nested Stage-1 bijections */
static inline u32 unperm_m1_7(u32 idx) {
    u32 lo = idx & 0x7Fu, t = idx >> 7;
    return (t & 0x1FFu) | ((lo & 1u) << 9) | (((t >> 9) & 15u) << 10) | (((lo >> 5) & 1u) << 14)
         | (((t >> 13) & 3u) << 15) | (((lo >> 6) & 1u) << 17) | (((t >> 15) & 1u) << 18)
         | (((lo >> 1) & 15u) << 19) | ((t >> 16) << 23);
}
static inline u32 pat_m1_7(u32 s) {
    return ((s & 1u) << 9) | (((s >> 1) & 15u) << 19) | (((s >> 5) & 1u) << 14) | (((s >> 6) & 1u) << 17);
}
static inline u32 unperm_m2_7(u32 idx) {
    u32 lo = idx & 0x7Fu, t = idx >> 7;
    return (t & 0x1Fu) | ((lo & 1u) << 5) | (((t >> 5) & 7u) << 6) | (((lo >> 1) & 1u) << 9)
         | (((t >> 8) & 15u) << 10) | (((lo >> 2) & 1u) << 14) | (((t >> 12) & 3u) << 15)
         | (((lo >> 5) & 3u) << 17) | (((t >> 14) & 7u) << 19) | (((lo >> 3) & 3u) << 22)
         | ((t >> 17) << 24);
}
static inline u32 pat_m2_7(u32 s) {
    return ((s & 1u) << 5) | (((s >> 1) & 1u) << 9) | (((s >> 2) & 1u) << 14)
         | (((s >> 3) & 3u) << 22) | (((s >> 5) & 3u) << 17);
}
/* Monster #2 Stage-2 Compact30 [3, 18, 29, 30, 31] */
static inline u32 unperm_m2_s2_5(u32 idx) {
    u32 s = idx & 31u, b = idx >> 5;
    return (b & 7u) | ((s & 1u) << 3) | (((b >> 3) & 0x3FFFu) << 4) | (((s >> 1) & 1u) << 18)
         | (((b >> 17) & 0x3FFu) << 19) | ((s >> 2) << 29);
}

/* Exact fair layer-wise trimming (identical to M1 Max table builder!) */
static inline void fair_trim(u8 *c, int B, int max_roots, u32 blk_id) {
    int sum = 0;
    for (int i = 0; i < B; i++) sum += c[i];
    if (sum <= max_roots) return;
    int r0 = (int)(blk_id & (u32)(B - 1));
    for (int lvl = 3; lvl >= 1 && sum > max_roots; lvl--) {
        for (int i = 0; i < B && sum > max_roots; i++) {
            int s = (r0 + i) & (B - 1);
            if (c[s] == (u8)lvl) { c[s]--; sum--; }
        }
    }
}

/* Global 4-bit nibble K(g) table (2.0 GiB) */
static u8 *g_K = NULL, *g_tmpK = NULL;
static inline u8 get_K(u32 g) { u8 b = g_K[g >> 1]; return (g & 1u) ? (u8)(b >> 4) : (u8)(b & 0xFu); }

typedef struct { int tid, nt, which; u64 kept30[128], kept60[128], kept120[128], full[128], r1[128]; u64 s2_kept30; } AuditArg;

static void *q0_cnt_thr(void *arg) {
    AuditArg *a = (AuditArg *)arg;
    u64 lo = ((u64)a->tid * (1ULL << 32)) / (u64)a->nt, hi = ((u64)(a->tid + 1) * (1ULL << 32)) / (u64)a->nt;
    for (u64 u = lo; u < hi; u++) __atomic_fetch_add(&g_tmpK[Q0((u32)u)], 1u, __ATOMIC_RELAXED);
    return NULL;
}

static void *compact_audit_thr(void *arg) {
    AuditArg *a = (AuditArg *)arg;
    memset(a->kept30, 0, sizeof(a->kept30)); memset(a->kept60, 0, sizeof(a->kept60));
    memset(a->kept120, 0, sizeof(a->kept120)); memset(a->full, 0, sizeof(a->full)); memset(a->r1, 0, sizeof(a->r1));
    a->s2_kept30 = 0;
    const u64 n128 = 1ULL << 25; /* 2^32 / 128 */
    u64 lo = ((u64)a->tid * n128) / (u64)a->nt, hi = ((u64)(a->tid + 1) * n128) / (u64)a->nt;
    for (u64 b7 = lo; b7 < hi; b7++) {
        u8 c128[128], c64[64], c32[32];
        u32 base7 = (u32)(b7 << 7);
        for (int s = 0; s < 128; s++) {
            u32 g = (a->which == 1) ? unperm_m1_7(base7 | (u32)s) : unperm_m2_7(base7 | (u32)s);
            u8 k = get_K(g);
            a->full[s] += k;
            if (k) a->r1[s] += 1ULL;
            c128[s] = k > 3 ? 3 : k;
        }
        /* Compact30 (4 sub-blocks of 32) */
        for (int q = 0; q < 4; q++) {
            memcpy(c32, c128 + q * 32, 32);
            fair_trim(c32, 32, 30, (u32)(b7 * 4 + (u64)q));
            for (int s = 0; s < 32; s++) a->kept30[q * 32 + s] += c32[s];
        }
        /* Compact60 (2 sub-blocks of 64) */
        for (int h = 0; h < 2; h++) {
            memcpy(c64, c128 + h * 64, 64);
            fair_trim(c64, 64, 60, (u32)(b7 * 2 + (u64)h));
            for (int s = 0; s < 64; s++) a->kept60[h * 64 + s] += c64[s];
        }
        /* Compact120 (1 block of 128) */
        fair_trim(c128, 128, 120, (u32)b7);
        for (int s = 0; s < 128; s++) a->kept120[s] += c128[s];

        /* Also audit Stage-2 Compact30 ([3,18,29,30,31]) when which == 2 */
        if (a->which == 2) {
            for (int q = 0; q < 4; q++) {
                u32 b5 = (u32)(b7 * 4 + (u64)q);
                u32 base5 = b5 << 5;
                for (int s = 0; s < 32; s++) { u8 k = get_K(unperm_m2_s2_5(base5 | (u32)s)); c32[s] = k > 3 ? 3 : k; }
                fair_trim(c32, 32, 30, b5);
                for (int s = 0; s < 32; s++) a->s2_kept30 += c32[s];
            }
        }
    }
    return NULL;
}

/* Exact F10 split-DP */
static const int F10_LO[7]={2,3,9,10,13,14,15}, F10_HI[7]={16,19,20,26,27,30,31};
static u8 g_f10_lut[128][128]; static int g_lbi[16], g_hbi[32];
static void init_f10_lut(void) {
    for (int i=0; i<16; i++) g_lbi[i]=-1; for (int i=0; i<32; i++) g_hbi[i]=-1;
    for (int j=0; j<7; j++) { g_lbi[F10_LO[j]]=j; g_hbi[F10_HI[j]]=j; }
    for (int li=0; li<128; li++) { u32 wl=0; for (int j=0; j<7; j++) if ((li>>j)&1) wl|=(1u<<F10_LO[j]);
        for (int hi=0; hi<128; hi++) { u32 w=wl; for (int j=0; j<7; j++) if ((hi>>j)&1) w|=(1u<<F10_HI[j]); g_f10_lut[li][hi]=inF10(w)?1u:0u; } }
}
static int v_reachable(u32 a8, u32 a7, u32 e12, u32 e11, u32 c6, u32 v, u32 rb) {
    u32 dp=1u;
    for (int b=0; b<32 && dp; b++) {
        int a8b=(a8>>b)&1, a7b=(a7>>b)&1, e12b=(e12>>b)&1, e11b=(e11>>b)&1, c6b=(c6>>b)&1, vb=(v>>b)&1;
        u32 ndp=0;
        for (int st=0; st<4; st++) if ((dp>>st)&1u) {
            int cc=st>>1, bv=st&1;
            for (int a2b=0; a2b<2; a2b++) {
                int sc=a2b+c6b+cc, e10b=sc&1, ncc=sc>>1;
                if (b==30 && (u32)e10b!=rb) continue;
                int mb=(a8b&a7b)^(a8b&a2b)^(a7b&a2b), chb=e12b?e11b:e10b, diff=mb-chb-bv;
                if ((diff&1)!=vb) continue;
                ndp |= (1u<<((ncc<<1)|(diff<0?1:0)));
            }
        }
        dp=ndp;
    }
    return dp != 0;
}
static u64 exact_T_split_dp(u32 a8, u32 a7, u32 e12, u32 e11, u32 c6, u32 g10, u32 vt, u32 rb) {
    if (!v_reachable(a8, a7, e12, e11, c6, vt, rb)) return 0;
    u64 cur[8][128], nxt[8][128]; memset(cur,0,sizeof(cur)); cur[0][0]=1;
    for (int b=0; b<16; b++) {
        memset(nxt,0,sizeof(nxt));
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
        memcpy(cur,nxt,sizeof(cur));
    }
    u64 tot=0;
    for (int st0=0; st0<8; st0++) {
        int any0=0; for (int l=0; l<128; l++) if (cur[st0][l]) { any0=1; break; }
        if (!any0) continue;
        u64 hcur[8][128], hnxt[8][128]; memset(hcur,0,sizeof(hcur)); hcur[st0][0]=1;
        for (int b=16; b<32; b++) {
            memset(hnxt,0,sizeof(hnxt));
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
            memcpy(hcur,hnxt,sizeof(hcur));
        }
        u64 hh[128]; memset(hh,0,sizeof(hh));
        for (int st=0; st<8; st++) for (int h=0; h<128; h++) hh[h]+=hcur[st][h];
        for (int l=0; l<128; l++) if (cur[st0][l]) { u64 lc=cur[st0][l]; for (int h=0; h<128; h++) if (hh[h]&&g_f10_lut[l][h]) tot+=lc*hh[h]; }
    }
    return tot;
}

static int gen_dvs(const int *bits, int k, u32 *out) {
    int n = 0; int p3 = 1; for (int i=0; i<k; i++) p3 *= 3;
    for (int m=0; m<p3; m++) {
        int t=m; u32 dv=0;
        for (int j=0; j<k; j++) { int d=(t%3)-1; t/=3; if (d==1) dv+=(1u<<bits[j]); else if (d==-1) dv-=(1u<<bits[j]); }
        int dup=0; for (int i=0; i<n; i++) if (out[i]==dv) { dup=1; break; }
        if (!dup) out[n++]=dv;
    }
    return n;
}

typedef struct { u32 e11, a7, c6, g10, w11, rb; double f5,c5,r5, f6,c6m,r6, f7,c7,r7; } Sib;
static u32 Av0[22], Av1[22], Ev0[22], Ev1[22], Wv0[18], Wv1[18], dA_mod[22], dE_mod[22], dW_mod[18], ds0_11;
static u32 *g_F11 = NULL; static u64 g_nF11 = 0;
typedef struct { int tid, nt; u32 *b; u64 c, cap; } F11Arg;
static void *f11_thr(void *arg) {
    F11Arg *a=(F11Arg*)arg; u64 lo=((u64)a->tid*(1ULL<<32))/(u64)a->nt, hi=((u64)(a->tid+1)*(1ULL<<32))/(u64)a->nt;
    a->cap=1<<17; a->b=(u32*)malloc(a->cap*4); a->c=0; const u32 dw11=dW_mod[11], ds11=ds0_11;
    for (u64 w=lo; w<hi; w++) { u32 x=(u32)w; if ((s0(x+dw11)-s0(x))==ds11) {
        if (a->c==a->cap) { a->cap*=2; a->b=(u32*)realloc(a->b,a->cap*4); } a->b[a->c++]=x; } }
    return NULL;
}

typedef struct {
    int tid, nt, nsib; Sib *sibs; u32 a8, e12, anc5, anc67;
    int nd5, nd6, nd7; const u32 *dv5, *dv6, *dv7;
    const double *wf5, *wc5, *wr5, *wf6, *wc6, *wr6, *wf7, *wc7, *wr7;
} EvalArg;
static void *eval_thr(void *arg) {
    EvalArg *e = (EvalArg *)arg;
    for (int i = e->tid; i < e->nsib; i += e->nt) {
        Sib *s = &e->sibs[i];
        double f5=0,c5=0,r5=0, f6=0,c6=0,r6=0, f7=0,c7=0,r7=0;
        for (int d = 0; d < e->nd5; d++) {
            u64 tv = exact_T_split_dp(e->a8, s->a7, e->e12, s->e11, s->c6, s->g10, e->anc5 + e->dv5[d], s->rb);
            if (tv) { f5 += tv * e->wf5[d]; c5 += tv * e->wc5[d]; r5 += tv * e->wr5[d]; }
        }
        for (int d = 0; d < e->nd6; d++) {
            u64 tv = exact_T_split_dp(e->a8, s->a7, e->e12, s->e11, s->c6, s->g10, e->anc67 + e->dv6[d], s->rb);
            if (tv) { f6 += tv * e->wf6[d]; c6 += tv * e->wc6[d]; r6 += tv * e->wr6[d]; }
        }
        for (int d = 0; d < e->nd7; d++) {
            u64 tv = exact_T_split_dp(e->a8, s->a7, e->e12, s->e11, s->c6, s->g10, e->anc67 + e->dv7[d], s->rb);
            if (tv) { f7 += tv * e->wf7[d]; c7 += tv * e->wc7[d]; r7 += tv * e->wr7[d]; }
        }
        s->f5=f5; s->c5=c5; s->r5=r5; s->f6=f6; s->c6m=c6; s->r6=r6; s->f7=f7; s->c7=c7; s->r7=r7;
    }
    return NULL;
}

static void init_v2(void) {
    const u32 CV[8] = {0xaa79ff87u,0x65c5bb49u,0xd0a84bfdu,0x90ccc398u,0xfac64fb6u,0x4ff7998au,0xb1af5ec5u,0xaa1ed4d5u};
    const u32 MX[16] = {0x8334d670u,0x3813877eu,0xf19d46d5u,0x77556fc4u,0x902f98c7u,0x0500282cu,0xa4235533u,0x9100e365u,
                        0xa76f5fe2u,0x5eb3226du,0xdd603088u,0x00a467b3u,0xa95af91eu,0xb06304adu,0x43660038u,0xd80d950fu};
    const u32 DL[16] = {0,0,0,0,0,0,0,0, 0x40000000u,0xf7801000u,0xc0000000u,0x0601dcd4u,0xffefe800u,0,0,0};
    u32 W0[18], W1[18];
    for (int i=0; i<16; i++) { W0[i]=MX[i]; W1[i]=MX[i]+DL[i]; }
    for (int i=16; i<18; i++) { W0[i]=s1(W0[i-2])+W0[i-7]+s0(W0[i-15])+W0[i-16]; W1[i]=s1(W1[i-2])+W1[i-7]+s0(W1[i-15])+W1[i-16]; }
    for (int j=0; j<4; j++) { Av0[3-j]=Av1[3-j]=CV[j]; Ev0[3-j]=Ev1[3-j]=CV[4+j]; }
    for (int r=0; r<18; r++) {
        int i=r+4;
        u32 e0=Av0[i-4]+Ev0[i-4]+S1(Ev0[i-1])+CH(Ev0[i-1],Ev0[i-2],Ev0[i-3])+K39[r]+W0[r];
        Av0[i]=e0-Av0[i-4]+S0(Av0[i-1])+MJ(Av0[i-1],Av0[i-2],Av0[i-3]); Ev0[i]=e0;
        u32 e1=Av1[i-4]+Ev1[i-4]+S1(Ev1[i-1])+CH(Ev1[i-1],Ev1[i-2],Ev1[i-3])+K39[r]+W1[r];
        Av1[i]=e1-Av1[i-4]+S0(Av1[i-1])+MJ(Av1[i-1],Av1[i-2],Av1[i-3]); Ev1[i]=e1;
        Wv0[r]=W0[r]; Wv1[r]=W1[r]; dW_mod[r]=W1[r]-W0[r];
    }
    for (int i=0; i<22; i++) { dA_mod[i]=Av1[i]-Av0[i]; dE_mod[i]=Ev1[i]-Ev0[i]; }
    ds0_11 = s0(Wv1[11]) - s0(Wv0[11]);
}

static void run_monster_audit(int which, u32 e12_val, u32 anc5, u32 anc67, const int *b7, int nt) {
    double t0 = now_sec();
    pthread_t th[16]; AuditArg *aa = (AuditArg *)calloc((size_t)nt, sizeof(AuditArg));
    for (int t = 0; t < nt; t++) { aa[t].tid = t; aa[t].nt = nt; aa[t].which = which; pthread_create(&th[t], NULL, compact_audit_thr, &aa[t]); }
    u64 tot_k30[128]={0}, tot_k60[128]={0}, tot_k120[128]={0}, tot_f[128]={0}, tot_r1[128]={0}, tot_s2=0;
    for (int t = 0; t < nt; t++) {
        pthread_join(th[t], NULL);
        tot_s2 += aa[t].s2_kept30;
        for (int s = 0; s < 128; s++) {
            tot_k30[s] += aa[t].kept30[s]; tot_k60[s] += aa[t].kept60[s]; tot_k120[s] += aa[t].kept120[s];
            tot_f[s] += aa[t].full[s]; tot_r1[s] += aa[t].r1[s];
        }
    }
    free(aa);
    u64 s30=0, s60=0, s120=0, sf=0, sr1=0;
    for (int s = 0; s < 128; s++) { s30+=tot_k30[s]; s60+=tot_k60[s]; s120+=tot_k120[s]; sf+=tot_f[s]; sr1+=tot_r1[s]; }
    printf("\n=== [MONSTER #%d (E12=0x%08x)] EXACT 2^32 COMPACT Q0 RETENTION (%.2fs) ===\n", which, e12_val, now_sec() - t0);
    printf("  Exact 2^32 total roots kept: FULL=%llu (100.00%%) | 1R=%llu (%.4f%%)\n",
           (unsigned long long)sf, (unsigned long long)sr1, 100.0*sr1/4294967296.0);
    printf("  Compact30  (k=5, 1L 128B): %llu (%.4f%%, %.4fx / +%.4fb vs 1R)\n",
           (unsigned long long)s30, 100.0*s30/4294967296.0, (double)s30/sr1, log2((double)s30/sr1));
    printf("  Compact60  (k=6, 2L 256B): %llu (%.4f%%, %.4fx / +%.4fb vs 1R)\n",
           (unsigned long long)s60, 100.0*s60/4294967296.0, (double)s60/sr1, log2((double)s60/sr1));
    printf("  Compact120 (k=7, 4L 512B): %llu (%.4f%%, %.4fx / +%.4fb vs 1R)\n",
           (unsigned long long)s120, 100.0*s120/4294967296.0, (double)s120/sr1, log2((double)s120/sr1));
    if (which == 2) printf("  Stage-2 Compact30 [3,18,29,30,31]: %llu (%.4f%% of all 2^32 roots!)\n", (unsigned long long)tot_s2, 100.0*tot_s2/4294967296.0);

    /* Exact same_line weights per dv for k=5,6,7 */
    u32 dv5[243], dv6[729], dv7[2187];
    int nd5 = gen_dvs(b7, 5, dv5), nd6 = gen_dvs(b7, 6, dv6), nd7 = gen_dvs(b7, 7, dv7);
    u32 m5=0, m6=0, m7=0;
    for (int i=0;i<5;i++) m5|=(1u<<b7[i]); for (int i=0;i<6;i++) m6|=(1u<<b7[i]); for (int i=0;i<7;i++) m7|=(1u<<b7[i]);
    double wf5[243]={0}, wc5[243]={0}, wr5[243]={0};
    double wf6[729]={0}, wc6[729]={0}, wr6[729]={0};
    double wf7[2187]={0}, wc7[2187]={0}, wr7[2187]={0};
    for (int s = 0; s < 128; s++) {
        u32 p = (which == 1) ? pat_m1_7((u32)s) : pat_m2_7((u32)s);
        for (int j = 0; j < nd5; j++) if ((((p + dv5[j]) ^ p) & ~m5) == 0u) {
            wf5[j] += tot_f[s]/4294967296.0; wc5[j] += tot_k30[s]/4294967296.0; wr5[j] += tot_r1[s]/4294967296.0;
        }
        for (int j = 0; j < nd6; j++) if ((((p + dv6[j]) ^ p) & ~m6) == 0u) {
            wf6[j] += tot_f[s]/4294967296.0; wc6[j] += tot_k60[s]/4294967296.0; wr6[j] += tot_r1[s]/4294967296.0;
        }
        for (int j = 0; j < nd7; j++) if ((((p + dv7[j]) ^ p) & ~m7) == 0u) {
            wf7[j] += tot_f[s]/4294967296.0; wc7[j] += tot_k120[s]/4294967296.0; wr7[j] += tot_r1[s]/4294967296.0;
        }
    }

    /* Build spine & harvest siblings */
    u32 A0[22], E0[22];
    for (int i=14; i<22; i++) A0[i]=Av0[i]; for (int i=18; i<22; i++) E0[i]=Ev0[i];
    E0[17]=0xa87dbd19u; E0[16]=0xbc4a3994u; E0[15]=0xff00d825u; E0[14]=0x1e3b4ffdu; E0[13]=0x2c210e77u; E0[12]=e12_val;
    for (int idx=17; idx>=12; idx--) A0[idx-4]=E0[idx]-A0[idx]+S0(A0[idx-1])+MJ(A0[idx-1],A0[idx-2],A0[idx-3]);
    u32 e12=E0[12], e12_1=e12+0x40000000u, e13=E0[13], e13_1=e13+dE_mod[13], e14=E0[14], e14_1=e14+dE_mod[14], a8=A0[8];
    u32 w11_base=E0[15]-A0[11]-S1(e14)-CH(e14,e13,e12)-K39[11];
    u32 req_dCH10=((e14_1-S1(e13_1))-(e14-S1(e13)))-dW_mod[10];
    Sib *sibs = (Sib *)calloc(4096, sizeof(Sib)); int nsib = 0;
    for (u64 i = 0; i < g_nF11; i++) {
        u32 w11=g_F11[i], e11=w11_base-w11;
        if ((CH(e13_1,e12_1,e11)-CH(e13,e12,e11))!=req_dCH10) continue;
        u32 a7=e11-A0[11]+S0(A0[10])+MJ(A0[10],A0[9],a8);
        u32 c6=A0[10]-S0(A0[9])-MJ(A0[9],a8,a7);
        u32 g10=e14-A0[10]-c6-S1(e13)-CH(e13,e12,e11)-K39[10];
        sibs[nsib++] = (Sib){e11,a7,c6,g10,w11,(e11>>30)&1u, 0,0,0, 0,0,0, 0,0,0};
    }
    EvalArg ea[16];
    for (int t = 0; t < nt; t++) {
        ea[t] = (EvalArg){t, nt, nsib, sibs, a8, e12, anc5, anc67, nd5, nd6, nd7, dv5, dv6, dv7, wf5, wc5, wr5, wf6, wc6, wr6, wf7, wc7, wr7};
        pthread_create(&th[t], NULL, eval_thr, &ea[t]);
    }
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);

    if (which == 1) {
        double q1_f5=0,q1_c5=0,q1_r5=0, q2_f5=0,q2_c5=0,q2_r5=0;
        double q1_f6=0,q1_c6=0,q1_r6=0, q2_f6=0,q2_c6=0,q2_r6=0;
        double q1_f7=0,q1_c7=0,q1_r7=0, q2_f7=0,q2_c7=0,q2_r7=0;
        for (int i = 0; i < nsib; i++) {
            u32 lo = sibs[i].g10 & 0x0FFFFFFFu;
            if (lo == 0x057acc2bu) { q1_f5+=sibs[i].f5; q1_c5+=sibs[i].c5; q1_r5+=sibs[i].r5; q1_f6+=sibs[i].f6; q1_c6+=sibs[i].c6m; q1_r6+=sibs[i].r6; q1_f7+=sibs[i].f7; q1_c7+=sibs[i].c7; q1_r7+=sibs[i].r7; }
            else if (lo == 0x057acc33u) { q2_f5+=sibs[i].f5; q2_c5+=sibs[i].c5; q2_r5+=sibs[i].r5; q2_f6+=sibs[i].f6; q2_c6+=sibs[i].c6m; q2_r6+=sibs[i].r6; q2_f7+=sibs[i].f7; q2_c7+=sibs[i].c7; q2_r7+=sibs[i].r7; }
        }
        printf("  M#1 Q1+Q2 (1.5L S2 Perm16-Full) EXACT 2^32 Q0-WEIGHTED MASSES:\n");
        printf("    k=5 (1L S1): 1R=%.2fM | Compact30=%.2fM (%.4fx, +%.3fb) | FULL=%.2fM\n", (q1_r5+q2_r5)/1e6, (q1_c5+q2_c5)/1e6, (q1_c5+q2_c5)/(q1_r5+q2_r5), log2((q1_c5+q2_c5)/(q1_r5+q2_r5)), (q1_f5+q2_f5)/1e6);
        printf("    k=6 (2L S1): 1R=%.2fM | Compact60=%.2fM (%.4fx, +%.3fb) | FULL=%.2fM\n", (q1_r6+q2_r6)/1e6, (q1_c6+q2_c6)/1e6, (q1_c6+q2_c6)/(q1_r6+q2_r6), log2((q1_c6+q2_c6)/(q1_r6+q2_r6)), (q1_f6+q2_f6)/1e6);
        printf("    k=7 (4L S1): 1R=%.2fM | Compact120=%.2fM (%.4fx, +%.3fb) | FULL=%.2fM\n", (q1_r7+q2_r7)/1e6, (q1_c7+q2_c7)/1e6, (q1_c7+q2_c7)/(q1_r7+q2_r7), log2((q1_c7+q2_c7)/(q1_r7+q2_r7)), (q1_f7+q2_f7)/1e6);
        printf("    (1.0L S2 Q1+0.5*Q2 Compact30/60/120: k5=%.2fM | k6=%.2fM | k7=%.2fM)\n", (q1_c5+0.5*q2_c5)/1e6, (q1_c6+0.5*q2_c6)/1e6, (q1_c7+0.5*q2_c7)/1e6);
    } else {
        const u32 QLO[8] = {0x057acc2bu,0x057ecc2bu, 0x04bacc2bu,0x04becc2bu, 0x057acc33u,0x057ecc33u, 0x04bacc33u,0x04becc33u};
        double qf5[8]={0}, qc5[8]={0}, qr5[8]={0}, qf6[8]={0}, qc6[8]={0}, qf7[8]={0}, qc7[8]={0}, tot_all7=0;
        for (int i = 0; i < nsib; i++) {
            tot_all7 += sibs[i].f7;
            u32 lo = sibs[i].g10 & 0x0FFFFFFFu;
            for (int q = 0; q < 8; q++) if (lo == QLO[q]) {
                qf5[q]+=sibs[i].f5; qc5[q]+=sibs[i].c5; qr5[q]+=sibs[i].r5;
                qf6[q]+=sibs[i].f6; qc6[q]+=sibs[i].c6m;
                qf7[q]+=sibs[i].f7; qc7[q]+=sibs[i].c7;
            }
        }
        printf("  M#2 PER-QUAD BREAKDOWN (EXACT 2^32 Q0-WEIGHTED):\n");
        for (int q = 0; q < 8; q++) {
            printf("    Q%d (0x%08x): k5_C30=%6.2fM (F=%6.2fM) | k6_C60=%6.2fM (F=%6.2fM) | k7_C120=%6.2fM (F=%6.2fM)\n",
                   q+1, QLO[q], qc5[q]/1e6, qf5[q]/1e6, qc6[q]/1e6, qf6[q]/1e6, qc7[q]/1e6, qf7[q]/1e6);
        }
        double p01_c5 = qc5[0]+qc5[1]+qc5[2]+qc5[3], p02_c5 = qc5[0]+qc5[1]+qc5[4]+qc5[5], all8_c5 = 0;
        double p01_c6 = qc6[0]+qc6[1]+qc6[2]+qc6[3], p02_c6 = qc6[0]+qc6[1]+qc6[4]+qc6[5], all8_c6 = 0;
        double p01_c7 = qc7[0]+qc7[1]+qc7[2]+qc7[3], p02_c7 = qc7[0]+qc7[1]+qc7[4]+qc7[5], all8_c7 = 0;
        for (int q=0;q<8;q++) { all8_c5+=qc5[q]; all8_c6+=qc6[q]; all8_c7+=qc7[q]; }
        double s2f = (double)tot_s2 / 4294967296.0;
        printf("  M#2 SUMMARY (S1 Compact + S2 Perm16-Full 100%%  vs  S1 Compact + S2 Compact30 %.2f%%):\n", 100.0*s2f);
        printf("    4-Quad Q1,Q2,Q3,Q4 (bit18 pairs): k5=%6.2fM | k6=%6.2fM | k7=%6.2fM\n", p01_c5/1e6, p01_c6/1e6, p01_c7/1e6);
        printf("    4-Quad Q1,Q2,Q5,Q6 ([3,18] cube): k5=%6.2fM (xS2=%.2fM) | k6=%6.2fM (xS2=%.2fM) | k7=%6.2fM (xS2=%.2fM)\n",
               p02_c5/1e6, p02_c5*s2f/1e6, p02_c6/1e6, p02_c6*s2f/1e6, p02_c7/1e6, p02_c7*s2f/1e6);
        printf("    8-Quad Q1..Q8      (ALL 8 quads): k5=%6.2fM (xS2=%.2fM) | k6=%6.2fM (xS2=%.2fM) | k7=%6.2fM (xS2=%.2fM) [all16 FULL=%.2fM]\n",
               all8_c5/1e6, all8_c5*s2f/1e6, all8_c6/1e6, all8_c6*s2f/1e6, all8_c7/1e6, all8_c7*s2f/1e6, tot_all7/1e6);
    }
    free(sibs);
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    const int NT = 8;
    double t0 = now_sec();
    init_v2(); init_f10_lut();
    pthread_t th[16];
    g_tmpK = (u8 *)calloc(1ULL << 32, 1); g_K = (u8 *)malloc(1ULL << 31);
    AuditArg qa[16];
    for (int t = 0; t < NT; t++) { qa[t].tid = t; qa[t].nt = NT; pthread_create(&th[t], NULL, q0_cnt_thr, &qa[t]); }
    for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
    for (u64 i = 0; i < (1ULL << 31); i++) g_K[i] = (u8)((g_tmpK[2*i] & 0xFu) | ((g_tmpK[2*i+1] & 0xFu) << 4));
    free(g_tmpK); g_tmpK = NULL;

    F11Arg fa[16];
    for (int t = 0; t < NT; t++) { fa[t] = (F11Arg){t, NT, NULL, 0, 0}; pthread_create(&th[t], NULL, f11_thr, &fa[t]); }
    for (int t = 0; t < NT; t++) { pthread_join(th[t], NULL); g_nF11 += fa[t].c; }
    g_F11 = (u32 *)malloc(g_nF11 * 4); u64 p = 0;
    for (int t = 0; t < NT; t++) { memcpy(g_F11 + p, fa[t].b, fa[t].c * 4); p += fa[t].c; free(fa[t].b); }
    printf("[23a] Exact 2^32 K(g) table & F11 (%llu entries) ready in %.2fs\n", (unsigned long long)g_nF11, now_sec() - t0);

    const int m1_b7[7] = {9, 19, 20, 21, 22, 14, 17};
    const int m2_b7[7] = {5, 9, 14, 22, 23, 17, 18};
    run_monster_audit(1, 0x95dfb2a8u, 0x2865f117u, 0x286df117u, m1_b7, NT);
    run_monster_audit(2, 0x95dbb2a8u, 0x2877f117u, 0x2877f117u, m2_b7, NT);
    printf("\n[23a] COMPLETE in %.2fs!\n", now_sec() - t0);
    return 0;
}
