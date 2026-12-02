/*
 * exp_r39_17g_monster_q0_exact_and_smc.c — Exact 2^32 Q0-Weighted Stage-1/Stage-2 Audit
 * + Direct Backward-Reconstructed 8-Seed Matched c101 SMC for Monster #1 (E12 = 0x95dfb2a8)!
 *
 * Verifies with ZERO Q0-uniformity approximation:
 *  1. Exact 2^32 Q0-weighted Stage-1 1-root effective |T_line| for:
 *     - Exact-g10 (64 E11s, g10=0xa57acc2b)
 *     - Q1-Only (192 E11s, top-3 bits [29,30,31])
 *     - DoublePerm 1-Line (384 E11s, bits [3,29,30,31]: 100% Q1 + 50% Q2)
 *     - DoublePerm 1.5-Line (384 E11s, 100% Q1 + 100% Q2)
 *     - Single-bucket v* = 0x2827b117 across all 64 exact-g10 / 384 Q1+Q2 / 1024 all-E11 siblings!
 *  2. Exact 8-seed matched c101 SMC (seeds 1001..1008, N=1024, 2^21 rollouts/seed) reconstructing
 *     EVERY 39-step collision back to exact (W1, W2, Q0(W1), Q0(W2)) to directly measure:
 *     - Empirical Stage-1 1-root-flat same_line ratio vs exact Q0 theory
 *     - Empirical Stage-2 bits-[3,29,30,31] same_line ratio vs exact Q0 theory
 *     - Direct SMC total (zero independence heuristic!) for 1-Line, 1.5-Line, and 32G-PureFlat!
 *
 * Build & Run (M3):
 *   clang -O3 -mcpu=apple-m3 -pthread -Wall -Wextra -Werror exp_r39_17g_monster_q0_exact_and_smc.c -lm -o /tmp/r39_17g && /tmp/r39_17g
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
static inline int inF8(u32 w)  { return (s0(w + 0x40000000u) - s0(w)) == 0x087ff000u; }
static inline int inF9(u32 w)  { return (s0(w + 0xf7801000u) - s0(w)) == 0x03010000u; }
static inline int inF10(u32 w) { return (s0(w + 0xc0000000u) - s0(w)) == 0x087ff000u; }

static double now_sec(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (double)ts.tv_sec + 1e-9*(double)ts.tv_nsec; }
static inline u64 sm64(u64 *s) { u64 z=(*s+=0x9e3779b97f4a7c15ULL); z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31); }

typedef struct { u64 s[4]; } Rng;
static inline u64 rotl64(u64 x, int k) { return (x << k) | (x >> (64 - k)); }
static inline u64 rnxt(Rng *r) {
    u64 res = rotl64(r->s[1]*5ULL, 7)*9ULL, t = r->s[1] << 17;
    r->s[2]^=r->s[0]; r->s[3]^=r->s[1]; r->s[1]^=r->s[2]; r->s[0]^=r->s[3]; r->s[2]^=t; r->s[3]=rotl64(r->s[3], 45);
    return res;
}
static inline u32 r32(Rng *r) { return (u32)(rnxt(r) >> 32); }
static void seed_rng(Rng *r, u64 sd) { for (int i=0; i<4; i++) r->s[i] = sm64(&sd); }

typedef struct { u32 A[2][43], E[2][43], W[2][40]; } St;
#define AA(s,m,i) ((s)->A[m][(i)+4])
#define EE(s,m,i) ((s)->E[m][(i)+4])
static void step_r(St *s, int i) {
    for (int m=0; m<2; m++) {
        u32 a=AA(s,m,i-1),b=AA(s,m,i-2),c=AA(s,m,i-3),d=AA(s,m,i-4);
        u32 e=EE(s,m,i-1),f=EE(s,m,i-2),g=EE(s,m,i-3),h=EE(s,m,i-4);
        u32 T1=h+S1(e)+CH(e,f,g)+K39[i]+s->W[m][i];
        EE(s,m,i)=d+T1; AA(s,m,i)=T1+S0(a)+MJ(a,b,c);
    }
}
static void sched_r(St *s, int i) { for (int m=0; m<2; m++) s->W[m][i]=s1(s->W[m][i-2])+s->W[m][i-7]+s0(s->W[m][i-15])+s->W[m][i-16]; }

static u32 Av0[22], Av1[22], Ev0[22], Ev1[22], Wv0[18], Wv1[18], dA_mod[22], dE_mod[22], dW_mod[18], ds0_11;
static u32 g_A0[22], g_E0[22], g_W0[18];
static const u32 MASK_S1 = (1u<<14)|(1u<<17)|(1u<<20)|(1u<<22)|(1u<<23);
static const u32 MASK_S2 = (1u<<3)|(1u<<29)|(1u<<30)|(1u<<31);
static const u32 V_ANC   = 0x2827b117u;

static void init_v2_and_monster(void) {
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

    for (int i=14; i<22; i++) g_A0[i]=Av0[i]; for (int i=18; i<22; i++) g_E0[i]=Ev0[i];
    g_E0[17]=0xa87dbd19u; g_E0[16]=0xbc4a3994u; g_E0[15]=0xff00d825u; g_E0[14]=0x1e3b4ffdu; g_E0[13]=0x2c210e77u; g_E0[12]=0x95dfb2a8u;
    for (int idx=17; idx>=12; idx--) g_A0[idx-4]=g_E0[idx]-g_A0[idx]+S0(g_A0[idx-1])+MJ(g_A0[idx-1],g_A0[idx-2],g_A0[idx-3]);
    for (int r=12; r<=17; r++) { int i=r+4; g_W0[r]=g_E0[i]-g_A0[i-4]-g_E0[i-4]-S1(g_E0[i-1])-CH(g_E0[i-1],g_E0[i-2],g_E0[i-3])-K39[r]; }
}

/* Exact Q0 table K(g) in 2 GiB packed nibbles + exact Q0-weighted same_line counts for all 243 dvs! */
static uint8_t *g_K = NULL, *g_tmpK = NULL;
static inline u32 get_K(u32 g) { uint8_t b=g_K[g>>1]; return (g&1u)?(u32)(b>>4):(u32)(b&0xFu); }
static u32 g_dvs[243]; static int g_ndv = 0;
static u64 g_q0_full[243], g_q0_1r[243];
static u64 g_s2_q0_b3_full = 0, g_s2_q0_b3_1r = 0; /* exact Q0 check for g17 -> g17 - 8! */

typedef struct { int tid, nt; u64 f[243], r1[243], b3f, b3r; } Q0Arg;
static void *q0_cnt_thr(void *arg) {
    Q0Arg *a=(Q0Arg*)arg; u64 lo=((u64)a->tid*(1ULL<<32))/(u64)a->nt, hi=((u64)(a->tid+1)*(1ULL<<32))/(u64)a->nt;
    for (u64 u=lo; u<hi; u++) __atomic_fetch_add(&g_tmpK[Q0((u32)u)], 1u, __ATOMIC_RELAXED);
    return NULL;
}
static void *q0_sl_thr(void *arg) {
    Q0Arg *a=(Q0Arg*)arg; memset(a->f,0,sizeof(a->f)); memset(a->r1,0,sizeof(a->r1)); a->b3f=a->b3r=0;
    u64 lo=((u64)a->tid*(1ULL<<32))/(u64)a->nt, hi=((u64)(a->tid+1)*(1ULL<<32))/(u64)a->nt;
    const u32 nm1 = ~MASK_S1, nm2 = ~MASK_S2;
    for (u64 g = lo; g < hi; g++) {
        u32 k = get_K((u32)g); if (!k) continue;
        u32 gu = (u32)g;
        if ((((gu + 8u) ^ gu) & nm2) == 0u) { a->b3f += k; a->b3r += 1ULL; }
        for (int j=0; j<g_ndv; j++) {
            if ((((gu + g_dvs[j]) ^ gu) & nm1) == 0u) { a->f[j] += k; a->r1[j] += 1ULL; }
        }
    }
    return NULL;
}

/* Split-DP */
static const int F10_LO[7]={2,3,9,10,13,14,15}, F10_HI[7]={16,19,20,26,27,30,31};
static uint8_t g_f10_lut[128][128]; static int g_lbi[16], g_hbi[32];
static void init_f10_lut(void) {
    for (int i=0; i<16; i++) g_lbi[i]=-1; for (int i=0; i<32; i++) g_hbi[i]=-1;
    for (int j=0; j<7; j++) { g_lbi[F10_LO[j]]=j; g_hbi[F10_HI[j]]=j; }
    for (int li=0; li<128; li++) { u32 wl=0; for (int j=0; j<7; j++) if ((li>>j)&1) wl|=(1u<<F10_LO[j]);
        for (int hi=0; hi<128; hi++) { u32 w=wl; for (int j=0; j<7; j++) if ((hi>>j)&1) w|=(1u<<F10_HI[j]); g_f10_lut[li][hi]=inF10(w)?1u:0u; } }
}
static u64 exact_T_split_dp(u32 a8, u32 a7, u32 e12, u32 e11, u32 c6, u32 g10, u32 vt, u32 rb) {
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

typedef struct { u32 e11, a7, c6, g10, w11, rb; u64 exact_vstar; double q0_full, q0_1r, pool_sum; } Sib;
static Sib g_sibs[2048]; static int g_nsib = 0;

static u32 *g_F11 = NULL; static u64 g_nF11 = 0;
typedef struct { int tid, nt; u32 *b; u64 c, cap; } F11Arg;
static void *f11_thr(void *arg) {
    F11Arg *a=(F11Arg*)arg; u64 lo=((u64)a->tid*(1ULL<<32))/(u64)a->nt, hi=((u64)(a->tid+1)*(1ULL<<32))/(u64)a->nt;
    a->cap=1<<17; a->b=(u32*)malloc(a->cap*4); a->c=0; const u32 dw11=dW_mod[11], ds11=ds0_11;
    for (u64 w=lo; w<hi; w++) { u32 x=(u32)w; if ((s0(x+dw11)-s0(x))==ds11) {
        if (a->c==a->cap) { a->cap*=2; a->b=(u32*)realloc(a->b,a->cap*4); } a->b[a->c++]=x; } }
    return NULL;
}

typedef struct { int tid, nt; } EArg;
static void *eval_sib_thr(void *arg) {
    EArg *ea=(EArg*)arg; u32 a8=g_A0[8], e12=g_E0[12];
    for (int i=ea->tid; i<g_nsib; i+=ea->nt) {
        Sib *s=&g_sibs[i];
        s->exact_vstar = exact_T_split_dp(a8, s->a7, e12, s->e11, s->c6, s->g10, V_ANC, s->rb);
        double sf=0, sr=0, ps=0;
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
            if (tv) {
                ps += (double)tv;
                sf += (double)tv * ((double)g_q0_full[d] / 4294967296.0);
                sr += (double)tv * ((double)g_q0_1r[d]   / 4294967296.0);
            }
        }
        s->pool_sum = ps; s->q0_full = sf; s->q0_1r = sr;
    }
    return NULL;
}

/* Direct backward-reconstructed 8-seed c101 SMC verifying Stage-1 & Stage-2 exact Q0 transfer! */
static const u32 MA_M[6]={0x40000000u,0,0,0,0,0}, MA_V[6]={0x40000000u,0,0,0,0,0}, MA_D[6]={0x40000000u,0,0,0,0,0};
static const u32 ME_M[6]={0x80829c01u,0x00080020u,0x03010000u,0,0x40000000u,0x40000000u};
static const u32 ME_V[6]={0x00020000u,0x00080000u,0x03010000u,0,0x40000000u,0x00000000u};
static const u32 ME_D[6]={0x00000000u,0x00080020u,0x03010000u,0,0x40000000u,0x00000000u};
static inline int check_lin18(const St *s, u32 ax, u32 ex) {
    u32 a17=AA(s,0,17), e17=EE(s,0,17);
    if ((((a17>>16)^(ax>>16))&1)!=0) return 0; if ((((a17>>24)^(ax>>24))&1)!=0) return 0;
    if ((((a17>>26)^(ax>>26))&1)!=0) return 0; if ((((a17>>30)^(ax>>30))&1)!=0) return 0;
    if ((((ax>>10)^(a17>>21))&1)!=0) return 0; if ((((ax>>7)^(ax>>19))&1)!=1) return 0;
    if ((((ax>>9)^(ax>>18))&1)!=1) return 0;  if ((((e17>>5)^(ex>>5))&1)!=0) return 0;
    if ((((e17>>19)^(ex>>19))&1)!=0) return 0; return 1;
}
static u32 pat8[4096], pat9[4096]; static int n_pat8=0, n_pat9=0;
static St g_st_start;
typedef struct { u32 w10, w11, dv1, is_q2; } PItem;
static PItem g_pool[131072]; static u64 g_npool = 0;

typedef struct { u64 seed; double q_unw, q_1line, q_15line, q_flat32; u64 succ; } SmcArg;
static void *smc_thr(void *arg) {
    SmcArg *jb=(SmcArg*)arg; const int N=1024; Rng rng; seed_rng(&rng, jb->seed);
    St *cur=(St*)malloc(N*sizeof(St)), *nx=(St*)malloc(N*sizeof(St));
    for (int i=0; i<N; i++) cur[i]=g_st_start;
    double lv[6]={0};
    u32 *p_CE0=(u32*)malloc(N*4),*p_CE1=(u32*)malloc(N*4),*p_CA0=(u32*)malloc(N*4),*p_CA1=(u32*)malloc(N*4),*p_dsch=(u32*)malloc(N*4);
    for (int r=18; r<=23; r++) {
        int ri=r-18;
        for (int i=0; i<N; i++) {
            St *s=&cur[i];
            u32 dsch=(s1(s->W[1][r-2])+s->W[1][r-7]+s0(s->W[1][r-15])+s->W[1][r-16])-(s1(s->W[0][r-2])+s->W[0][r-7]+s0(s->W[0][r-15])+s->W[0][r-16]);
            p_dsch[i]=dsch;
            u32 T1_0=EE(s,0,r-4)+S1(EE(s,0,r-1))+CH(EE(s,0,r-1),EE(s,0,r-2),EE(s,0,r-3))+K39[r];
            u32 T1_1=EE(s,1,r-4)+S1(EE(s,1,r-1))+CH(EE(s,1,r-1),EE(s,1,r-2),EE(s,1,r-3))+K39[r];
            u32 T2_0=S0(AA(s,0,r-1))+MJ(AA(s,0,r-1),AA(s,0,r-2),AA(s,0,r-3));
            u32 T2_1=S0(AA(s,1,r-1))+MJ(AA(s,1,r-1),AA(s,1,r-2),AA(s,1,r-3));
            p_CE0[i]=AA(s,0,r-4)+T1_0; p_CE1[i]=AA(s,1,r-4)+T1_1+dsch;
            p_CA0[i]=T1_0+T2_0;        p_CA1[i]=T1_1+T2_1+dsch;
        }
        int got=0; u64 tries=0;
        while (got<N) {
            tries++; int idx=(int)(rnxt(&rng)%(u64)N); if (p_dsch[idx]!=0) continue;
            u32 ex=(r32(&rng)&~ME_M[ri])|ME_V[ri], wx=ex-p_CE0[idx], ey=p_CE1[idx]+wx;
            if ((ex^ey)!=ME_D[ri]) continue;
            u32 ax=p_CA0[idx]+wx, ay=p_CA1[idx]+wx;
            if ((ax&MA_M[ri])!=MA_V[ri] || (ax^ay)!=MA_D[ri]) continue;
            if (r==18 && !check_lin18(&cur[idx], ax, ex)) continue;
            if (r<23) {
                int nr=r+1; St *s=&cur[idx];
                u32 dsch_nx=(s1(s->W[1][nr-2])+s->W[1][nr-7]+s0(s->W[1][nr-15])+s->W[1][nr-16])-(s1(s->W[0][nr-2])+s->W[0][nr-7]+s0(s->W[0][nr-15])+s->W[0][nr-16]);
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
            St s=cur[idx]; s.W[0][r]=wx; s.W[1][r]=wx; EE(&s,0,r)=ex; EE(&s,1,r)=ey; AA(&s,0,r)=ax; AA(&s,1,r)=ay; nx[got++]=s;
        }
        lv[ri]=log2((double)(N-1)/(double)(tries-1))-(double)__builtin_popcount(ME_M[ri]);
        St *tmp=cur; cur=nx; nx=tmp;
    }
    free(p_CE0); free(p_CE1); free(p_CA0); free(p_CA1); free(p_dsch);
    u64 prop=(u64)N*2048ULL, succ=0;
    double w_1line=0.0, w_15line=0.0, w_flat32=0.0;
    const u32 M8=0xCC19E60Cu, M9=0xF9983C0Fu, nm1=~MASK_S1, nm2=~MASK_S2;
    for (u64 k=0; k<prop; k++) {
        St s=cur[k%(u64)N];
        u32 w8=pat8[rnxt(&rng)%(u64)n_pat8]|(r32(&rng)&~M8), w9=pat9[rnxt(&rng)%(u64)n_pat9]|(r32(&rng)&~M9);
        PItem it=g_pool[rnxt(&rng)%g_npool];
        s.W[0][8]=w8; s.W[1][8]=w8+0x40000000u; s.W[0][9]=w9; s.W[1][9]=w9+0xf7801000u;
        s.W[0][10]=it.w10; s.W[1][10]=it.w10+0xc0000000u; s.W[0][11]=it.w11; s.W[1][11]=it.w11+dW_mod[11];
        for (int r=24; r<39; r++) { sched_r(&s,r); step_r(&s,r); }
        int eq=1; for (int i=35; i<39; i++) if (AA(&s,0,i)!=AA(&s,1,i)||EE(&s,0,i)!=EE(&s,1,i)) { eq=0; break; }
        if (eq) {
            succ++;
            /* EXACT backward reconstruction of BOTH W1 and W2! */
            u32 W0[18]; for (int r=8; r<=17; r++) W0[r]=s.W[0][r];
            W0[7]=s.W[0][23]-s1(s.W[0][21])-W0[16]-s0(W0[8]);
            W0[6]=s.W[0][22]-s1(s.W[0][20])-W0[15]-s0(W0[7]);
            W0[5]=s.W[0][21]-s1(s.W[0][19])-W0[14]-s0(W0[6]);
            W0[4]=s.W[0][20]-s1(s.W[0][18])-W0[13]-s0(W0[5]);
            W0[3]=s.W[0][19]-s1(W0[17])    -W0[12]-s0(W0[4]);
            W0[2]=s.W[0][18]-s1(W0[16])    -W0[11]-s0(W0[3]);
            W0[1]=W0[17]    -s1(W0[15])    -W0[10]-s0(W0[2]);
            u32 g1 = Q0(W0[1]), g2 = Q0(W0[2]);
            u32 k1 = get_K(g1), k2 = get_K(g2);
            if ((((g1 + it.dv1) ^ g1) & nm1) == 0u) {
                double p1 = 1.0 / (double)k1;
                w_15line += p1; /* 1.5-Line covers 100% of Q1 and 100% of Q2 with full S2 roots! */
                int s2_ok = (!it.is_q2) || ((((g2 + 8u) ^ g2) & nm2) == 0u);
                if (s2_ok) {
                    w_1line  += p1;
                    w_flat32 += p1 / (double)k2;
                }
            }
        }
    }
    double p_pref = exp2(lv[0]+lv[1]+lv[2]+lv[3]+lv[4]+lv[5]);
    jb->succ = succ;
    jb->q_unw    = p_pref * ((double)succ / (double)prop);
    jb->q_1line  = p_pref * (w_1line  / (double)prop);
    jb->q_15line = p_pref * (w_15line / (double)prop);
    jb->q_flat32 = p_pref * (w_flat32 / (double)prop);
    free(cur); free(nx); return NULL;
}

int main(void) {
    int nt = 8; double t0 = now_sec();
    init_v2_and_monster(); init_f10_lut();
    const int b5[5] = {14, 17, 20, 22, 23};
    for (int m=0; m<243; m++) {
        int t=m; u32 dv=0;
        for (int j=0; j<5; j++) { int d=(t%3)-1; t/=3; if (d==1) dv+=(1u<<b5[j]); else if (d==-1) dv-=(1u<<b5[j]); }
        int dup=0; for (int i=0; i<g_ndv; i++) if (g_dvs[i]==dv) { dup=1; break; }
        if (!dup) g_dvs[g_ndv++]=dv;
    }

    /* Part 1: Exact 2^32 Q0 multiplicity + exact Q0-weighted Stage-1 & Stage-2 same_line counts */
    pthread_t th[16]; Q0Arg qa[16];
    g_tmpK = (uint8_t*)calloc(1ULL<<32, 1); g_K = (uint8_t*)malloc(1ULL<<31);
    for (int t=0; t<nt; t++) { qa[t].tid=t; qa[t].nt=nt; pthread_create(&th[t], NULL, q0_cnt_thr, &qa[t]); }
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);
    for (u64 i=0; i<(1ULL<<31); i++) g_K[i] = (uint8_t)((g_tmpK[2*i]&0xFu)|((g_tmpK[2*i+1]&0xFu)<<4));
    free(g_tmpK); g_tmpK = NULL;
    for (int t=0; t<nt; t++) { qa[t].tid=t; qa[t].nt=nt; pthread_create(&th[t], NULL, q0_sl_thr, &qa[t]); }
    for (int t=0; t<nt; t++) {
        pthread_join(th[t], NULL);
        g_s2_q0_b3_full += qa[t].b3f; g_s2_q0_b3_1r += qa[t].b3r;
        for (int j=0; j<g_ndv; j++) { g_q0_full[j]+=qa[t].f[j]; g_q0_1r[j]+=qa[t].r1[j]; }
    }
    double p_b3_full = (double)g_s2_q0_b3_full / 4294967296.0;
    double p_b3_1r   = (double)g_s2_q0_b3_1r   / 4294967296.0;
    printf("[17g] Exact 2^32 Q0 audit in %.2fs | Stage-2 (+8) Q0_full=%.6f (unif 0.500000), Q0_1r=%.6f (unif 0.316836)\n",
           now_sec()-t0, p_b3_full, p_b3_1r);

    /* Part 2: Exact 2^32 split-DP across all 1024 E11 siblings weighted by EXACT Q0! */
    F11Arg fa[16];
    for (int t=0; t<nt; t++) { fa[t]=(F11Arg){t,nt,NULL,0,0}; pthread_create(&th[t], NULL, f11_thr, &fa[t]); }
    for (int t=0; t<nt; t++) { pthread_join(th[t], NULL); g_nF11+=fa[t].c; }
    g_F11=(u32*)malloc(g_nF11*4); u64 p=0; for (int t=0; t<nt; t++) { memcpy(g_F11+p,fa[t].b,fa[t].c*4); p+=fa[t].c; free(fa[t].b); }
    u32 e12=g_E0[12], e12_1=e12+0x40000000u, e13=g_E0[13], e13_1=e13+dE_mod[13], e14=g_E0[14], e14_1=e14+dE_mod[14], a8=g_A0[8];
    u32 w11_base=g_E0[15]-g_A0[11]-S1(e14)-CH(e14,e13,e12)-K39[11];
    u32 req_dCH10=((e14_1-S1(e13_1))-(e14-S1(e13)))-dW_mod[10];
    for (u64 i=0; i<g_nF11; i++) {
        u32 w11=g_F11[i], e11=w11_base-w11;
        if ((CH(e13_1,e12_1,e11)-CH(e13,e12,e11))!=req_dCH10) continue;
        u32 a7=e11-g_A0[11]+S0(g_A0[10])+MJ(g_A0[10],g_A0[9],a8);
        u32 c6=g_A0[10]-S0(g_A0[9])-MJ(g_A0[9],a8,a7);
        u32 g10=e14-g_A0[10]-c6-S1(e13)-CH(e13,e12,e11)-K39[10];
        g_sibs[g_nsib++]=(Sib){e11,a7,c6,g10,w11,(e11>>30)&1u,0,0,0,0};
    }
    free(g_F11);
    EArg ea[16];
    for (int t=0; t<nt; t++) { ea[t]=(EArg){t,nt}; pthread_create(&th[t], NULL, eval_sib_thr, &ea[t]); }
    for (int t=0; t<nt; t++) pthread_join(th[t], NULL);

    u64 vstar_g10=0, vstar_q12=0, vstar_all=0;
    double g10_1r=0, q1_1r=0, q2_1r=0, q1_full=0, q2_full=0, pool_q12=0;
    for (int i=0; i<g_nsib; i++) {
        vstar_all += g_sibs[i].exact_vstar;
        u32 lo = g_sibs[i].g10 & 0x0FFFFFFFu;
        if (g_sibs[i].g10 == 0xa57acc2bu) { vstar_g10 += g_sibs[i].exact_vstar; g10_1r += g_sibs[i].q0_1r; }
        if (lo == 0x057acc2bu) { vstar_q12 += g_sibs[i].exact_vstar; q1_full += g_sibs[i].q0_full; q1_1r += g_sibs[i].q0_1r; pool_q12 += g_sibs[i].pool_sum; }
        if (lo == 0x057acc33u) { vstar_q12 += g_sibs[i].exact_vstar; q2_full += g_sibs[i].q0_full; q2_1r += g_sibs[i].q0_1r; pool_q12 += g_sibs[i].pool_sum; }
    }
    double exact_1line_1r  = q1_1r + q2_1r * p_b3_full;
    double exact_15line_1r = q1_1r + q2_1r;
    double exact_flat32    = q1_1r * (1.0 - 1573363668.0/4294967296.0) + q2_1r * p_b3_1r;
    printf("\n=== EXACT 2^32 Q0-WEIGHTED MASSES (MONSTER #1 E12=0x95dfb2a8) ===\n");
    printf("  Single-bucket v*=0x2827b117 : exact-g10 (64 E11s)=%llu | Q1+Q2=%llu | All 1024=%llu\n",
           (unsigned long long)vstar_g10, (unsigned long long)vstar_q12, (unsigned long long)vstar_all);
    printf("  Exact-g10 (64 E11s)  Q0_1r  : %.0f\n", g10_1r);
    printf("  Q1-Only  (192 E11s)  Q0_1r  : %.0f (Q0_full=%.0f)\n", q1_1r, q1_full);
    printf("  1-Line   (384 E11s)  Q0_1r  : %.0f\n", exact_1line_1r);
    printf("  1.5-Line (384 E11s)  Q0_1r  : %.0f (Q0_full=%.0f)\n", exact_15line_1r, q1_full+q2_full);
    printf("  32G-Flat (384 E11s)  Q0_1r2 : %.0f\n", exact_flat32);

    /* Part 3: Direct Backward-Reconstructed 8-seed c101 SMC over Q1+Q2! */
    const u32 M8=0xCC19E60Cu, M9=0xF9983C0Fu; int b8[32], nb8=0, b9[32], nb9=0;
    for (int b=0; b<32; b++) { if ((M8>>b)&1u) b8[nb8++]=b; if ((M9>>b)&1u) b9[nb9++]=b; }
    for (u32 i=0; i<(1u<<nb8); i++) { u32 w=0; for (int j=0; j<nb8; j++) if ((i>>j)&1u) w|=(1u<<b8[j]); if (inF8(w)) pat8[n_pat8++]=w; }
    for (u32 i=0; i<(1u<<nb9); i++) { u32 w=0; for (int j=0; j<nb9; j++) if ((i>>j)&1u) w|=(1u<<b9[j]); if (inF9(w)) pat9[n_pat9++]=w; }
    memset(&g_st_start, 0, sizeof(St));
    for (int i=0; i<22; i++) {
        g_st_start.A[0][i]=Av0[i]; g_st_start.A[1][i]=Av1[i];
        g_st_start.E[0][i]=(i>=14&&i<=15)?g_E0[i]:Ev0[i]; g_st_start.E[1][i]=(i>=14&&i<=15)?(g_E0[i]+dE_mod[i]):Ev1[i];
    }
    for (int r=0; r<18; r++) { g_st_start.W[0][r]=Wv0[r]; g_st_start.W[1][r]=Wv1[r]; }
    g_st_start.W[0][11]=g_sibs[0].w11; g_st_start.W[1][11]=g_sibs[0].w11+dW_mod[11];
    for (int r=12; r<=17; r++) { g_st_start.W[0][r]=g_W0[r]; g_st_start.W[1][r]=g_W0[r]+dW_mod[r]; }

    /* Sample uniform (sib, a2) from Q1+Q2 pool (weighted by pool_sum) */
    u64 rs = 0x20261201CAFEULL; g_npool = 0;
    for (int i=0; i<g_nsib && g_npool < 130000; i++) {
        u32 lo = g_sibs[i].g10 & 0x0FFFFFFFu;
        if (lo != 0x057acc2bu && lo != 0x057acc33u) continue;
        if (g_sibs[i].pool_sum < 100000.0) continue;
        int want = (int)llround(65536.0 * (g_sibs[i].pool_sum / pool_q12));
        if (want < 1) continue;
        int got = 0; u32 is_q2 = (lo == 0x057acc33u) ? 1u : 0u;
        while (got < want && g_npool < 130000) {
            u32 a2=(u32)sm64(&rs), e10=a2+g_sibs[i].c6;
            if (((e10>>30)&1u)!=g_sibs[i].rb) continue;
            u32 w10=g_sibs[i].g10-a2; if (!inF10(w10)) continue;
            u32 v=MJ(a8,g_sibs[i].a7,a2)-CH(e12,g_sibs[i].e11,e10), dv=v-V_ANC;
            int found=0; for (int d=0; d<g_ndv; d++) if (g_dvs[d]==dv) { found=1; break; }
            if (!found) continue;
            g_pool[g_npool++] = (PItem){w10, g_sibs[i].w11, dv, is_q2}; got++;
        }
    }
    SmcArg ja[8];
    for (int s=0; s<8; s++) { ja[s]=(SmcArg){1001ULL+(u64)s,0,0,0,0,0}; pthread_create(&th[s], NULL, smc_thr, &ja[s]); }
    double mu=0, m1=0, m15=0, mf=0; u64 ts=0;
    for (int s=0; s<8; s++) { pthread_join(th[s], NULL); mu+=ja[s].q_unw; m1+=ja[s].q_1line; m15+=ja[s].q_15line; mf+=ja[s].q_flat32; ts+=ja[s].succ; }
    mu/=8.0; m1/=8.0; m15/=8.0; mf/=8.0;
    double vu=0, v1=0, v15=0, vf=0;
    for (int s=0; s<8; s++) {
        vu+=(ja[s].q_unw-mu)*(ja[s].q_unw-mu); v1+=(ja[s].q_1line-m1)*(ja[s].q_1line-m1);
        v15+=(ja[s].q_15line-m15)*(ja[s].q_15line-m15); vf+=(ja[s].q_flat32-mf)*(ja[s].q_flat32-mf);
    }
    const double t99 = 2.99795, pf = (9.0/128.0)*(65.0/4096.0)*(pool_q12/4294967296.0);
    double lcb_u = mu - t99*sqrt(vu/7.0)/sqrt(8.0);
    double lcb_1 = m1 - t99*sqrt(v1/7.0)/sqrt(8.0);
    double lcb_15= m15- t99*sqrt(v15/7.0)/sqrt(8.0);
    double lcb_f = mf - t99*sqrt(vf/7.0)/sqrt(8.0);
    printf("\n=== DIRECT BACKWARD-RECONSTRUCTED 8-SEED SMC (MONSTER #1 Q1+Q2, %llu colls) ===\n", (unsigned long long)ts);
    printf("  Unweighted p_tail(E_filt)   : 2^%.4f (99%% LCB 2^%.4f)\n", log2(mu), log2(lcb_u));
    printf("  1-Line   transfer emp/th    : %.6f vs %.6f (ratio=%.4f) -> DIRECT ABS = 2^%.4f (LCB 2^%.4f)\n",
           m1/mu, exact_1line_1r/pool_q12, (m1/mu)/(exact_1line_1r/pool_q12), -log2(pf*m1), -log2(pf*lcb_1));
    printf("  1.5-Line transfer emp/th    : %.6f vs %.6f (ratio=%.4f) -> DIRECT ABS = 2^%.4f (LCB 2^%.4f)\n",
           m15/mu, exact_15line_1r/pool_q12, (m15/mu)/(exact_15line_1r/pool_q12), -log2(pf*m15), -log2(pf*lcb_15));
    printf("  32G-Flat transfer emp/th    : %.6f vs %.6f (ratio=%.4f) -> DIRECT ABS = 2^%.4f (LCB 2^%.4f)\n",
           mf/mu, exact_flat32/pool_q12, (mf/mu)/(exact_flat32/pool_q12), -log2(pf*mf), -log2(pf*lcb_f));

    free(g_K);
    printf("\n[17g] Total runtime: %.2fs\n", now_sec() - t0);
    return 0;
}
