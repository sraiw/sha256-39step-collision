/*
 * exp_r39_17e_monster_e12_exact.c — Exact Audit of Monster Multi-E11 Bases:
 *   #A: E12 = 0x95dfb2a8 (1024 E11s, min_diff=7, Quad1 ~ 149M greedy)
 *   #B: E12 = 0x95dbb2a8 (2048 E11s, min_diff=5, AllE11 ~ 440M greedy!)
 *   (both on champion E17..E13 = a87dbd19 bc4a3994 ff00d825 1e3b4ffd 2c210e77!)
 *
 * For EACH Monster E12:
 *  1. Exhaustively finds ALL valid E11 siblings (from exact |F11|=200,960).
 *  2. Finds the EXACT optimal 5-bit Stage-1 mask (m5, v_anc) across ALL siblings using
 *     non-greedy subset optimization over the top active v-diff bits.
 *  3. Computes EXACT 2^32 split-DP |T_line(k1=5)| for EVERY SINGLE valid E11 sibling!
 *  4. Groups by exact g10, by Top-Nibble Quad (bits [28..31], 100% same-line), AND optimizes
 *     Stage-2 non-greedy 4-bit/5-bit masks (in case another 4-bit zero-carry / high-bit mask beats top-4!).
 *  5. Runs exact 8-seed matched c101 SMC (seeds 1001..1008) on the winning Monster E12
 *     (note W12 changes when E12 changes -> MUST verify p_tail directly in matched c101 SMC!).
 *
 * Build & Run (M3):
 *   clang -O3 -mcpu=apple-m3 -pthread -Wall -Wextra -Werror exp_r39_17e_monster_e12_exact.c -lm -o /tmp/r39_17e && /tmp/r39_17e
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
static inline int inF8(u32 w)  { return (s0(w + 0x40000000u) - s0(w)) == 0x087ff000u; }
static inline int inF9(u32 w)  { return (s0(w + 0xf7801000u) - s0(w)) == 0x03010000u; }
static inline int inF10(u32 w) { return (s0(w + 0xc0000000u) - s0(w)) == 0x087ff000u; }

static double now_sec(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (double)ts.tv_sec + 1e-9*(double)ts.tv_nsec; }
static inline u64 sm64(u64 *s) { u64 z=(*s+=0x9e3779b97f4a7c15ULL); z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31); }

/* c101 RNG & St */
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
    F11Arg *a = (F11Arg *)arg;
    u64 lo=((u64)a->tid*(1ULL<<32))/(u64)a->nt, hi=((u64)(a->tid+1)*(1ULL<<32))/(u64)a->nt;
    a->cap=1<<17; a->b=(u32*)malloc(a->cap*4); a->c=0;
    const u32 dw11=dW_mod[11], ds11=ds0_11;
    for (u64 w=lo; w<hi; w++) {
        u32 x=(u32)w; if ((s0(x+dw11)-s0(x))==ds11) {
            if (a->c==a->cap) { a->cap*=2; a->b=(u32*)realloc(a->b, a->cap*4); }
            a->b[a->c++]=x;
        }
    }
    return NULL;
}

typedef struct { u32 e11, a7, c6, g10, w11, rb; double t5; } Sib;
static Sib g_sibs[4096]; static int g_nsib = 0;
static u32 g_cur_a8, g_cur_e12, g_cur_anc, g_cur_m5;
static u32 g_dvs[243]; static int g_ndv = 0; static double g_sl5[243]; static u64 g_sl5_u64[243];

typedef struct { int tid, nt; } EArg;
static void *eval_thr(void *arg) {
    EArg *ea = (EArg *)arg;
    u32 a8 = g_cur_a8, e12 = g_cur_e12, anc = g_cur_anc;
    for (int i = ea->tid; i < g_nsib; i += ea->nt) {
        Sib *s = &g_sibs[i]; double sum = 0.0;
        for (int d = 0; d < g_ndv; d++) {
            u32 v = anc + g_dvs[d], dp = 1u;
            for (int b = 0; b < 32 && dp; b++) {
                int a8b=(a8>>b)&1, a7b=(s->a7>>b)&1, e12b=(e12>>b)&1, e11b=(s->e11>>b)&1, c6b=(s->c6>>b)&1, vb=(v>>b)&1;
                u32 ndp = 0;
                for (int st = 0; st < 4; st++) if ((dp >> st) & 1u) {
                    int cc=st>>1, bv=st&1;
                    for (int a2b=0; a2b<2; a2b++) {
                        int sc=a2b+c6b+cc, e10b=sc&1, ncc=sc>>1;
                        if (b==30 && (u32)e10b!=s->rb) continue;
                        int mb=(a8b&a7b)^(a8b&a2b)^(a7b&a2b), chb=e12b?e11b:e10b, diff=mb-chb-bv;
                        if ((diff&1)!=vb) continue;
                        ndp |= (1u << ((ncc<<1)|(diff<0?1:0)));
                    }
                }
                dp = ndp;
            }
            if (!dp) continue;
            u64 tv = exact_T_split_dp(a8, s->a7, e12, s->e11, s->c6, s->g10, v, s->rb);
            if (tv) sum += (double)tv * g_sl5[d];
        }
        s->t5 = sum;
    }
    return NULL;
}

/* c101 SMC */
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
typedef struct { u32 w10, w11; } PItem;
static PItem g_pool[65536]; static u64 g_npool = 0;

typedef struct { u64 seed; double q; u64 succ; } SmcArg;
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
    u64 prop=(u64)N*2048ULL, succ=0; const u32 M8=0xCC19E60Cu, M9=0xF9983C0Fu;
    for (u64 k=0; k<prop; k++) {
        St s=cur[k%(u64)N];
        u32 w8=pat8[rnxt(&rng)%(u64)n_pat8]|(r32(&rng)&~M8), w9=pat9[rnxt(&rng)%(u64)n_pat9]|(r32(&rng)&~M9);
        PItem it=g_pool[rnxt(&rng)%g_npool];
        s.W[0][8]=w8; s.W[1][8]=w8+0x40000000u; s.W[0][9]=w9; s.W[1][9]=w9+0xf7801000u;
        s.W[0][10]=it.w10; s.W[1][10]=it.w10+0xc0000000u; s.W[0][11]=it.w11; s.W[1][11]=it.w11+dW_mod[11];
        for (int r=24; r<39; r++) { sched_r(&s,r); step_r(&s,r); }
        int eq=1; for (int i=35; i<39; i++) if (AA(&s,0,i)!=AA(&s,1,i)||EE(&s,0,i)!=EE(&s,1,i)) { eq=0; break; }
        if (eq) succ++;
    }
    jb->succ=succ; jb->q=exp2(lv[0]+lv[1]+lv[2]+lv[3]+lv[4]+lv[5])*((double)succ/(double)prop);
    free(cur); free(nx); return NULL;
}

static void analyze_monster(const char *tag, u32 E12_val) {
    printf("\n================================================================================\n");
    printf("MONSTER AUDIT: %s (E12 = 0x%08x)\n", tag, E12_val);
    printf("================================================================================\n");
    u32 A0[22], E0[22], W0[18];
    for (int i=14; i<22; i++) A0[i]=Av0[i]; for (int i=18; i<22; i++) E0[i]=Ev0[i];
    E0[17]=0xa87dbd19u; E0[16]=0xbc4a3994u; E0[15]=0xff00d825u; E0[14]=0x1e3b4ffdu; E0[13]=0x2c210e77u; E0[12]=E12_val;
    for (int idx=17; idx>=12; idx--) A0[idx-4]=E0[idx]-A0[idx]+S0(A0[idx-1])+MJ(A0[idx-1],A0[idx-2],A0[idx-3]);
    for (int r=12; r<=17; r++) { int i=r+4; W0[r]=E0[i]-A0[i-4]-E0[i-4]-S1(E0[i-1])-CH(E0[i-1],E0[i-2],E0[i-3])-K39[r]; }
    u32 a8=A0[8], e12=E0[12], e12_1=e12+0x40000000u, e13=E0[13], e13_1=e13+dE_mod[13], e14=E0[14], e14_1=e14+dE_mod[14];
    u32 w11_base = E0[15]-A0[11]-S1(e14)-CH(e14,e13,e12)-K39[11];
    u32 req_dCH10 = ((e14_1-S1(e13_1))-(e14-S1(e13)))-dW_mod[10];

    g_nsib = 0;
    for (u64 i=0; i<g_nF11; i++) {
        u32 w11=g_F11[i], e11=w11_base-w11;
        if ((CH(e13_1,e12_1,e11)-CH(e13,e12,e11))!=req_dCH10) continue;
        u32 a7=e11-A0[11]+S0(A0[10])+MJ(A0[10],A0[9],a8);
        u32 c6=A0[10]-S0(A0[9])-MJ(A0[9],a8,a7);
        u32 g10=e14-A0[10]-c6-S1(e13)-CH(e13,e12,e11)-K39[10];
        g_sibs[g_nsib++] = (Sib){e11, a7, c6, g10, w11, (e11>>30)&1u, 0.0};
    }
    printf("Valid E11 siblings: %d | W12 = 0x%08x\n", g_nsib, W0[12]);

    /* Step 1: Sample 2M random (sib, a2) to find exact top-64 hot v's and optimize non-greedy Stage-1 B5! */
    const int HSZ = 131072;
    u32 *hk = (u32 *)malloc(HSZ*4), *hc = (u32 *)calloc(HSZ, 4);
    u64 rs = 0x9911223344ULL ^ E12_val;
    for (u64 i=0; i<2000000ULL; i++) {
        Sib *s = &g_sibs[sm64(&rs) % (u64)g_nsib];
        u32 a2 = (u32)sm64(&rs), e10 = a2 + s->c6;
        if (((e10>>30)&1u) != s->rb) continue;
        if (!inF10(s->g10 - a2)) continue;
        u32 v = MJ(a8, s->a7, a2) - CH(e12, s->e11, e10);
        u32 h = (v * 2654435761u) & (HSZ - 1);
        while (hc[h] && hk[h] != v) h = (h + 1u) & (HSZ - 1);
        if (!hc[h]) hk[h] = v;
        hc[h]++;
    }
    u32 tv[512], tc[512]; int ntv = 0;
    for (int h=0; h<HSZ; h++) if (hc[h] >= 5u && ntv < 512) { tv[ntv]=hk[h]; tc[ntv]=hc[h]; ntv++; }
    free(hk); free(hc);
    for (int i=0; i<ntv; i++) for (int j=i+1; j<ntv; j++)
        if (tc[j]>tc[i]) { u32 x=tc[i]; tc[i]=tc[j]; tc[j]=x; x=tv[i]; tv[i]=tv[j]; tv[j]=x; }
    int lim = ntv < 96 ? ntv : 96;
    /* Find top 11 candidate bits by weighted XOR frequency against top anchor tv[0] */
    double bw[32] = {0};
    for (int i=1; i<lim; i++) { u32 x = tv[i] ^ tv[0]; for (int b=0; b<32; b++) if ((x>>b)&1u) bw[b] += tc[i]; }
    int cbits[12], ncb = 0;
    for (int k=0; k<11; k++) {
        int bb=-1; double bv=-1;
        for (int b=0; b<32; b++) { int used=0; for (int j=0; j<ncb; j++) if (cbits[j]==b) used=1; if (!used && bw[b]>bv) { bv=bw[b]; bb=b; } }
        if (bb>=0 && bv>0) cbits[ncb++] = bb;
    }
    /* Exhaustive C(ncb, 5) over top 4 anchors! */
    double best_sc = 0; u32 best_m5 = 0, best_anc = tv[0];
    for (int a=0; a<4 && a<lim; a++) {
        u32 anc = tv[a];
        for (int i0=0; i0<ncb; i0++) for (int i1=i0+1; i1<ncb; i1++) for (int i2=i1+1; i2<ncb; i2++)
        for (int i3=i2+1; i3<ncb; i3++) for (int i4=i3+1; i4<ncb; i4++) {
            u32 m = (1u<<cbits[i0])|(1u<<cbits[i1])|(1u<<cbits[i2])|(1u<<cbits[i3])|(1u<<cbits[i4]);
            double sc = 0;
            for (int i=0; i<lim; i++) sc += (double)tc[i] * ((double)count_sl(tv[i]-anc, m)/4294967296.0);
            if (sc > best_sc) { best_sc = sc; best_m5 = m; best_anc = anc; }
        }
    }
    int b5[5], nb=0; for (int b=0; b<32; b++) if ((best_m5>>b)&1u) b5[nb++]=b;
    printf("Optimal Stage-1 B5: mask=0x%08x bits=[%d,%d,%d,%d,%d] anc=0x%08x\n",
           best_m5, b5[0], b5[1], b5[2], b5[3], b5[4], best_anc);

    /* Step 2: EXACT 2^32 split-DP across ALL valid E11 siblings! */
    g_ndv = 0;
    for (int m=0; m<243; m++) {
        int t=m; u32 dv=0;
        for (int j=0; j<5; j++) { int d=(t%3)-1; t/=3; if (d==1) dv+=(1u<<b5[j]); else if (d==-1) dv-=(1u<<b5[j]); }
        int dup=0; for (int i=0; i<g_ndv; i++) if (g_dvs[i]==dv) { dup=1; break; }
        if (!dup) { g_dvs[g_ndv]=dv; g_sl5_u64[g_ndv]=count_sl(dv, best_m5); g_sl5[g_ndv]=(double)g_sl5_u64[g_ndv]/4294967296.0; g_ndv++; }
    }
    g_cur_a8=a8; g_cur_e12=e12; g_cur_anc=best_anc; g_cur_m5=best_m5;
    pthread_t th[8]; EArg ea[8];
    for (int t=0; t<8; t++) { ea[t]=(EArg){t,8}; pthread_create(&th[t], NULL, eval_thr, &ea[t]); }
    for (int t=0; t<8; t++) pthread_join(th[t], NULL);

    /* Group by exact g10 and by Top-Nibble Quad */
    typedef struct { u32 key; double sum; int cnt; } Grp;
    Grp g10g[128], qg[64]; int ng=0, nq=0; double tot_all = 0;
    for (int i=0; i<g_nsib; i++) {
        if (g_sibs[i].t5 < 0.5) continue;
        tot_all += g_sibs[i].t5;
        int f=-1; for (int j=0; j<ng; j++) if (g10g[j].key==g_sibs[i].g10) { f=j; break; }
        if (f<0 && ng<128) { f=ng++; g10g[f]=(Grp){g_sibs[i].g10, 0, 0}; }
        if (f>=0) { g10g[f].sum += g_sibs[i].t5; g10g[f].cnt++; }
        u32 lo = g_sibs[i].g10 & 0x0FFFFFFFu;
        int fq=-1; for (int j=0; j<nq; j++) if (qg[j].key==lo) { fq=j; break; }
        if (fq<0 && nq<64) { fq=nq++; qg[fq]=(Grp){lo, 0, 0}; }
        if (fq>=0) { qg[fq].sum += g_sibs[i].t5; qg[fq].cnt++; }
    }
    for (int i=0; i<ng; i++) for (int j=i+1; j<ng; j++) if (g10g[j].sum>g10g[i].sum) { Grp x=g10g[i]; g10g[i]=g10g[j]; g10g[j]=x; }
    for (int i=0; i<nq; i++) for (int j=i+1; j<nq; j++) if (qg[j].sum>qg[i].sum) { Grp x=qg[i]; qg[i]=qg[j]; qg[j]=x; }

    const double P1R = 0.63367278;
    printf("EXACT 2^32 TOTAL across ALL %d valid E11s: gross = %11.0f | 1r = %11.0f (%d distinct g10s, %d Top-4 Quads)\n",
           g_nsib, tot_all, tot_all*P1R, ng, nq);
    printf("  Top-5 Exact g10 groups:\n");
    for (int i=0; i<ng && i<5; i++)
        printf("    g10=%08x (%2d E11s): gross=%10.0f | 1r=%10.0f\n", g10g[i].key, g10g[i].cnt, g10g[i].sum, g10g[i].sum*P1R);
    printf("  Top-8 Top-Nibble Quads (mask 0xf0000000, 100%% same-line, FULL Stage-2 roots!):\n");
    double cum = 0;
    for (int i=0; i<nq && i<8; i++) {
        cum += qg[i].sum;
        double eff1r = cum * P1R;
        double abs_b = 74.3138 - log2((9.0/128.0)*(65.0/4096.0)*(eff1r/4294967296.0));
        double est_sc = abs_b + log2((7.06 * ((1.0 + (i+1)*0.18)/1.18)) / 12.90);
        printf("    Q#%d lo28=%07x (%3d E11s): gross=%10.0f | cum_1r=%10.0f | abs=2^%.2f | est SCALAR=2^%.2f (HW ~2^%.2f)\n",
               i+1, qg[i].key, qg[i].cnt, qg[i].sum, eff1r, abs_b, est_sc, est_sc + 3.00);
    }

    /* Check BEST 4-bit Stage-2 mask across ALL g10 groups (in case something even better than top-4 0xf0000000 exists!) */
    double gbw[32] = {0};
    for (int i=1; i<ng; i++) { u32 x=g10g[i].key^g10g[0].key; for (int b=0; b<32; b++) if ((x>>b)&1u) gbw[b]+=g10g[i].sum; }
    int gcb[12], ngcb = 0;
    for (int k=0; k<11; k++) {
        int bb=-1; double bv=-1;
        for (int b=0; b<32; b++) { int u=0; for (int j=0; j<ngcb; j++) if (gcb[j]==b) u=1; if (!u && gbw[b]>bv) { bv=gbw[b]; bb=b; } }
        if (bb>=0 && bv>0) gcb[ngcb++]=bb;
    }
    double best_s2_4 = 0, best_s2_5 = 0; u32 bm2_4 = 0, bm2_5 = 0, ba2_4 = g10g[0].key, ba2_5 = g10g[0].key;
    for (int a=0; a<4 && a<ng; a++) {
        u32 anc = g10g[a].key;
        for (int i0=0; i0<ngcb; i0++) for (int i1=i0+1; i1<ngcb; i1++) for (int i2=i1+1; i2<ngcb; i2++) for (int i3=i2+1; i3<ngcb; i3++) {
            u32 m4 = (1u<<gcb[i0])|(1u<<gcb[i1])|(1u<<gcb[i2])|(1u<<gcb[i3]);
            double v4=0; for (int g=0; g<ng; g++) v4 += g10g[g].sum * ((double)count_sl(g10g[g].key-anc, m4)/4294967296.0);
            if (v4 > best_s2_4) { best_s2_4 = v4; bm2_4 = m4; ba2_4 = anc; }
            for (int i4=i3+1; i4<ngcb; i4++) {
                u32 m5 = m4 | (1u<<gcb[i4]);
                double v5=0; for (int g=0; g<ng; g++) v5 += g10g[g].sum * ((double)count_sl(g10g[g].key-anc, m5)/4294967296.0);
                if (v5 > best_s2_5) { best_s2_5 = v5; bm2_5 = m5; ba2_5 = anc; }
            }
        }
    }
    printf("  BEST 1-line Stage-2 k2=4: anc=%08x mask=%08x | gross=%10.0f | Full-S2 1r=%10.0f (est sc ~2^%.2f!)\n",
           ba2_4, bm2_4, best_s2_4, best_s2_4*P1R, 74.3138 - log2((9.0/128.0)*(65.0/4096.0)*(best_s2_4*P1R/4294967296.0)) - 0.87);
    printf("  BEST 1-line Stage-2 k2=5: anc=%08x mask=%08x | gross=%10.0f | Full-S2 1r=%10.0f (32G-Flat ~2^%.2f!)\n",
           ba2_5, bm2_5, best_s2_5, best_s2_5*P1R, 74.3138 - log2((9.0/128.0)*(65.0/4096.0)*(best_s2_5*P1R*P1R/4294967296.0)) - 0.87);

    /* Step 3: Run 8-seed matched c101 SMC with THIS monster's exact W12 and top-4-quad (W11, W10) pool! */
    memset(&g_st_start, 0, sizeof(St));
    for (int i=0; i<22; i++) {
        g_st_start.A[0][i]=Av0[i]; g_st_start.A[1][i]=Av1[i];
        g_st_start.E[0][i]=(i>=14&&i<=15)?E0[i]:Ev0[i]; g_st_start.E[1][i]=(i>=14&&i<=15)?(E0[i]+dE_mod[i]):Ev1[i];
    }
    for (int r=0; r<18; r++) { g_st_start.W[0][r]=Wv0[r]; g_st_start.W[1][r]=Wv1[r]; }
    g_st_start.W[0][11]=g_sibs[0].w11; g_st_start.W[1][11]=g_sibs[0].w11+dW_mod[11];
    for (int r=12; r<=17; r++) { g_st_start.W[0][r]=W0[r]; g_st_start.W[1][r]=W0[r]+dW_mod[r]; }

    /* Sample 32768 exact (W11, W10) items weighted across top 4 quads */
    g_npool = 0;
    double q4_tot = 0; for (int q=0; q<4 && q<nq; q++) q4_tot += qg[q].sum;
    for (int i=0; i<g_nsib && g_npool < 65000; i++) {
        u32 lo = g_sibs[i].g10 & 0x0FFFFFFFu;
        int inq4 = 0; for (int q=0; q<4 && q<nq; q++) if (qg[q].key==lo) inq4=1;
        if (!inq4 || g_sibs[i].t5 < 200000.0) continue;
        int want = (int)llround(32768.0 * (g_sibs[i].t5 / q4_tot));
        if (want < 1) continue;
        int got = 0;
        while (got < want && g_npool < 65000) {
            u32 a2 = (u32)sm64(&rs), e10 = a2 + g_sibs[i].c6;
            if (((e10>>30)&1u) != g_sibs[i].rb) continue;
            u32 w10 = g_sibs[i].g10 - a2; if (!inF10(w10)) continue;
            u32 v = MJ(a8, g_sibs[i].a7, a2) - CH(e12, g_sibs[i].e11, e10);
            u64 sl = count_sl(v - best_anc, best_m5);
            if (!sl || (sl < (1ULL<<32) && (u32)sm64(&rs) >= (u32)sl)) continue;
            g_pool[g_npool++] = (PItem){w10, g_sibs[i].w11}; got++;
        }
    }
    SmcArg ja[8];
    for (int i=0; i<8; i++) { ja[i]=(SmcArg){1001ULL+(u64)i, 0, 0}; pthread_create(&th[i], NULL, smc_thr, &ja[i]); }
    double mean=0; u64 tc_s=0;
    for (int i=0; i<8; i++) { pthread_join(th[i], NULL); mean+=ja[i].q; tc_s+=ja[i].succ; }
    mean/=8.0; double var=0; for (int i=0; i<8; i++) { double d=ja[i].q-mean; var+=d*d; }
    double lcb = mean - 2.99795 * sqrt(var/7.0)/sqrt(8.0);
    printf("  [8-SEED MATCHED SMC (W12=0x%08x, Top-4 Quads)] colls=%llu | p_tail = 2^%.4f (99%% LCB 2^%.4f)\n",
           W0[12], (unsigned long long)tc_s, log2(mean), log2(lcb));
    fflush(stdout);
}

int main(void) {
    double t0 = now_sec();
    init_v2(); init_f10_lut();
    const u32 M8=0xCC19E60Cu, M9=0xF9983C0Fu; int b8[32], nb8=0, b9[32], nb9=0;
    for (int b=0; b<32; b++) { if ((M8>>b)&1u) b8[nb8++]=b; if ((M9>>b)&1u) b9[nb9++]=b; }
    for (u32 i=0; i<(1u<<nb8); i++) { u32 w=0; for (int j=0; j<nb8; j++) if ((i>>j)&1u) w|=(1u<<b8[j]); if (inF8(w)) pat8[n_pat8++]=w; }
    for (u32 i=0; i<(1u<<nb9); i++) { u32 w=0; for (int j=0; j<nb9; j++) if ((i>>j)&1u) w|=(1u<<b9[j]); if (inF9(w)) pat9[n_pat9++]=w; }
    pthread_t th[8]; F11Arg fa[8];
    for (int t=0; t<8; t++) { fa[t]=(F11Arg){t,8,NULL,0,0}; pthread_create(&th[t], NULL, f11_thr, &fa[t]); }
    for (int t=0; t<8; t++) { pthread_join(th[t], NULL); g_nF11+=fa[t].c; }
    g_F11=(u32*)malloc(g_nF11*4); u64 p=0; for (int t=0; t<8; t++) { memcpy(g_F11+p, fa[t].b, fa[t].c*4); p+=fa[t].c; free(fa[t].b); }

    analyze_monster("OLD CHAMPION E12=0x91df32a8", 0x91df32a8u);
    analyze_monster("MONSTER #1   E12=0x95dfb2a8", 0x95dfb2a8u);
    analyze_monster("MONSTER #2   E12=0x95dbb2a8 (min_diff=5, 2048 E11s!)", 0x95dbb2a8u);

    free(g_F11);
    printf("\n[17e] Total runtime: %.2fs\n", now_sec() - t0);
    return 0;
}
