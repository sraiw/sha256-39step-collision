/*
 * exp_r39_10a_relax_efilt.c — Systematic Ablation & Multi-Path Relaxation of E_filt in c101 SMC!
 * Prints exact per-round bit costs r=18..23 + r=24..38 on our |T|=1,504,512 champion, then tests:
 *   1. Dropping check_lin18 (all 9 linear bits at r=18)
 *   2. Dropping individual/all value masks ME_M[0..5] & MA_M[0] (keeping only XOR diffs ME_D/MA_D)
 *   3. Allowing alternative modular/XOR carry variants at r=19..23 (e.g., relaxed de_19..de_23,
 *      keeping exact r=24..38 collision test — every hit is a TRUE 39-step collision!)
 *
 * Build on M1 Max:
 *   clang -O3 -mcpu=apple-m1 -Wall -Wextra -pthread exp_r39_10a_relax_efilt.c -lm -o r39_ablate
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <pthread.h>

typedef uint32_t u32;
typedef uint64_t u64;

static const u32 K[39] = {
 0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
 0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
 0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
 0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
 0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e
};
static inline u32 ror(u32 x, int n) { return (x >> n) | (x << (32 - n)); }
static inline u32 S0(u32 x) { return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22); }
static inline u32 S1(u32 x) { return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25); }
static inline u32 s0(u32 x) { return ror(x, 7) ^ ror(x, 18) ^ (x >> 3); }
static inline u32 s1(u32 x) { return ror(x, 17) ^ ror(x, 19) ^ (x >> 10); }
static inline u32 CH(u32 x, u32 y, u32 z) { return (x & y) ^ (~x & z); }
static inline u32 MAJ(u32 x, u32 y, u32 z) { return (x & y) ^ (x & z) ^ (y & z); }

typedef struct { u64 rs[4]; } Rng;
static inline u64 rotl64(u64 x, int k) { return (x << k) | (x >> (64 - k)); }
static inline u64 nxt(Rng *r) {
    u64 res = rotl64(r->rs[1] * 5, 7) * 9, t = r->rs[1] << 17;
    r->rs[2]^=r->rs[0]; r->rs[3]^=r->rs[1]; r->rs[1]^=r->rs[2]; r->rs[0]^=r->rs[3];
    r->rs[2]^=t; r->rs[3]=rotl64(r->rs[3], 45); return res;
}
static void seed_rng(Rng *r, u64 s) {
    for (int i=0; i<4; i++) {
        s+=0x9e3779b97f4a7c15ULL; u64 z=s;
        z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; r->rs[i]=z^(z>>31);
    }
}
static inline u32 r32(Rng *r) { return (u32)(nxt(r) >> 32); }

typedef struct { u32 A[2][43], E[2][43], W[2][39]; } St;
#define AA(s, m, i) (s)->A[m][(i) + 4]
#define EE(s, m, i) (s)->E[m][(i) + 4]

static inline int inF8(u32 w)  { return (s0(w + 0x40000000u) - s0(w)) == 0x087ff000u; }
static inline int inF9(u32 w)  { return (s0(w + 0xf7801000u) - s0(w)) == 0x03010000u; }
static inline int inF10(u32 w) { return (s0(w + 0xc0000000u) - s0(w)) == 0x087ff000u; }

static u32 pat8[2048], pat9[4096], *g_w10 = NULL;
static int n_pat8=0, n_pat9=0;
static u64 g_nw10=0, g_capw10=0;
static uint8_t g_reach[33][4];
static u32 g_a8, g_a7, g_e12, g_e11, g_c6, g_vt, g_g10;
static St g_st_start;

static void dfs_w10(int b, u32 a2, int cc, int bs) {
    if (b == 32) {
        u32 w10 = g_g10 - a2;
        if (inF10(w10)) {
            if (g_nw10 == g_capw10) { g_capw10 = g_capw10 ? g_capw10*2 : (1ULL<<21); g_w10=(u32*)realloc(g_w10,g_capw10*4); }
            g_w10[g_nw10++] = w10;
        }
        return;
    }
    int a8b=(g_a8>>b)&1, a7b=(g_a7>>b)&1, e12b=(g_e12>>b)&1, e11b=(g_e11>>b)&1;
    int c6b=(g_c6>>b)&1, vb=(g_vt>>b)&1;
    for (int a2b=0; a2b<2; a2b++) {
        int sc=a2b+c6b+cc, e10b=sc&1, ncc=sc>>1; if (b==30 && e10b!=e11b) continue;
        int mb=(a8b&a7b)^(a8b&a2b)^(a7b&a2b), chb=e12b?e11b:e10b, diff=mb-chb-bs;
        if ((diff&1)!=vb) continue;
        int nbs=diff<0?1:0; if (g_reach[b+1][ncc*2+nbs]) dfs_w10(b+1, a2|((u32)a2b<<b), ncc, nbs);
    }
}
static void step_r(St *s, int i) {
    for (int m=0; m<2; m++) {
        u32 a=AA(s,m,i-1),b=AA(s,m,i-2),c=AA(s,m,i-3),d=AA(s,m,i-4);
        u32 e=EE(s,m,i-1),f=EE(s,m,i-2),g=EE(s,m,i-3),h=EE(s,m,i-4);
        u32 T1=h+S1(e)+CH(e,f,g)+K[i]+s->W[m][i];
        EE(s,m,i)=d+T1; AA(s,m,i)=T1+S0(a)+MAJ(a,b,c);
    }
}
static void sched_r(St *s, int i) {
    for (int m=0; m<2; m++) s->W[m][i]=s1(s->W[m][i-2])+s->W[m][i-7]+s0(s->W[m][i-15])+s->W[m][i-16];
}

typedef struct {
    const char *name;
    u32 lin_mask;     /* 9-bit mask enabling each of the 9 check_lin18 clauses (0x1ff = all) */
    u32 ma_m[6], ma_v[6], ma_d[6];
    u32 me_m[6], me_v[6], me_d[6];
    int relax_ma18_sign; /* allow ax^ay == 0x40000000 with EITHER ax[30]=0 or 1 (i.e. dA18 = +-2^30) */
    int relax_e22_sign;  /* allow dE22 = +-2^30 (E22[30] free, E22^Ey == 0x40000000) */
    int relax_me_bits[6]; /* 1 = drop ME_M[ri] value pin */
    int relax_de19;       /* 1 = allow any de_19 with (de_19 == 0xfff80020 or 0x00080020 or 0xfff7ffe0 or 0x0007ffe0) */
    int relax_de20;       /* 1 = allow +-0x03010000, +-0x02ff0000, etc. */
    int N;
} Cfg;

static inline int check_lin18_m(const St *s, u32 ax, u32 ex, u32 mask) {
    u32 a17=AA(s,0,17), e17=EE(s,0,17);
    if ((mask & (1u<<0)) && ((((a17>>16)^(ax>>16))&1)!=0)) return 0;
    if ((mask & (1u<<1)) && ((((a17>>24)^(ax>>24))&1)!=0)) return 0;
    if ((mask & (1u<<2)) && ((((a17>>26)^(ax>>26))&1)!=0)) return 0;
    if ((mask & (1u<<3)) && ((((a17>>30)^(ax>>30))&1)!=0)) return 0;
    if ((mask & (1u<<4)) && ((((ax>>10)^(a17>>21))&1)!=0)) return 0;
    if ((mask & (1u<<5)) && ((((ax>>7)^(ax>>19))&1)!=1)) return 0;
    if ((mask & (1u<<6)) && ((((ax>>9)^(ax>>18))&1)!=1)) return 0;
    if ((mask & (1u<<7)) && ((((e17>>5)^(ex>>5))&1)!=0)) return 0;
    if ((mask & (1u<<8)) && ((((e17>>19)^(ex>>19))&1)!=0)) return 0;
    return 1;
}

typedef struct { const Cfg *cfg; u64 seed; double lv[6], lh, q; u64 succ, prop; } SJob;

static void *run_one(void *arg) {
    SJob *jb = (SJob *)arg;
    const Cfg *c = jb->cfg;
    const int N = c->N;
    Rng rng; seed_rng(&rng, jb->seed);
    St *cur=(St*)malloc(N*sizeof(St)), *nx=(St*)malloc(N*sizeof(St));
    for (int i=0; i<N; i++) cur[i] = g_st_start;
    u32 *p_CE0=(u32*)malloc(N*4),*p_CE1=(u32*)malloc(N*4),*p_CA0=(u32*)malloc(N*4),*p_CA1=(u32*)malloc(N*4),*p_dsch=(u32*)malloc(N*4);

    for (int r=18; r<=23; r++) {
        int ri = r - 18;
        u32 mem = c->relax_me_bits[ri] ? 0u : c->me_m[ri];
        u32 mev = c->relax_me_bits[ri] ? 0u : c->me_v[ri];
        u32 mam = (ri == 0 && c->relax_ma18_sign) ? 0u : c->ma_m[ri];
        u32 mav = (ri == 0 && c->relax_ma18_sign) ? 0u : c->ma_v[ri];
        if (ri == 4 && c->relax_e22_sign) { mem = 0u; mev = 0u; }

        for (int i=0; i<N; i++) {
            St *s=&cur[i];
            u32 dsch=(s1(s->W[1][r-2])+s->W[1][r-7]+s0(s->W[1][r-15])+s->W[1][r-16])
                    -(s1(s->W[0][r-2])+s->W[0][r-7]+s0(s->W[0][r-15])+s->W[0][r-16]);
            p_dsch[i]=dsch;
            u32 T1_0=EE(s,0,r-4)+S1(EE(s,0,r-1))+CH(EE(s,0,r-1),EE(s,0,r-2),EE(s,0,r-3))+K[r];
            u32 T1_1=EE(s,1,r-4)+S1(EE(s,1,r-1))+CH(EE(s,1,r-1),EE(s,1,r-2),EE(s,1,r-3))+K[r];
            u32 T2_0=S0(AA(s,0,r-1))+MAJ(AA(s,0,r-1),AA(s,0,r-2),AA(s,0,r-3));
            u32 T2_1=S0(AA(s,1,r-1))+MAJ(AA(s,1,r-1),AA(s,1,r-2),AA(s,1,r-3));
            p_CE0[i]=AA(s,0,r-4)+T1_0; p_CE1[i]=AA(s,1,r-4)+T1_1+dsch;
            p_CA0[i]=T1_0+T2_0;        p_CA1[i]=T1_1+T2_1+dsch;
        }
        int got=0; u64 tries=0;
        while (got < N) {
            tries++;
            if (tries > 400000000ULL) { jb->q = 0.0; free(cur); free(nx); free(p_CE0); free(p_CE1); free(p_CA0); free(p_CA1); free(p_dsch); return NULL; }
            int idx=(int)(nxt(&rng)%(u64)N);
            if (p_dsch[idx]!=0) continue;
            u32 ex=(r32(&rng)&~mem)|mev, wx=ex-p_CE0[idx], ey=p_CE1[idx]+wx;
            if (ri == 1 && c->relax_de19) {
                /* Allow any modular diff supported on bits 5 and 19 (4 signed variants) */
                u32 de = ey - ex;
                if (de!=0xfff80020u && de!=0x00080020u && de!=0xfff7ffe0u && de!=0x0007ffe0u) continue;
            } else if (ri == 2 && c->relax_de20) {
                u32 de = ey - ex;
                if (de!=0x03010000u && de!=0xfcff0000u && de!=0x02ff0000u && de!=0xfd010000u) continue;
            } else {
                if ((ex^ey)!=c->me_d[ri]) continue;
            }
            u32 ax=p_CA0[idx]+wx, ay=p_CA1[idx]+wx;
            if ((ax&mam)!=mav || (ax^ay)!=c->ma_d[ri]) continue;
            if (r==18 && !check_lin18_m(&cur[idx], ax, ex, c->lin_mask)) continue;
            if (r<23) {
                int nr=r+1; St *s=&cur[idx];
                u32 dsch_nx=(s1(s->W[1][nr-2])+s->W[1][nr-7]+s0(s->W[1][nr-15])+s->W[1][nr-16])
                           -(s1(s->W[0][nr-2])+s->W[0][nr-7]+s0(s->W[0][nr-15])+s->W[0][nr-16]);
                if (dsch_nx!=0) continue;
                u32 t1_0=EE(s,0,nr-4)+S1(ex)+CH(ex,EE(s,0,nr-2),EE(s,0,nr-3));
                u32 t1_1=EE(s,1,nr-4)+S1(ey)+CH(ey,EE(s,1,nr-2),EE(s,1,nr-3));
                u32 t2_0=S0(ax)+MAJ(ax,AA(s,0,nr-2),AA(s,0,nr-3));
                u32 t2_1=S0(ay)+MAJ(ay,AA(s,1,nr-2),AA(s,1,nr-3));
                u32 de_nx=(AA(s,1,nr-4)+t1_1)-(AA(s,0,nr-4)+t1_0), da_nx=(t1_1+t2_1)-(t1_0+t2_0);
                if (da_nx!=0) continue;
                if (nr==19) {
                    if (c->relax_de19) {
                        if (de_nx!=0xfff80020u && de_nx!=0x00080020u && de_nx!=0xfff7ffe0u && de_nx!=0x0007ffe0u) continue;
                    } else if (de_nx!=0xfff80020u) continue;
                }
                if (nr==20) {
                    if (c->relax_de20) {
                        if (de_nx!=0xfcff0000u && de_nx!=0x03010000u && de_nx!=0x02ff0000u && de_nx!=0xfd010000u) continue;
                    } else if (de_nx!=0xfcff0000u) continue;
                }
                if (nr==21 && de_nx!=0u) continue;
                if (nr==22) {
                    if (c->relax_e22_sign) { if (de_nx!=0xc0000000u && de_nx!=0x40000000u) continue; }
                    else if (de_nx!=0xc0000000u) continue;
                }
                if (nr==23 && de_nx!=0u) continue;
            }
            St s=cur[idx]; s.W[0][r]=wx; s.W[1][r]=wx;
            EE(&s,0,r)=ex; EE(&s,1,r)=ey; AA(&s,0,r)=ax; AA(&s,1,r)=ay; nx[got++]=s;
        }
        jb->lv[ri] = log2((double)(N-1)/(double)(tries-1)) - (double)__builtin_popcount(mem);
        St *tmp=cur; cur=nx; nx=tmp;
    }
    free(p_CE0); free(p_CE1); free(p_CA0); free(p_CA1); free(p_dsch);

    u64 prop=(u64)N*2048ULL, succ=0;
    const u32 MASK8=0xCC19E60Cu, MASK9=0xF9983C0Fu;
    for (u64 k=0; k<prop; k++) {
        St s = cur[k%(u64)N];
        u32 w8=pat8[nxt(&rng)%(u64)n_pat8]|(r32(&rng)&~MASK8);
        u32 w9=pat9[nxt(&rng)%(u64)n_pat9]|(r32(&rng)&~MASK9);
        u32 w10=g_w10[nxt(&rng)%g_nw10];
        s.W[0][8]=w8; s.W[1][8]=w8+0x40000000u; s.W[0][9]=w9; s.W[1][9]=w9+0xf7801000u; s.W[0][10]=w10; s.W[1][10]=w10+0xc0000000u;
        for (int r=24; r<39; r++) { sched_r(&s,r); step_r(&s,r); }
        int eq=1;
        for (int i=35; i<39; i++) if (AA(&s,0,i)!=AA(&s,1,i) || EE(&s,0,i)!=EE(&s,1,i)) { eq=0; break; }
        succ += (u64)eq;
    }
    double lp=jb->lv[0]+jb->lv[1]+jb->lv[2]+jb->lv[3]+jb->lv[4]+jb->lv[5];
    jb->succ=succ; jb->prop=prop; jb->lh = succ ? log2((double)succ/(double)prop) : -999.0;
    jb->q = succ ? exp2(lp)*((double)succ/(double)prop) : 0.0;
    free(cur); free(nx);
    return NULL;
}

static void eval_cfg(const Cfg *cfg) {
    pthread_t th[8]; SJob jb[8];
    for (int i=0; i<8; i++) { jb[i].cfg=cfg; jb[i].seed=1001ULL+(u64)i; pthread_create(&th[i],NULL,run_one,&jb[i]); }
    double mean=0, avg_lv[6]={0}, avg_lh=0;
    for (int i=0; i<8; i++) {
        pthread_join(th[i],NULL); mean+=jb[i].q; avg_lh+=jb[i].lh;
        for (int r=0; r<6; r++) avg_lv[r]+=jb[i].lv[r];
    }
    mean /= 8.0; avg_lh /= 8.0; for (int r=0; r<6; r++) avg_lv[r] /= 8.0;
    double var=0; for (int i=0; i<8; i++) var+=(jb[i].q-mean)*(jb[i].q-mean);
    double lcb = mean - 2.99795 * sqrt(var/7.0) / sqrt(8.0);
    double pref_tot = avg_lv[0]+avg_lv[1]+avg_lv[2]+avg_lv[3]+avg_lv[4]+avg_lv[5];
    printf("%-34s | r18..23=[%5.2f %5.2f %5.2f %5.2f %5.2f %5.2f](%6.2f) r24..38=%6.2f | p_tail=2^%7.4f (LCB 2^%7.4f) | GAIN=%+.3fb\n",
           cfg->name, avg_lv[0],avg_lv[1],avg_lv[2],avg_lv[3],avg_lv[4],avg_lv[5], pref_tot, avg_lh,
           mean>0?log2(mean):-999.0, lcb>0?log2(lcb):-999.0, (mean>0?log2(mean):-999.0) - (-74.3138));
    fflush(stdout);
}

int main(void) {
    const u32 CV_V2[8] = {0xaa79ff87,0x65c5bb49,0xd0a84bfd,0x90ccc398,0xfac64fb6,0x4ff7998a,0xb1af5ec5,0xaa1ed4d5};
    const u32 MX_V2[16] = {0x8334d670,0x3813877e,0xf19d46d5,0x77556fc4,0x902f98c7,0x0500282c,0xa4235533,0x9100e365,
                           0xa76f5fe2,0x5eb3226d,0xdd603088,0x00a467b3,0xa95af91e,0xb06304ad,0x43660038,0xd80d950f};
    const u32 DL[16] = {0,0,0,0,0,0,0,0, 0x40000000,0xf7801000,0xc0000000,0x0601dcd4,0xffefe800,0,0,0};
    memset(&g_st_start,0,sizeof(g_st_start));
    for (int m=0; m<2; m++) {
        for (int j=0; j<4; j++) { AA(&g_st_start,m,-1-j)=CV_V2[j]; EE(&g_st_start,m,-1-j)=CV_V2[4+j]; }
        for (int i=0; i<16; i++) g_st_start.W[m][i] = m ? (MX_V2[i]+DL[i]) : MX_V2[i];
    }
    for (int r=0; r<18; r++) { if (r>=16) sched_r(&g_st_start,r); step_r(&g_st_start,r); }
    /* Champion |T|=1,504,512 */
    u32 A0[22], E0[22], W0[18];
    for (int i=0; i<22; i++) { A0[i]=g_st_start.A[0][i]; E0[i]=g_st_start.E[0][i]; }
    E0[17]=0xa87dbd19u; E0[16]=0xbc4a3994u; E0[15]=0xff00d825u; E0[14]=0x1e3b4ffdu;
    E0[13]=0x2c210e77u; E0[12]=0x91df32a8u; E0[11]=0x2862ed10u;
    for (int idx=17; idx>=11; idx--) A0[idx-4]=E0[idx]-A0[idx]+S0(A0[idx-1])+MAJ(A0[idx-1],A0[idx-2],A0[idx-3]);
    const u32 DW[7]={0x0601dcd4u,0xffefe800u,0,0,0,0xf7801000u,0xc0000000u};
    for (int r=11; r<=17; r++) { int i=r+4; W0[r]=E0[i]-A0[i-4]-E0[i-4]-S1(E0[i-1])-CH(E0[i-1],E0[i-2],E0[i-3])-K[r]; g_st_start.W[0][r]=W0[r]; g_st_start.W[1][r]=W0[r]+DW[r-11]; }
    g_a8=A0[8]; g_a7=A0[7]; g_e12=E0[12]; g_e11=E0[11];
    g_c6=A0[10]-S0(A0[9])-MAJ(A0[9],A0[8],A0[7]);
    g_g10=E0[14]-A0[10]-g_c6-S1(E0[13])-CH(E0[13],E0[12],E0[11])-K[10];
    g_vt=0x0fd4b117u;

    u32 sub=0; do { if (inF8(sub)) pat8[n_pat8++]=sub; sub=(sub-0xCC19E60Cu)&0xCC19E60Cu; } while (sub!=0);
    sub=0; do { if (inF9(sub)) pat9[n_pat9++]=sub; sub=(sub-0xF9983C0Fu)&0xF9983C0Fu; } while (sub!=0);
    memset(g_reach,0,sizeof(g_reach)); for (int s=0; s<4; s++) g_reach[32][s]=1;
    for (int b=31; b>=0; b--) {
        int a8b=(g_a8>>b)&1,a7b=(g_a7>>b)&1,e12b=(g_e12>>b)&1,e11b=(g_e11>>b)&1,c6b=(g_c6>>b)&1,vb=(g_vt>>b)&1;
        for (int cc=0; cc<2; cc++) for (int bs=0; bs<2; bs++) for (int a2b=0; a2b<2; a2b++) {
            int sc=a2b+c6b+cc, e10b=sc&1, ncc=sc>>1; if (b==30&&e10b!=e11b) continue;
            int mb=(a8b&a7b)^(a8b&a2b)^(a7b&a2b), chb=e12b?e11b:e10b, diff=mb-chb-bs;
            if ((diff&1)!=vb) continue; int nbs=diff<0?1:0; if (g_reach[b+1][ncc*2+nbs]) g_reach[b][cc*2+bs]=1;
        }
    }
    dfs_w10(0,0,0,0);

    Cfg base = {
        "0. BASELINE (c101 exact)", 0x1ff,
        {0x40000000,0,0,0,0,0}, {0x40000000,0,0,0,0,0}, {0x40000000,0,0,0,0,0},
        {0x80829c01,0x00080020,0x03010000,0,0x40000000,0x40000000},
        {0x00020000,0x00080000,0x03010000,0,0x40000000,0x00000000},
        {0x00000000,0x00080020,0x03010000,0,0x40000000,0x00000000},
        0, 0, {0,0,0,0,0,0}, 0, 0, 1024
    };
    eval_cfg(&base);

    /* 1. Drop ALL 9 check_lin18 conditions! */
    Cfg c1 = base; c1.name = "1. Drop ALL check_lin18 (0x000)"; c1.lin_mask = 0; eval_cfg(&c1);
    /* 2. Drop check_lin18 ONLY on ax (keep e17/ex bits 7,8) */
    Cfg c2 = base; c2.name = "2. Drop lin18[0..6] (keep e18)"; c2.lin_mask = 0x180; eval_cfg(&c2);
    /* 3. Drop check_lin18 ONLY on ex (bits 7,8) */
    Cfg c3 = base; c3.name = "3. Drop lin18[7,8] (e18 lin)"; c3.lin_mask = 0x07f; eval_cfg(&c3);
    /* 4. Drop ME_M[0] value mask (9 pinned bits on E18!) */
    Cfg c4 = base; c4.name = "4. Drop ME_M[0] (9 bits on E18)"; c4.relax_me_bits[0] = 1; eval_cfg(&c4);
    /* 5. Drop BOTH check_lin18 AND ME_M[0]! */
    Cfg c5 = base; c5.name = "5. Drop lin18 + ME_M[0]"; c5.lin_mask = 0; c5.relax_me_bits[0] = 1; eval_cfg(&c5);
    /* 6. Relax MA_M[0] (allow dA18 = +-2^30) */
    Cfg c6 = base; c6.name = "6. Relax MA_M[0] (dA18=+-2^30)"; c6.relax_ma18_sign = 1; eval_cfg(&c6);
    /* 7. Relax ME_M[4] & ME_M[5] (allow E22[30], E23[30] free) */
    Cfg c7 = base; c7.name = "7. Relax E22/E23[30] signs"; c7.relax_e22_sign = 1; c7.relax_me_bits[5] = 1; eval_cfg(&c7);
    /* 8. Relax de_19 (all 4 signed variants) + drop ME_M[1] */
    Cfg c8 = base; c8.name = "8. Relax de_19 (4 signs)+ME_M[1]"; c8.relax_de19 = 1; c8.relax_me_bits[1] = 1; eval_cfg(&c8);
    /* 9. Relax de_20 (all 4 signed variants) + drop ME_M[2] */
    Cfg c9 = base; c9.name = "9. Relax de_20 (4 signs)+ME_M[2]"; c9.relax_de20 = 1; c9.relax_me_bits[2] = 1; eval_cfg(&c9);
    /* 10. COMBINE ALL RELAXATIONS AT ONCE! */
    Cfg c10 = base; c10.name = "10. ALL RELAXATIONS COMBINED!";
    c10.lin_mask = 0; c10.relax_ma18_sign = 1; c10.relax_e22_sign = 1;
    c10.relax_de19 = 1; c10.relax_de20 = 1;
    for (int i=0; i<6; i++) c10.relax_me_bits[i] = 1;
    eval_cfg(&c10);

    free(g_w10);
    return 0;
}
