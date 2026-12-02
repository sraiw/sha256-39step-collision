/*
 * exp_r39_12f_v3_fixedAv2.c — 10-Core M1 Max Hunter for V3 Tails with EXACT A[14..17] = V2!!
 * Keeping A[14..17] = V2 FIXED guarantees:
 *   1. Exact r=18..21 A-side compatibility (dA18=-2^30, dA19=0, dA20=0, dA21=0 for dE19=fff80020)!
 *   2. Exact compatibility with our proven 17s [cal6] r=8..17 SAT connector (A[18..21]=V2 fixed, d[17] free)!
 * Searches 150M V3 E[14..17] states (hw_e17 <= 6, dE19 = fff80020) and evaluates top 24 in r=18..23 SMC!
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
static inline u32 MAJ(u32 x, u32 y, u32 z) { return (x & y) ^ (x & z) ^ (y & z); }

static inline u64 sm64(u64 *s) {
    u64 z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static u32 min_xor_word(u32 d, u32 rnd) {
    u32 best_x = rnd; int best_hw = 33;
    for (int neg = 0; neg < 2; neg++) {
        u64 v = neg ? (u64)(0u - d) : (u64)d;
        u32 fm = 0, fv = 0;
        for (int b = 0; b < 32; b++) {
            if (v & 1ULL) {
                if (v & 2ULL) { fm |= (1u << b); if (!neg) fv |= (1u << b); v += 1ULL; }
                else          { fm |= (1u << b); if (neg)  fv |= (1u << b); v -= 1ULL; }
            }
            v >>= 1;
        }
        u32 x = (rnd & ~fm) | fv;
        int hw = __builtin_popcount(x ^ (x + d));
        if (hw < best_hw) { best_hw = hw; best_x = x; }
    }
    return best_x;
}

static u32 Av0[22], Av1[22], Ev0[22], Ev1[22];
static void init_v2(void) {
    const u32 CV[8]={0xaa79ff87u,0x65c5bb49u,0xd0a84bfdu,0x90ccc398u,0xfac64fb6u,0x4ff7998au,0xb1af5ec5u,0xaa1ed4d5u};
    const u32 MX[16]={0x8334d670u,0x3813877eu,0xf19d46d5u,0x77556fc4u,0x902f98c7u,0x0500282cu,0xa4235533u,0x9100e365u,
                      0xa76f5fe2u,0x5eb3226du,0xdd603088u,0x00a467b3u,0xa95af91eu,0xb06304adu,0x43660038u,0xd80d950fu};
    const u32 DL[16]={0,0,0,0,0,0,0,0, 0x40000000u,0xf7801000u,0xc0000000u,0x0601dcd4u,0xffefe800u,0,0,0};
    u32 W0[18], W1[18];
    for (int i=0; i<16; i++) { W0[i]=MX[i]; W1[i]=MX[i]+DL[i]; }
    for (int i=16; i<18; i++) { W0[i]=s1(W0[i-2])+W0[i-7]+s0(W0[i-15])+W0[i-16]; W1[i]=s1(W1[i-2])+W1[i-7]+s0(W1[i-15])+W1[i-16]; }
    for (int j=0; j<4; j++) { Av0[3-j]=Av1[3-j]=CV[j]; Ev0[3-j]=Ev1[3-j]=CV[4+j]; }
    for (int r=0; r<18; r++) {
        int i=r+4;
        u32 e0=Av0[i-4]+Ev0[i-4]+S1(Ev0[i-1])+CH(Ev0[i-1],Ev0[i-2],Ev0[i-3])+K[r]+W0[r];
        Av0[i]=e0-Av0[i-4]+S0(Av0[i-1])+MAJ(Av0[i-1],Av0[i-2],Av0[i-3]); Ev0[i]=e0;
        u32 e1=Av1[i-4]+Ev1[i-4]+S1(Ev1[i-1])+CH(Ev1[i-1],Ev1[i-2],Ev1[i-3])+K[r]+W1[r];
        Av1[i]=e1-Av1[i-4]+S0(Av1[i-1])+MAJ(Av1[i-1],Av1[i-2],Av1[i-3]); Ev1[i]=e1;
    }
}

typedef struct {
    u32 E0[4], E1[4];
    int score, hw17, hw16, hw15, hw14;
    double smc_tot, lv[6];
} Cand;

typedef struct { u32 A[2][10], E[2][10]; } MiniSt;

static double eval_r18_23(const Cand *vc, int N, u64 seed, double lv_out[6]) {
    u64 rs = seed;
    MiniSt *cur = (MiniSt *)malloc((size_t)N * sizeof(MiniSt));
    MiniSt *nx  = (MiniSt *)malloc((size_t)N * sizeof(MiniSt));
    for (int i=0; i<N; i++) for (int j=0; j<4; j++) {
        cur[i].A[0][j]=Av0[18+j]; cur[i].A[1][j]=Av1[18+j];
        cur[i].E[0][j]=vc->E0[j]; cur[i].E[1][j]=vc->E1[j];
    }
    u32 *p_CE0=(u32*)malloc((size_t)N*4), *p_CE1=(u32*)malloc((size_t)N*4);
    u32 *p_CA0=(u32*)malloc((size_t)N*4), *p_CA1=(u32*)malloc((size_t)N*4);
    double tot = 0.0;
    for (int r=18; r<=23; r++) {
        int ri = r - 18, ic = r - 14;
        for (int i=0; i<N; i++) {
            MiniSt *p = &cur[i];
            u32 T1_0 = p->E[0][ic-4]+S1(p->E[0][ic-1])+CH(p->E[0][ic-1],p->E[0][ic-2],p->E[0][ic-3])+K[r];
            u32 T1_1 = p->E[1][ic-4]+S1(p->E[1][ic-1])+CH(p->E[1][ic-1],p->E[1][ic-2],p->E[1][ic-3])+K[r];
            u32 T2_0 = S0(p->A[0][ic-1])+MAJ(p->A[0][ic-1],p->A[0][ic-2],p->A[0][ic-3]);
            u32 T2_1 = S0(p->A[1][ic-1])+MAJ(p->A[1][ic-1],p->A[1][ic-2],p->A[1][ic-3]);
            p_CE0[i]=p->A[0][ic-4]+T1_0; p_CE1[i]=p->A[1][ic-4]+T1_1;
            p_CA0[i]=T1_0+T2_0;          p_CA1[i]=T1_1+T2_1;
        }
        int got=0; u64 tries=0;
        while (got < N) {
            tries++;
            if (tries > 120000000ULL) { tot=-999.0; goto done; }
            int idx=(int)(sm64(&rs)%(u64)N);
            u32 wx=(u32)(sm64(&rs)>>32);
            u32 ex=p_CE0[idx]+wx, ey=p_CE1[idx]+wx;
            u32 ax=p_CA0[idx]+wx, ay=p_CA1[idx]+wx;
            if (r==18 && ((ay-ax)!=0xc0000000u || ex!=ey)) continue;
            if (r==19 && (ax!=ay || (ey-ex)!=0xfff80020u)) continue;
            if (r==20 && (ax!=ay || (ey-ex)!=0xfcff0000u)) continue;
            if (r==21 && (ax!=ay || ex!=ey)) continue;
            if (r==22 && (ax!=ay || (ey-ex)!=0xc0000000u)) continue;
            if (r==23 && (ax!=ay || ex!=ey || ((ex>>30)&1u)!=0u)) continue;
            if (r<23) {
                MiniSt *p=&cur[idx]; int ni=ic+1;
                u32 t1_0=p->E[0][ni-4]+S1(ex)+CH(ex,p->E[0][ni-2],p->E[0][ni-3]);
                u32 t1_1=p->E[1][ni-4]+S1(ey)+CH(ey,p->E[1][ni-2],p->E[1][ni-3]);
                u32 t2_0=S0(ax)+MAJ(ax,p->A[0][ni-2],p->A[0][ni-3]);
                u32 t2_1=S0(ay)+MAJ(ay,p->A[1][ni-2],p->A[1][ni-3]);
                u32 de_nx=(p->A[1][ni-4]+t1_1)-(p->A[0][ni-4]+t1_0), da_nx=(t1_1+t2_1)-(t1_0+t2_0);
                if (da_nx!=0u) continue;
                int nr=r+1;
                if (nr==19 && de_nx!=0xfff80020u) continue;
                if (nr==20 && de_nx!=0xfcff0000u) continue;
                if (nr==21 && de_nx!=0u) continue;
                if (nr==22 && de_nx!=0xc0000000u) continue;
                if (nr==23 && de_nx!=0u) continue;
            }
            MiniSt s=cur[idx]; s.E[0][ic]=ex; s.E[1][ic]=ey; s.A[0][ic]=ax; s.A[1][ic]=ay; nx[got++]=s;
        }
        double l=log2((double)(N-1)/(double)(tries-1)); lv_out[ri]=l; tot+=l;
        MiniSt *tmp=cur; cur=nx; nx=tmp;
    }
done:
    free(cur); free(nx); free(p_CE0); free(p_CE1); free(p_CA0); free(p_CA1);
    return tot;
}

#define TOPK 24
static Cand g_top[TOPK];
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;

static void *search_thr(void *arg) {
    int tid = *(int *)arg;
    u64 rng = 0x20261127aa01ULL + (u64)tid * 0x100000001b3ULL;
    const u32 dA14_v2 = Av1[18] - Av0[18]; /* 0x3ffc0020 */
    const u32 dA15_v2 = Av1[19] - Av0[19]; /* 0x0ff9ff20 */
    const u32 dE19 = 0xfff80020u, dE20 = 0xfcff0000u;

    for (u64 it = 0; it < 15000000ULL; it++) {
        u32 e20_0 = ((u32)sm64(&rng)) | 0x03010000u, e20_1 = e20_0 + dE20;
        u32 e19_0 = min_xor_word(dE19, (u32)sm64(&rng)), e19_1 = e19_0 + dE19;
        u32 e18_0 = (u32)sm64(&rng), e18_1 = e18_0;
        u32 dE17 = 0u - ((S1(e20_1)-S1(e20_0)) + (CH(e20_1,e19_1,e18_1)-CH(e20_0,e19_0,e18_0)));
        u32 e17_0 = min_xor_word(dE17, (u32)sm64(&rng)), e17_1 = e17_0 + dE17;
        u32 x17 = e17_0 ^ e17_1;
        int hw17 = __builtin_popcount(x17);
        if (hw17 > 6) continue;

        u32 x20 = e20_0 ^ e20_1, x19 = e19_0 ^ e19_1;
        u32 free19 = ~(x20 | x19), ds1_19 = S1(e19_1) ^ S1(e19_0);
        e19_0 = (e19_0 & ~(x17 & free19)) | ((x17 & free19) & ~ds1_19);
        e19_1 = e19_0 + dE19;
        if ((e19_0 ^ e19_1) != x19) continue;

        u32 dE16 = 0u - ((S1(e19_1)-S1(e19_0)) + (CH(e19_1,e18_1,e17_1)-CH(e19_0,e18_0,e17_0)));
        u32 e16_0 = min_xor_word(dE16, (u32)sm64(&rng)), e16_1 = e16_0 + dE16;
        int hw16 = __builtin_popcount(e16_0 ^ e16_1);
        if (hw16 > 2) continue;

        u32 free18 = ~(x20 | x19);
        e18_0 = e18_0 & ~(x17 & free18); e18_1 = e18_0;
        if ((0u - ((S1(e20_1)-S1(e20_0))+(CH(e20_1,e19_1,e18_1)-CH(e20_0,e19_0,e18_0)))) != dE17) continue;
        if ((0u - ((S1(e19_1)-S1(e19_0))+(CH(e19_1,e18_1,e17_1)-CH(e19_0,e18_0,e17_0)))) != dE16) continue;

        /* Use EXACT V2 dA15 & dA14!! */
        u32 dE15 = dE19 - dA15_v2 - (CH(e18_1, e17_1, e16_1) - CH(e18_0, e17_0, e16_0));
        u32 e15_0 = min_xor_word(dE15, (u32)sm64(&rng)), e15_1 = e15_0 + dE15;
        int hw15 = __builtin_popcount(e15_0 ^ e15_1);
        if (hw15 > 4) continue;

        u32 dE14 = 0u - dA14_v2 - (S1(e17_1)-S1(e17_0)) - (CH(e17_1,e16_1,e15_1)-CH(e17_0,e16_0,e15_0));
        u32 e14_0 = min_xor_word(dE14, (u32)sm64(&rng)), e14_1 = e14_0 + dE14;
        int hw14 = __builtin_popcount(e14_0 ^ e14_1);

        int sc = 4*hw17 + 4*hw16 + 3*hw15 + 2*hw14;
        if (sc < g_top[TOPK-1].score) {
            pthread_mutex_lock(&g_mtx);
            if (sc < g_top[TOPK-1].score) {
                int dup = 0;
                for (int k=0; k<TOPK; k++)
                    if (g_top[k].score < 9999 && (g_top[k].E1[3]-g_top[k].E0[3])==dE17 &&
                        (g_top[k].E1[2]-g_top[k].E0[2])==dE16 && (g_top[k].E1[1]-g_top[k].E0[1])==dE15) {
                        if (sc < g_top[k].score) {
                            g_top[k]=(Cand){{e14_0,e15_0,e16_0,e17_0},{e14_1,e15_1,e16_1,e17_1},sc,hw17,hw16,hw15,hw14,0,{0}};
                        }
                        dup = 1; break;
                    }
                if (!dup) {
                    Cand c = {{e14_0,e15_0,e16_0,e17_0},{e14_1,e15_1,e16_1,e17_1},sc,hw17,hw16,hw15,hw14,0,{0}};
                    int p = TOPK - 1;
                    while (p > 0 && sc < g_top[p-1].score) { g_top[p]=g_top[p-1]; p--; }
                    g_top[p] = c;
                }
            }
            pthread_mutex_unlock(&g_mtx);
        }
    }
    return NULL;
}

static void *eval_thr(void *arg) {
    int i = *(int *)arg;
    g_top[i].smc_tot = eval_r18_23(&g_top[i], 512, 8001ULL + (u64)i, g_top[i].lv);
    return NULL;
}

int main(int argc, char **argv) {
    const char *outp = (argc >= 2) ? argv[1] : "/tmp/v3_fixedAv2.txt";
    init_v2();
    for (int i=0; i<TOPK; i++) g_top[i].score = 9999;
    pthread_t sth[10]; int tids[10];
    for (int t=0; t<10; t++) { tids[t]=t; pthread_create(&sth[t],NULL,search_thr,&tids[t]); }
    for (int t=0; t<10; t++) pthread_join(sth[t], NULL);

    int n = 0; while (n < TOPK && g_top[n].score < 9999) n++;
    pthread_t eth[TOPK]; int eids[TOPK];
    for (int i=0; i<n; i++) { eids[i]=i; pthread_create(&eth[i],NULL,eval_thr,&eids[i]); }
    for (int i=0; i<n; i++) pthread_join(eth[i], NULL);

    for (int i=0; i<n; i++) for (int j=i+1; j<n; j++) if (g_top[j].smc_tot > g_top[i].smc_tot) { Cand t=g_top[i]; g_top[i]=g_top[j]; g_top[j]=t; }

    printf("=== FIXED A[14..17]=V2 + V3 hw(xE17)=6 TAILS (150M samples, N=512 SMC) ===\n");
    FILE *fp = fopen(outp, "w");
    for (int i=0; i<n; i++) {
        Cand *c = &g_top[i];
        printf("  #%2d sc=%2d hw(e17..14=%d,%d,%d,%2d) dE17..14=%08x %08x %08x %08x | r18..23=[%5.2f %5.2f %5.2f %5.2f %5.2f %5.2f] => %6.2f (%+.2fb vs V2!!)\n",
               i+1, c->score, c->hw17, c->hw16, c->hw15, c->hw14,
               c->E1[3]-c->E0[3], c->E1[2]-c->E0[2], c->E1[1]-c->E0[1], c->E1[0]-c->E0[0],
               c->lv[0],c->lv[1],c->lv[2],c->lv[3],c->lv[4],c->lv[5], c->smc_tot, c->smc_tot - (-61.53));
        if (fp) {
            fprintf(fp, "# rank=%d smc=%.2f gain=%+.2f hw=%d,%d,%d,%d\n", i+1, c->smc_tot, c->smc_tot-(-61.53), c->hw17, c->hw16, c->hw15, c->hw14);
            fprintf(fp, "E0 %08x %08x %08x %08x\n", c->E0[0], c->E0[1], c->E0[2], c->E0[3]);
            fprintf(fp, "E1 %08x %08x %08x %08x\n", c->E1[0], c->E1[1], c->E1[2], c->E1[3]);
        }
    }
    if (fp) fclose(fp);
    return 0;
}
