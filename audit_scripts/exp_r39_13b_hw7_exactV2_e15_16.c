/*
 * exp_r39_13b_hw7_exactV2_e15_16.c — Hunt hw(xE17)=7 V3 tails that preserve EXACT V2 A[14..17],
 * dE16=0x00000100, and dE15=0xf0000000 (eliminating the 0.07s idx=19/20 UNSAT core!),
 * AND evaluate all distinct winners in exact modular r=18..23 SMC (N=512)!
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

typedef struct { u32 E0[4], E1[4], dE17, xE17; int hw17, hw14; double smc, lv[6]; } Cand;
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

#define MAXC 64
static Cand g_cands[MAXC];
static int g_nc = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;

static void *search_thr(void *arg) {
    int tid = *(int *)arg;
    u64 rng = 0x20261127cc01ULL + (u64)tid * 0x100000001b3ULL;
    const u32 dA14_v2 = Av1[18] - Av0[18], dA15_v2 = Av1[19] - Av0[19];
    const u32 dE19 = 0xfff80020u, dE20 = 0xfcff0000u;
    for (u64 it = 0; it < 20000000ULL; it++) {
        u32 e20_0 = ((u32)sm64(&rng)) | 0x03010000u, e20_1 = e20_0 + dE20;
        u32 e19_0 = (((u32)sm64(&rng)) | 0x00080000u) & ~0x00000020u, e19_1 = e19_0 + dE19; /* x19=0x00080020 */
        u32 e18_0 = (u32)sm64(&rng), e18_1 = e18_0;
        u32 dE17 = 0u - ((S1(e20_1)-S1(e20_0)) + (CH(e20_1,e19_1,e18_1)-CH(e20_0,e19_0,e18_0)));

        /* Require bit 12 active in xE17 AND hw(xE17) <= 7! Try forcing bit10..12 carry if dE17 has 0x1c00 or 0xe400! */
        u32 e17_0 = (u32)sm64(&rng);
        /* Construct low-weight e17_0 with bit 12 active: flip carry bits around bits 10..13! */
        u32 lo = dE17 & 0x0000FFFFu;
        if (lo != 0x1c01u && lo != 0x1bffu && lo != 0xe3ffu && lo != 0xe401u &&
            lo != 0x2401u && lo != 0x23ffu && lo != 0xdc01u && lo != 0xdbffu) continue;
        /* Set bits cleanly so xE17 has bit 12 active and hw <= 7! */
        /* For 0x1c00 (+2^12+2^11+2^10): e17_0 bits 12,11,10 = 0 -> x17 = 0x1c00 (3 bits, bit 12 active!) */
        /* For 0xe400 (-2^12-2^11-2^10): e17_0 bits 12,11,10 = 1 -> x17 = 0x1c00 (3 bits, bit 12 active!) */
        u32 hi = dE17 & 0xFFFF0000u;
        /* Make hi minimal XOR */
        u32 v = hi; u32 fv = 0, fm = 0;
        for (int b = 16; b < 32; b++) {
            u32 vb = (v >> b) & 1u;
            if (vb) {
                if ((v >> (b+1)) & 1u) { fm |= (1u<<b); fv |= (1u<<b); v += (1u<<b); }
                else { fm |= (1u<<b); v -= (1u<<b); }
            }
        }
        e17_0 = (e17_0 & ~(fm | 0x0000FFFFu)) | fv;
        if (lo == 0x1c01u)      e17_0 |= 0x00000000u;
        else if (lo == 0x1bffu) e17_0 |= 0x00000001u;
        else if (lo == 0xe401u) e17_0 |= 0x00001c00u;
        else if (lo == 0xe3ffu) e17_0 |= 0x00001c01u;
        else continue;
        u32 e17_1 = e17_0 + dE17;
        u32 x17 = e17_0 ^ e17_1;
        int hw17 = __builtin_popcount(x17);
        if (hw17 > 7 || !(x17 & 0x00001000u) || !(x17 & 0x80000000u)) continue;

        /* Check if dS1(E19) + dCH(E19, E18, E17) == -0x00000100 (exact V2 dE16 = +0x100!) */
        u32 ds1_19 = S1(e19_1) - S1(e19_0);
        if (ds1_19 != 0x80000f00u && ds1_19 != 0x7ffff100u && ds1_19 != 0x80001100u && ds1_19 != 0x7fffef00u) continue;
        /* Set e19_0[31]=0, e19_0[12]=0 so CH picks e17 on bits 31, 12! And e19_0[b]=1 on other x17 bits! */
        u32 x20 = e20_0 ^ e20_1, x19 = e19_0 ^ e19_1;
        u32 free19 = ~(x20 | x19);
        u32 keep_ch = 0x80001000u;
        e19_0 = (e19_0 & ~(x17 & free19)) | ((x17 & free19) & ~keep_ch);
        e19_1 = e19_0 + dE19;
        if ((e19_0 ^ e19_1) != x19) continue;
        /* Also set e18_0 on (x17 & ~keep_ch & free19) to match? No, e19_0=1 selects e18_0 (0 diff!). Check dE16! */
        u32 dE16 = 0u - ((S1(e19_1)-S1(e19_0)) + (CH(e19_1,e18_1,e17_1)-CH(e19_0,e18_0,e17_0)));
        if (dE16 != 0x00000100u && dE16 != 0xffffff00u) continue;
        u32 e16_0 = (dE16 == 0x00000100u) ? ((u32)sm64(&rng) & ~0x100u) : ((u32)sm64(&rng) | 0x100u);
        u32 e16_1 = e16_0 + dE16;

        /* Check if e18_0 can make dE15 == 0xf0000000 (exact V2!) or hw(dE15) == 1! */
        /* dE15 = dE19 - dA15_v2 - dCH(e18, e17, e16) = 0xeffe0100 - dCH(e18, e17, e16) */
        /* For dE15 == 0xf0000000, we need dCH(e18, e17, e16) == 0xfffe0100 = -2^17 + 2^8! */
        /* That ONLY needs bit 17 active in x17 (or bit 17 = -1!) AND bit 8 active in x16 (+1)! */
        u32 dch19_req = dE19 - dA15_v2 - 0xf0000000u; /* 0xfffe0100 */
        /* Set e18_0[17]=1, e18_0[8]=0, and mask all other x17 bits with e18_0[b]=0! */
        u32 e18_try = (e18_0 & ~(x17 | 0x100u)) | (0x00020000u & x17);
        if ((0u - ((S1(e20_1)-S1(e20_0)) + (CH(e20_1,e19_1,e18_try)-CH(e20_0,e19_0,e18_try)))) != dE17) continue;
        if ((0u - ((S1(e19_1)-S1(e19_0)) + (CH(e19_1,e18_try,e17_1)-CH(e19_0,e18_try,e17_0)))) != dE16) continue;
        if ((CH(e18_try,e17_1,e16_1) - CH(e18_try,e17_0,e16_0)) != dch19_req) continue;

        u32 e15_0 = ((u32)sm64(&rng)) | 0x10000000u, e15_1 = e15_0 + 0xf0000000u;
        u32 dE14 = 0u - dA14_v2 - (S1(e17_1)-S1(e17_0)) - (CH(e17_1,e16_1,e15_1)-CH(e17_0,e16_0,e15_0));
        u32 e14_0 = (u32)sm64(&rng), e14_1 = e14_0 + dE14;
        int hw14 = __builtin_popcount(e14_0 ^ e14_1);

        pthread_mutex_lock(&g_mtx);
        int dup = 0;
        for (int k=0; k<g_nc; k++) if (g_cands[k].dE17 == dE17 && g_cands[k].xE17 == x17) {
            if (hw14 < g_cands[k].hw14) {
                g_cands[k]=(Cand){{e14_0,e15_0,e16_0,e17_0},{e14_1,e15_1,e16_1,e17_1},dE17,x17,hw17,hw14,0,{0}};
            }
            dup = 1; break;
        }
        if (!dup && g_nc < MAXC) {
            g_cands[g_nc++]=(Cand){{e14_0,e15_0,e16_0,e17_0},{e14_1,e15_1,e16_1,e17_1},dE17,x17,hw17,hw14,0,{0}};
        }
        pthread_mutex_unlock(&g_mtx);
    }
    return NULL;
}

static void *eval_thr(void *arg) {
    int i = *(int *)arg;
    g_cands[i].smc = eval_r18_23(&g_cands[i], 512, 9001ULL + (u64)i, g_cands[i].lv);
    return NULL;
}

int main(int argc, char **argv) {
    const char *outp = (argc >= 2) ? argv[1] : "/tmp/v3_hw7_exactv2.txt";
    init_v2();
    pthread_t sth[10]; int tids[10];
    for (int t=0; t<10; t++) { tids[t]=t; pthread_create(&sth[t],NULL,search_thr,&tids[t]); }
    for (int t=0; t<10; t++) pthread_join(sth[t], NULL);

    printf("Found %d DISTINCT hw(xE17)<=7 tails with EXACT V2 A[14..17], dE16=+-0x100, dE15=0xf0000000!\n", g_nc);
    pthread_t eth[MAXC]; int eids[MAXC];
    for (int i=0; i<g_nc; i++) { eids[i]=i; pthread_create(&eth[i],NULL,eval_thr,&eids[i]); }
    for (int i=0; i<g_nc; i++) pthread_join(eth[i], NULL);
    for (int i=0; i<g_nc; i++) for (int j=i+1; j<g_nc; j++) if (g_cands[j].smc > g_cands[i].smc) { Cand t=g_cands[i]; g_cands[i]=g_cands[j]; g_cands[j]=t; }

    FILE *fp = fopen(outp, "w");
    for (int i=0; i<g_nc; i++) {
        Cand *c = &g_cands[i];
        printf("  #%2d hw17=%d dE17=%08x xE17=%08x dE16=%08x hw14=%2d | r18..23=[%5.2f %5.2f %5.2f %5.2f %5.2f %5.2f] => %6.2f (%+.2fb vs V2!!)\n",
               i+1, c->hw17, c->dE17, c->xE17, c->E1[2]-c->E0[2], c->hw14,
               c->lv[0],c->lv[1],c->lv[2],c->lv[3],c->lv[4],c->lv[5], c->smc, c->smc - (-61.53));
        if (fp) {
            fprintf(fp, "# rank=%d smc=%.2f gain=%+.2f hw17=%d dE17=%08x xE17=%08x\n", i+1, c->smc, c->smc-(-61.53), c->hw17, c->dE17, c->xE17);
            fprintf(fp, "E0 %08x %08x %08x %08x\n", c->E0[0], c->E0[1], c->E0[2], c->E0[3]);
            fprintf(fp, "E1 %08x %08x %08x %08x\n", c->E1[0], c->E1[1], c->E1[2], c->E1[3]);
        }
    }
    if (fp) fclose(fp);
    return 0;
}
