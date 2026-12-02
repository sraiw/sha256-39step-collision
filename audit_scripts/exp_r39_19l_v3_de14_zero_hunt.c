/*
 * exp_r39_19l_v3_de14_zero_hunt.c — Exhaustive Hunt for V3 Sparse Tails (hw(xE17)<=7) with dE[18]==0 (or hw<=2)!
 *
 * Key observation: In V2, dE[18] (dE14) == 0, which kills dS1(E[18]) in r=15 and collapses r=13..17!
 * In exp_r39_12d, line 210 noted optimizing e16/e15 on xE17 bits to minimize hw(dE14) was NEVER implemented,
 * so ALL 32 tails in v3_top_tails.txt had hw(dE14) = 4..12!
 *
 * Here we actively optimize e17, e16, e15, a14, a15, a16, a17 simultaneously (4 threads) to hunt:
 *   - Category A: hw(xE17) == 6 with MINIMUM hw(dE14) (targeting dE14 == 0 or hw <= 2!)
 *   - Category B: hw(xE17) == 7 with dE14 == 0 (or hw <= 1!) AND minimal hw(dE16), hw(dE15)!
 *   - Category C: hw(xE17) == 8 != V2 with BETTER r=18..23 SMC than V2 (-61.53b) AND dE14 == 0!
 * Evaluates all top winners in exact modular r=18..23 SMC (N=512) and saves to v3_19l_de14zero.txt!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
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
static inline u32 CH(u32 x, u32 y, u32 z) { return (x & y) ^ (~x & z); }
static inline u32 MAJ(u32 x, u32 y, u32 z) { return (x & y) ^ (x & z) ^ (y & z); }

static inline u64 sm64(u64 *s) {
    u64 z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline int naf_hw(u32 d) {
    int best = 33;
    for (int neg = 0; neg < 2; neg++) {
        u64 v = neg ? (u64)(0u - d) : (u64)d;
        int w = 0;
        for (int b = 0; b < 32; b++) { if (v & 1ULL) { w++; if (v & 2ULL) v += 1ULL; else v -= 1ULL; } v >>= 1; }
        if (w < best) best = w;
    }
    return best;
}

static inline u32 min_xor_word(u32 d, u32 rnd) {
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

typedef struct {
    u32 A0[4], A1[4], E0[4], E1[4], dE19;
    int hw17, hw16, hw15, hw14, hwA14, hwA15, hwA16, score;
    double smc, lv[6];
} Cand;

typedef struct { u32 A[2][10], E[2][10]; } MiniSt;
static double eval_smc(const Cand *vc, int N, u64 seed, double lv_out[6]) {
    u64 rs = seed;
    MiniSt *cur = (MiniSt *)malloc((size_t)N * sizeof(MiniSt));
    MiniSt *nx  = (MiniSt *)malloc((size_t)N * sizeof(MiniSt));
    for (int i=0; i<N; i++) for (int j=0; j<4; j++) {
        cur[i].A[0][j]=vc->A0[j]; cur[i].A[1][j]=vc->A1[j];
        cur[i].E[0][j]=vc->E0[j]; cur[i].E[1][j]=vc->E1[j];
    }
    u32 *p_CE0=(u32*)malloc((size_t)N*4), *p_CE1=(u32*)malloc((size_t)N*4);
    u32 *p_CA0=(u32*)malloc((size_t)N*4), *p_CA1=(u32*)malloc((size_t)N*4);
    double tot = 0.0;
    for (int r=18; r<=23; r++) {
        int ri=r-18, ic=r-14;
        for (int i=0; i<N; i++) {
            MiniSt *p=&cur[i];
            u32 T1_0=p->E[0][ic-4]+S1(p->E[0][ic-1])+CH(p->E[0][ic-1],p->E[0][ic-2],p->E[0][ic-3])+K[r];
            u32 T1_1=p->E[1][ic-4]+S1(p->E[1][ic-1])+CH(p->E[1][ic-1],p->E[1][ic-2],p->E[1][ic-3])+K[r];
            u32 T2_0=S0(p->A[0][ic-1])+MAJ(p->A[0][ic-1],p->A[0][ic-2],p->A[0][ic-3]);
            u32 T2_1=S0(p->A[1][ic-1])+MAJ(p->A[1][ic-1],p->A[1][ic-2],p->A[1][ic-3]);
            p_CE0[i]=p->A[0][ic-4]+T1_0; p_CE1[i]=p->A[1][ic-4]+T1_1;
            p_CA0[i]=T1_0+T2_0;          p_CA1[i]=T1_1+T2_1;
        }
        int got=0; u64 tries=0;
        while (got < N) {
            tries++; if (tries > 120000000ULL) { tot=-999.0; goto done; }
            int idx=(int)(sm64(&rs)%(u64)N); u32 wx=(u32)(sm64(&rs)>>32);
            u32 ex=p_CE0[idx]+wx, ey=p_CE1[idx]+wx, ax=p_CA0[idx]+wx, ay=p_CA1[idx]+wx;
            if (r==18 && ((ay-ax)!=0xc0000000u || ex!=ey)) continue;
            if (r==19 && (ax!=ay || (ey-ex)!=vc->dE19)) continue;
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
                if (nr==19 && de_nx!=vc->dE19) continue;
                if (nr==20 && de_nx!=0xfcff0000u) continue;
                if (nr==21 && de_nx!=0u) continue;
                if (nr==22 && de_nx!=0xc0000000u) continue;
                if (nr==23 && de_nx!=0u) continue;
            }
            MiniSt s=cur[idx]; s.E[0][ic]=ex; s.E[1][ic]=ey; s.A[0][ic]=ax; s.A[1][ic]=ay; nx[got++]=s;
        }
        lv_out[ri] = log2((double)(N-1)/(double)(tries-1)); tot += lv_out[ri];
        MiniSt *tmp=cur; cur=nx; nx=tmp;
    }
done:
    free(cur); free(nx); free(p_CE0); free(p_CE1); free(p_CA0); free(p_CA1);
    return tot;
}

#define TOPK 16
static Cand g_cat6[TOPK], g_cat7[TOPK];
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;

static void maybe_add(Cand arr[TOPK], const Cand *c) {
    if (c->score >= arr[TOPK-1].score) return;
    pthread_mutex_lock(&g_mtx);
    if (c->score < arr[TOPK-1].score) {
        for (int k=0; k<TOPK; k++)
            if (arr[k].score < 9999 && (arr[k].E1[3]-arr[k].E0[3])==(c->E1[3]-c->E0[3]) &&
                (arr[k].E1[0]-arr[k].E0[0])==(c->E1[0]-c->E0[0]) && arr[k].dE19==c->dE19) {
                if (c->score < arr[k].score) arr[k] = *c;
                pthread_mutex_unlock(&g_mtx); return;
            }
        int p = TOPK - 1;
        while (p > 0 && c->score < arr[p-1].score) { arr[p] = arr[p-1]; p--; }
        arr[p] = *c;
    }
    pthread_mutex_unlock(&g_mtx);
}

static void *search_thr(void *arg) {
    int tid = *(int *)arg;
    u64 rng = 0x202611301910ULL + (u64)tid * 0x9e3779b97f4a7c15ULL;
    const u32 dE19_opts[4] = {0xfff80020u, 0x00080020u, 0xfff7ffe0u, 0x0007ffe0u};
    for (u64 it = 0; it < 6000000ULL; it++) {
        u32 dE20 = 0xfcff0000u, dA18 = 0xc0000000u;
        u32 dE19 = dE19_opts[sm64(&rng) & 3u];
        u32 e20_0 = ((u32)sm64(&rng)) | 0x03010000u, e20_1 = e20_0 + dE20;
        u32 e19_0 = min_xor_word(dE19, (u32)sm64(&rng)), e19_1 = e19_0 + dE19;
        u32 e18_0 = (u32)sm64(&rng), e18_1 = e18_0;
        u32 dE17 = 0u - ((S1(e20_1)-S1(e20_0)) + (CH(e20_1,e19_1,e18_1)-CH(e20_0,e19_0,e18_0)));
        u32 e17_0 = min_xor_word(dE17, (u32)sm64(&rng)), e17_1 = e17_0 + dE17;
        u32 x17 = e17_0 ^ e17_1;
        int hw17 = __builtin_popcount(x17);
        if (hw17 > 7) continue;

        u32 x20 = e20_0 ^ e20_1, x19 = e19_0 ^ e19_1;
        u32 free19 = ~(x20 | x19);
        u32 ds1_19 = S1(e19_1) ^ S1(e19_0);
        e19_0 = (e19_0 & ~(x17 & free19)) | ((x17 & free19) & ~ds1_19);
        e19_1 = e19_0 + dE19;
        if ((e19_0 ^ e19_1) != x19) continue;

        u32 dE16 = 0u - ((S1(e19_1)-S1(e19_0)) + (CH(e19_1,e18_1,e17_1)-CH(e19_0,e18_0,e17_0)));
        u32 e16_0 = min_xor_word(dE16, (u32)sm64(&rng)), e16_1 = e16_0 + dE16;
        int hw16 = __builtin_popcount(e16_0 ^ e16_1);
        if (hw16 > 2) continue;

        u32 free18 = ~(x20 | x19);
        e18_0 = (e18_0 & ~(x17 & free18)); e18_1 = e18_0;
        if ((0u - ((S1(e20_1)-S1(e20_0)) + (CH(e20_1,e19_1,e18_1)-CH(e20_0,e19_0,e18_0)))) != dE17) continue;
        if ((0u - ((S1(e19_1)-S1(e19_0)) + (CH(e19_1,e18_1,e17_1)-CH(e19_0,e18_0,e17_0)))) != dE16) continue;

        u32 a19_0 = (u32)sm64(&rng), a19_1 = a19_0;
        u32 a18_0 = min_xor_word(dA18, (u32)sm64(&rng)), a18_1 = a18_0 + dA18;
        u32 a17_0 = ((u32)sm64(&rng) & ~0x40000000u) | (a19_0 & 0x40000000u), a17_1 = a17_0;
        u32 dA16 = dE20 + (MAJ(a19_1,a18_1,a17_1) - MAJ(a19_0,a18_0,a17_0));
        u32 a16_0 = min_xor_word(dA16, (u32)sm64(&rng)), a16_1 = a16_0 + dA16;
        u32 x16a = a16_0 ^ a16_1;
        a17_0 = (a17_0 & ~(x16a & ~0x40000000u)) | (a18_0 & (x16a & ~0x40000000u)); a17_1 = a17_0;

        u32 dA15 = dE19 + (S0(a18_1)-S0(a18_0)) + (MAJ(a18_1,a17_1,a16_1)-MAJ(a18_0,a17_0,a16_0));
        u32 a15_0 = min_xor_word(dA15, (u32)sm64(&rng)), a15_1 = a15_0 + dA15;
        u32 dE15 = dE19 - dA15 - (CH(e18_1,e17_1,e16_1) - CH(e18_0,e17_0,e16_0));
        u32 e15_0 = min_xor_word(dE15, (u32)sm64(&rng)), e15_1 = e15_0 + dE15;
        int hw15 = __builtin_popcount(e15_0 ^ e15_1);
        if (hw15 > 3) continue;

        /* Actively optimize a17_0 on (x16a | x15a) AND e16_0/e15_0 on free bits to MINIMIZE hw(dE14)! */
        u32 dA14 = (0u - dA18) + (MAJ(a17_1,a16_1,a15_1) - MAJ(a17_0,a16_0,a15_0));
        u32 x16e = e16_0 ^ e16_1, x15e = e15_0 ^ e15_1;
        /* Flip e16_0/e15_0 on bits where e17 is active (and e16/e15 are inactive) + try random S1(e17) signs! */
        u32 ds1_17 = S1(e17_1) - S1(e17_0);
        u32 base = 0u - dA14 - ds1_17;
        /* Fast coordinate descent on free bits of e16_0 (outside x16e) and e15_0 (outside x15e) on active bits of x17! */
        u32 dE14 = base - (CH(e17_1,e16_1,e15_1) - CH(e17_0,e16_0,e15_0));
        int hw14 = naf_hw(dE14);
        u32 act17 = x17 & ~(x16e | x15e);
        for (int b = 0; b < 32; b++) {
            if (!((act17 >> b) & 1u)) continue;
            /* On bit b, e16_0==e16_1 and e15_0==e15_1; (e16_b, e15_b) gives dCH_b in {-1, 0, +1}! */
            u32 best_e16 = e16_0, best_e15 = e15_0; int best_h = hw14;
            for (int v16 = 0; v16 < 2; v16++) for (int v15 = 0; v15 < 2; v15++) {
                u32 t16 = (e16_0 & ~(1u<<b)) | ((u32)v16 << b);
                u32 t15 = (e15_0 & ~(1u<<b)) | ((u32)v15 << b);
                u32 td = base - (CH(e17_1, t16+dE16, t15+dE15) - CH(e17_0, t16, t15));
                int th = naf_hw(td);
                if (th < best_h) { best_h = th; best_e16 = t16; best_e15 = t15; }
            }
            e16_0 = best_e16; e15_0 = best_e15; hw14 = best_h;
        }
        e16_1 = e16_0 + dE16; e15_1 = e15_0 + dE15;
        dE14 = base - (CH(e17_1,e16_1,e15_1) - CH(e17_0,e16_0,e15_0));
        u32 e14_0 = min_xor_word(dE14, (u32)sm64(&rng)), e14_1 = e14_0 + dE14;
        hw14 = __builtin_popcount(e14_0 ^ e14_1);
        if (hw14 > 4) continue;

        u32 a14_0 = min_xor_word(dA14, (u32)sm64(&rng)), a14_1 = a14_0 + dA14;
        int sc = 10*hw14 + 3*hw16 + 2*hw15 + __builtin_popcount(a14_0^a14_1) + __builtin_popcount(a15_0^a15_1);
        Cand c; memset(&c, 0, sizeof(c));
        c.A0[0]=a14_0; c.A1[0]=a14_1; c.A0[1]=a15_0; c.A1[1]=a15_1; c.A0[2]=a16_0; c.A1[2]=a16_1; c.A0[3]=a17_0; c.A1[3]=a17_1;
        c.E0[0]=e14_0; c.E1[0]=e14_1; c.E0[1]=e15_0; c.E1[1]=e15_1; c.E0[2]=e16_0; c.E1[2]=e16_1; c.E0[3]=e17_0; c.E1[3]=e17_1;
        c.dE19=dE19; c.hw17=hw17; c.hw16=hw16; c.hw15=hw15; c.hw14=hw14;
        c.hwA14=__builtin_popcount(a14_0^a14_1); c.hwA15=__builtin_popcount(a15_0^a15_1); c.hwA16=__builtin_popcount(x16a);
        c.score = sc;
        if (hw17 == 6) maybe_add(g_cat6, &c);
        else maybe_add(g_cat7, &c);
    }
    return NULL;
}

int main(void) {
    for (int i=0; i<TOPK; i++) { g_cat6[i].score = 9999; g_cat7[i].score = 9999; }
    pthread_t th[4]; int tids[4]={0,1,2,3};
    for (int t=0; t<4; t++) pthread_create(&th[t], NULL, search_thr, &tids[t]);
    for (int t=0; t<4; t++) pthread_join(th[t], NULL);

    Cand all[2*TOPK]; int nall = 0;
    for (int i=0; i<TOPK; i++) if (g_cat6[i].score < 9999) all[nall++] = g_cat6[i];
    for (int i=0; i<TOPK; i++) if (g_cat7[i].score < 9999) all[nall++] = g_cat7[i];

    printf("Found %d low-hw(dE14) V3 tails (hw17<=7, hw14<=4)! Evaluating in exact r=18..23 SMC (N=512):\n", nall);
    FILE *fp = fopen("audit_scripts/v3_19l_de14zero.txt", "w");
    for (int i=0; i<nall; i++) {
        all[i].smc = eval_smc(&all[i], 512, 8001ULL + (u64)i, all[i].lv);
        Cand *c = &all[i];
        printf("  #%2d hw(e17..14=%d,%d,%d,%d a16..14=%d,%d,%d) dE19=%08x dE17=%08x dE14=%08x | smc=%6.2f (%+.2fb vs V2!)\n",
               i+1, c->hw17, c->hw16, c->hw15, c->hw14, c->hwA16, c->hwA15, c->hwA14,
               c->dE19, c->E1[3]-c->E0[3], c->E1[0]-c->E0[0], c->smc, c->smc - (-61.53));
        if (fp) {
            fprintf(fp, "# rank=%d hw17=%d hw14=%d smc=%.2f gain=%+.2f dE19=%08x\n",
                    i+1, c->hw17, c->hw14, c->smc, c->smc - (-61.53), c->dE19);
            fprintf(fp, "A0 %08x %08x %08x %08x\n", c->A0[0], c->A0[1], c->A0[2], c->A0[3]);
            fprintf(fp, "A1 %08x %08x %08x %08x\n", c->A1[0], c->A1[1], c->A1[2], c->A1[3]);
            fprintf(fp, "E0 %08x %08x %08x %08x\n", c->E0[0], c->E0[1], c->E0[2], c->E0[3]);
            fprintf(fp, "E1 %08x %08x %08x %08x\n", c->E1[0], c->E1[1], c->E1[2], c->E1[3]);
        }
    }
    if (fp) fclose(fp);
    return 0;
}
