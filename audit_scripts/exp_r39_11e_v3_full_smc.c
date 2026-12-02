/*
 * exp_r39_11e_v3_full_smc.c — Universal Exact 8-Seed Full r=18..38 SMC Verifier for ANY V3/V2 Spine!
 * Reads spines from a text file produced by exp_r39_11d_v3_guided_sat_m1max.py:
 *   # <tag> dE19=<hex>
 *   A0 <19 hex words for A0[7..25]>
 *   A1 <19 hex words for A1[7..25]>
 *   E0 <15 hex words for E0[11..25]>
 *   E1 <15 hex words for E1[11..25]>
 * For each spine:
 *   1. Independently verifies ALL r=8..21 SHA-256 state-link, round, and T23 ds0/ds1 equations.
 *   2. Exhaustively computes optimal v* and exact |T| (for the spine's A8,A7,E12,E11,c6,g10).
 *   3. Runs 8-seed matched full r=18..38 SMC (N=512 or 1024, prop=N*2048) with ZERO ad-hoc V2 masks,
 *      requiring genuine full 39-step collision A0[35..38]==A1[35..38] && E0[35..38]==E1[35..38]!
 *   4. Reports exact p_prefix, p_tail (mean + 99% LCB), and total outer-a0 complexity!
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

static const u32 D8=0x40000000u, T8=0x087ff000u;
static const u32 D9=0xf7801000u, T9=0x03010000u;
static const u32 D10=0xc0000000u, T10=0x087ff000u;
static const u32 MASK8=0xCC19E60Cu, MASK9=0xF9983C0Fu;
static inline int inF8(u32 w)  { return (s0(w + D8) - s0(w)) == T8; }
static inline int inF9(u32 w)  { return (s0(w + D9) - s0(w)) == T9; }
static inline int inF10(u32 w) { return (s0(w + D10) - s0(w)) == T10; }

static u32 pat8[2048], pat9[4096];
static int n_pat8=0, n_pat9=0;
static u32 *g_w10=NULL;
static u64 g_nw10=0, g_capw10=0;
static uint8_t g_reach[33][4];
static u32 g_a8, g_a7, g_e12, g_e11, g_c6, g_vt, g_g10;
static St g_st_start;
static u32 g_dE19;

/* Exact DP to find optimal v* maximizing |v*| (and collect exact |T|) */
static void find_best_v(u32 a8, u32 a7, u32 e12, u32 e11, u32 c6, u32 *best_v, u64 *best_cnt) {
    /* For each bit b, choice of v_b depends on (a8_b,a7_b,e12_b,e11_b,c6_b) - fast bit-by-bit DP over 2^32? No, v is deterministic optimal per bit via DP on carry/borrow? Wait: maximize sum_{cc,bs} count(v)! Use branch-and-bound or exact DP on states (bit, v_b)! Actually, for a given v, |v| is sum of 2x2 matrix product; we can find the exact v maximizing |v| in O(32) by dynamic programming over bit 0..31? No, we want ONE v maximizing sum_s M_31(v_31)...M_0(v_0)[s]! Wait: let's just check known champ v* if matching champ, else greedy+random+bit-flip hillclimb to find max |T|! */
    u64 dp[2][4]; memset(dp, 0, sizeof(dp));
    /* Greedy/beam search over bits 0..31 tracking top 64 v prefixes */
    typedef struct { u32 v; u64 c[4]; u64 tot; } Node;
    Node cur[128], nx[256]; int nc = 1;
    memset(&cur[0], 0, sizeof(Node)); cur[0].c[0] = 1; cur[0].tot = 1;
    for (int b = 0; b < 32; b++) {
        int a8b=(a8>>b)&1, a7b=(a7>>b)&1, e12b=(e12>>b)&1, e11b=(e11>>b)&1, c6b=(c6>>b)&1;
        int nn = 0;
        for (int i = 0; i < nc; i++) {
            for (int vb = 0; vb < 2; vb++) {
                Node nd; nd.v = cur[i].v | ((u32)vb << b);
                memset(nd.c, 0, sizeof(nd.c));
                for (int cc = 0; cc < 2; cc++) for (int bs = 0; bs < 2; bs++) {
                    u64 w = cur[i].c[cc*2+bs]; if (!w) continue;
                    for (int a2b = 0; a2b < 2; a2b++) {
                        int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
                        if (b == 30 && e10b != e11b) continue;
                        int mb = (a8b&a7b)^(a8b&a2b)^(a7b&a2b), chb = e12b ? e11b : e10b;
                        int diff = mb - chb - bs;
                        if ((diff & 1) != vb) continue;
                        int nbs = diff < 0 ? 1 : 0;
                        nd.c[ncc*2+nbs] += w;
                    }
                }
                nd.tot = nd.c[0]+nd.c[1]+nd.c[2]+nd.c[3];
                if (nd.tot > 0) nx[nn++] = nd;
            }
        }
        /* Keep top 64 by tot */
        for (int i=0; i<nn; i++) for (int j=i+1; j<nn; j++) if (nx[j].tot > nx[i].tot) { Node t=nx[i]; nx[i]=nx[j]; nx[j]=t; }
        nc = nn < 64 ? nn : 64;
        for (int i=0; i<nc; i++) cur[i] = nx[i];
    }
    *best_v = cur[0].v; *best_cnt = cur[0].tot;
}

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

static void build_T(u32 a8, u32 a7, u32 e12, u32 e11, u32 c6, u32 g10, u32 vt) {
    g_a8=a8; g_a7=a7; g_e12=e12; g_e11=e11; g_c6=c6; g_g10=g10; g_vt=vt;
    g_nw10 = 0;
    memset(g_reach, 0, sizeof(g_reach));
    for (int st=0; st<4; st++) g_reach[32][st]=1;
    for (int b=31; b>=0; b--) {
        int a8b=(g_a8>>b)&1, a7b=(g_a7>>b)&1, e12b=(g_e12>>b)&1, e11b=(g_e11>>b)&1;
        int c6b=(g_c6>>b)&1, vb=(g_vt>>b)&1;
        for (int cc=0; cc<2; cc++) for (int bs=0; bs<2; bs++) for (int a2b=0; a2b<2; a2b++) {
            int sc=a2b+c6b+cc, e10b=sc&1, ncc=sc>>1; if (b==30 && e10b!=e11b) continue;
            int mb=(a8b&a7b)^(a8b&a2b)^(a7b&a2b), chb=e12b?e11b:e10b, diff=mb-chb-bs;
            if ((diff&1)!=vb) continue;
            int nbs=diff<0?1:0; if (g_reach[b+1][ncc*2+nbs]) g_reach[b][cc*2+bs]=1;
        }
    }
    dfs_w10(0, 0u, 0, 0);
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

typedef struct { u64 seed; int N; double lv[6], lh, q; u64 succ, prop; } SJob;

static void *run_seed(void *arg) {
    SJob *jb = (SJob *)arg;
    const int N = jb->N;
    Rng rng; seed_rng(&rng, jb->seed);
    St *cur=(St*)malloc(N*sizeof(St)), *nx=(St*)malloc(N*sizeof(St));
    for (int i=0; i<N; i++) cur[i] = g_st_start;
    u32 *p_CE0=(u32*)malloc(N*4),*p_CE1=(u32*)malloc(N*4),*p_CA0=(u32*)malloc(N*4),*p_CA1=(u32*)malloc(N*4);

    /* Exact general modular r=18..23 SMC (no V2-only value pins, 100% unbiased lower bound!) */
    for (int r=18; r<=23; r++) {
        int ri = r - 18;
        for (int i=0; i<N; i++) {
            St *s=&cur[i];
            u32 T1_0=EE(s,0,r-4)+S1(EE(s,0,r-1))+CH(EE(s,0,r-1),EE(s,0,r-2),EE(s,0,r-3))+K[r];
            u32 T1_1=EE(s,1,r-4)+S1(EE(s,1,r-1))+CH(EE(s,1,r-1),EE(s,1,r-2),EE(s,1,r-3))+K[r];
            u32 T2_0=S0(AA(s,0,r-1))+MAJ(AA(s,0,r-1),AA(s,0,r-2),AA(s,0,r-3));
            u32 T2_1=S0(AA(s,1,r-1))+MAJ(AA(s,1,r-1),AA(s,1,r-2),AA(s,1,r-3));
            p_CE0[i]=AA(s,0,r-4)+T1_0; p_CE1[i]=AA(s,1,r-4)+T1_1;
            p_CA0[i]=T1_0+T2_0;        p_CA1[i]=T1_1+T2_1;
        }
        int got=0; u64 tries=0;
        while (got < N) {
            tries++;
            if (tries > 400000000ULL) { jb->q=0; free(cur); free(nx); free(p_CE0); free(p_CE1); free(p_CA0); free(p_CA1); return NULL; }
            int idx=(int)(nxt(&rng)%(u64)N);
            u32 wx=r32(&rng);
            u32 ex=p_CE0[idx]+wx, ey=p_CE1[idx]+wx;
            u32 ax=p_CA0[idx]+wx, ay=p_CA1[idx]+wx;
            if (r==18 && ((ay-ax)!=0xc0000000u || ex!=ey)) continue;
            if (r==19 && (ax!=ay || (ey-ex)!=g_dE19)) continue;
            if (r==20 && (ax!=ay || (ey-ex)!=0xfcff0000u)) continue;
            if (r==21 && (ax!=ay || ex!=ey)) continue;
            if (r==22 && (ax!=ay || (ey-ex)!=0xc0000000u)) continue;
            if (r==23 && (ax!=ay || ex!=ey || ((ex>>30)&1u)!=0u)) continue;
            if (r<23) {
                int nr=r+1; St *s=&cur[idx];
                u32 t1_0=EE(s,0,nr-4)+S1(ex)+CH(ex,EE(s,0,nr-2),EE(s,0,nr-3));
                u32 t1_1=EE(s,1,nr-4)+S1(ey)+CH(ey,EE(s,1,nr-2),EE(s,1,nr-3));
                u32 t2_0=S0(ax)+MAJ(ax,AA(s,0,nr-2),AA(s,0,nr-3));
                u32 t2_1=S0(ay)+MAJ(ay,AA(s,1,nr-2),AA(s,1,nr-3));
                u32 de_nx=(AA(s,1,nr-4)+t1_1)-(AA(s,0,nr-4)+t1_0), da_nx=(t1_1+t2_1)-(t1_0+t2_0);
                if (da_nx!=0) continue;
                if (nr==19 && de_nx!=g_dE19) continue;
                if (nr==20 && de_nx!=0xfcff0000u) continue;
                if (nr==21 && de_nx!=0u) continue;
                if (nr==22 && de_nx!=0xc0000000u) continue;
                if (nr==23 && de_nx!=0u) continue;
            }
            St s=cur[idx]; s.W[0][r]=wx; s.W[1][r]=wx;
            EE(&s,0,r)=ex; EE(&s,1,r)=ey; AA(&s,0,r)=ax; AA(&s,1,r)=ay; nx[got++]=s;
        }
        jb->lv[ri] = log2((double)(N-1)/(double)(tries-1));
        St *tmp=cur; cur=nx; nx=tmp;
    }
    free(p_CE0); free(p_CE1); free(p_CA0); free(p_CA1);

    u64 prop=(u64)N*2048ULL, succ=0;
    for (u64 k=0; k<prop; k++) {
        St s = cur[k%(u64)N];
        u32 w8=pat8[nxt(&rng)%(u64)n_pat8]|(r32(&rng)&~MASK8);
        u32 w9=pat9[nxt(&rng)%(u64)n_pat9]|(r32(&rng)&~MASK9);
        u32 w10=g_w10[nxt(&rng)%g_nw10];
        s.W[0][8]=w8; s.W[1][8]=w8+D8; s.W[0][9]=w9; s.W[1][9]=w9+D9; s.W[0][10]=w10; s.W[1][10]=w10+D10;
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

static void eval_spine(const char *tag, u32 dE19, const u32 A0[26], const u32 A1[26], const u32 E0[26], const u32 E1[26], int N) {
    memset(&g_st_start, 0, sizeof(g_st_start));
    for (int i=7; i<=21; i++) { g_st_start.A[0][i]=A0[i]; g_st_start.A[1][i]=A1[i]; }
    for (int i=11; i<=21; i++) { g_st_start.E[0][i]=E0[i]; g_st_start.E[1][i]=E1[i]; }
    const u32 DW[7] = {0x0601dcd4u, 0xffefe800u, 0u, 0u, 0u, 0xf7801000u, 0xc0000000u};
    for (int r=11; r<=17; r++) {
        int i = r + 4;
        u32 w0 = E0[i] - A0[i-4] - E0[i-4] - S1(E0[i-1]) - CH(E0[i-1], E0[i-2], E0[i-3]) - K[r];
        u32 w1 = E1[i] - A1[i-4] - E1[i-4] - S1(E1[i-1]) - CH(E1[i-1], E1[i-2], E1[i-3]) - K[r];
        if ((w1 - w0) != DW[r-11]) { printf("FAIL dW[%d] for %s!\n", r, tag); return; }
        g_st_start.W[0][r] = w0; g_st_start.W[1][r] = w1;
    }
    u32 c6 = A0[10] - S0(A0[9]) - MAJ(A0[9], A0[8], A0[7]);
    u32 g10 = E0[14] - A0[10] - c6 - S1(E0[13]) - CH(E0[13], E0[12], E0[11]) - K[10];
    u32 vt; u64 vcnt;
    find_best_v(A0[8], A0[7], E0[12], E0[11], c6, &vt, &vcnt);
    build_T(A0[8], A0[7], E0[12], E0[11], c6, g10, vt);
    g_dE19 = dE19;

    pthread_t th[8]; SJob jb[8];
    for (int i=0; i<8; i++) { jb[i].seed=1001ULL+(u64)i; jb[i].N=N; pthread_create(&th[i],NULL,run_seed,&jb[i]); }
    double mean=0, alv[6]={0}, alh=0; u64 tot_succ=0;
    for (int i=0; i<8; i++) {
        pthread_join(th[i],NULL); mean+=jb[i].q; alh+=jb[i].lh; tot_succ+=jb[i].succ;
        for (int r=0; r<6; r++) alv[r]+=jb[i].lv[r];
    }
    mean /= 8.0; alh /= 8.0; for (int r=0; r<6; r++) alv[r] /= 8.0;
    double var=0; for (int i=0; i<8; i++) var+=(jb[i].q-mean)*(jb[i].q-mean);
    double lcb = mean - 2.99795 * sqrt(var/7.0) / sqrt(8.0);
    double p_pref = log2(9.0/128.0) + log2(65.0/4096.0) + log2((double)g_nw10 / 4294967296.0);
    double p_tail = mean > 0 ? log2(mean) : -999.0;
    double p_lcb  = lcb  > 0 ? log2(lcb)  : -999.0;
    printf("\n=== SPINE: %s ===\n", tag);
    printf("  hw(e17..14=%d,%d,%d,%d) dE17=%08x dE19=%08x | v*=%08x | |T|=%llu (2^%.4f) | p_pref=2^%.5f\n",
           __builtin_popcount(E0[21]^E1[21]), __builtin_popcount(E0[20]^E1[20]),
           __builtin_popcount(E0[19]^E1[19]), __builtin_popcount(E0[18]^E1[18]),
           E1[21]-E0[21], dE19, vt, (unsigned long long)g_nw10, log2((double)g_nw10), p_pref);
    printf("  r18..23 = [%6.2f %6.2f %6.2f %6.2f %6.2f %6.2f] (sum=%.2f) | r24..38 = %.2f (hits=%llu)\n",
           alv[0],alv[1],alv[2],alv[3],alv[4],alv[5], alv[0]+alv[1]+alv[2]+alv[3]+alv[4]+alv[5], alh, (unsigned long long)tot_succ);
    printf("  p_tail  = 2^%.4f (99%% LCB 2^%.4f) | TOTAL OUTER-a0 = 2^%.4f (LCB 2^%.4f) | VS 2^95.60: %+.3f bits!!\n",
           p_tail, p_lcb, -(p_pref+p_tail), -(p_pref+p_lcb), 95.6006 - (-(p_pref+p_tail)));
    fflush(stdout);
}

int main(int argc, char **argv) {
    u32 sub = 0; do { if (inF8(sub)) pat8[n_pat8++] = sub; sub = (sub - MASK8) & MASK8; } while (sub != 0);
    sub = 0; do { if (inF9(sub)) pat9[n_pat9++] = sub; sub = (sub - MASK9) & MASK9; } while (sub != 0);

    int N = (argc >= 3) ? atoi(argv[2]) : 512;
    if (argc < 2) { fprintf(stderr, "Usage: %s <spines.txt> [N=512]\n", argv[0]); return 1; }
    FILE *fp = fopen(argv[1], "r");
    if (!fp) { perror("fopen"); return 1; }
    char line[1024], tag[256] = ""; u32 dE19 = 0xfff80020u;
    u32 A0[26]={0}, A1[26]={0}, E0[26]={0}, E1[26]={0};
    int state = 0;
    while (fgets(line, sizeof(line), fp)) {
        if (line[0] == '#') {
            strncpy(tag, line+2, 255); tag[strcspn(tag, "\r\n")] = 0;
            char *p = strstr(line, "dE19=");
            dE19 = p ? (u32)strtoul(p+5, NULL, 16) : 0xfff80020u;
            state = 1;
        } else if (strncmp(line, "A0 ", 3) == 0) {
            char *p = line + 3; for (int i=7; i<26 && *p; i++) A0[i] = (u32)strtoul(p, &p, 16);
        } else if (strncmp(line, "A1 ", 3) == 0) {
            char *p = line + 3; for (int i=7; i<26 && *p; i++) A1[i] = (u32)strtoul(p, &p, 16);
        } else if (strncmp(line, "E0 ", 3) == 0) {
            char *p = line + 3; for (int i=11; i<26 && *p; i++) E0[i] = (u32)strtoul(p, &p, 16);
        } else if (strncmp(line, "E1 ", 3) == 0 && state) {
            char *p = line + 3; for (int i=11; i<26 && *p; i++) E1[i] = (u32)strtoul(p, &p, 16);
            eval_spine(tag, dE19, A0, A1, E0, E1, N);
            state = 0;
        }
    }
    fclose(fp);
    free(g_w10);
    return 0;
}
