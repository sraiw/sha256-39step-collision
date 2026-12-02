/*
 * exp_r39_18c_global_opt_52bases.c — Fixed (Zero-Truncation) 52-Base Multi-E[11] Sweep
 * + Global Centroid-Anchor Exhaustive Optimization for k=5,6,7 + Exact 2^32 Split-DP Verification!
 *
 * Build & Run (M3, 4 threads):
 *   clang -O3 -mcpu=apple-m3 -pthread -Wall -Wextra -Werror exp_r39_18c_global_opt_52bases.c -lm -o /tmp/r39_18c && /tmp/r39_18c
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

static const u32 K[18] = {
 0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
 0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
 0xe49b69c1u,0xefbe4786u
};
static inline u32 ror(u32 x, int n) { return (x >> n) | (x << (32 - n)); }
static inline u32 S0(u32 x) { return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22); }
static inline u32 S1(u32 x) { return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25); }
static inline u32 s0(u32 x) { return ror(x, 7) ^ ror(x, 18) ^ (x >> 3); }
static inline u32 s1(u32 x) { return ror(x, 17) ^ ror(x, 19) ^ (x >> 10); }
static inline u32 CH(u32 e, u32 f, u32 g) { return (e & f) ^ (~e & g); }
static inline u32 MJ(u32 a, u32 b, u32 c) { return (a & b) ^ (a & c) ^ (b & c); }
static inline int inF10(u32 w) { return (s0(w + 0xc0000000u) - s0(w)) == 0x087ff000u; }

static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}
static inline u64 sm64(u64 *s) {
    u64 z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static u32 Av0[22], Av1[22], Ev0[22], Ev1[22], Wv0[18], Wv1[18];
static u32 dA_mod[22], dE_mod[22], dW_mod[18];
static u32 ds0_11, ds0_12, d9_base, req_dS1_12;
static uint8_t f10_lo[65536], f10_hi[65536];

static void init_v2(void) {
    const u32 CV[8] = {0xaa79ff87u,0x65c5bb49u,0xd0a84bfdu,0x90ccc398u,0xfac64fb6u,0x4ff7998au,0xb1af5ec5u,0xaa1ed4d5u};
    const u32 MX[16] = {0x8334d670u,0x3813877eu,0xf19d46d5u,0x77556fc4u,0x902f98c7u,0x0500282cu,0xa4235533u,0x9100e365u,
                        0xa76f5fe2u,0x5eb3226du,0xdd603088u,0x00a467b3u,0xa95af91eu,0xb06304adu,0x43660038u,0xd80d950fu};
    const u32 DL[16] = {0,0,0,0,0,0,0,0, 0x40000000u,0xf7801000u,0xc0000000u,0x0601dcd4u,0xffefe800u,0,0,0};
    u32 W0[18], W1[18];
    for (int i = 0; i < 16; i++) { W0[i] = MX[i]; W1[i] = MX[i] + DL[i]; }
    for (int i = 16; i < 18; i++) {
        W0[i] = s1(W0[i-2]) + W0[i-7] + s0(W0[i-15]) + W0[i-16];
        W1[i] = s1(W1[i-2]) + W1[i-7] + s0(W1[i-15]) + W1[i-16];
    }
    for (int j = 0; j < 4; j++) { Av0[3-j] = Av1[3-j] = CV[j]; Ev0[3-j] = Ev1[3-j] = CV[4+j]; }
    for (int r = 0; r < 18; r++) {
        int i = r + 4;
        u32 e0 = Av0[i-4] + Ev0[i-4] + S1(Ev0[i-1]) + CH(Ev0[i-1],Ev0[i-2],Ev0[i-3]) + K[r] + W0[r];
        Av0[i] = e0 - Av0[i-4] + S0(Av0[i-1]) + MJ(Av0[i-1],Av0[i-2],Av0[i-3]); Ev0[i] = e0;
        u32 e1 = Av1[i-4] + Ev1[i-4] + S1(Ev1[i-1]) + CH(Ev1[i-1],Ev1[i-2],Ev1[i-3]) + K[r] + W1[r];
        Av1[i] = e1 - Av1[i-4] + S0(Av1[i-1]) + MJ(Av1[i-1],Av1[i-2],Av1[i-3]); Ev1[i] = e1;
        Wv0[r] = W0[r]; Wv1[r] = W1[r]; dW_mod[r] = W1[r] - W0[r];
    }
    for (int i = 0; i < 22; i++) { dA_mod[i] = Av1[i] - Av0[i]; dE_mod[i] = Ev1[i] - Ev0[i]; }
    ds0_11 = s0(Wv1[11]) - s0(Wv0[11]); ds0_12 = s0(Wv1[12]) - s0(Wv0[12]);
    d9_base = (Ev1[13] - S1(Ev1[12])) - (Ev0[13] - S1(Ev0[12]));
    req_dS1_12 = dE_mod[13] - d9_base;
    u32 w_ok = 0;
    for (u32 x = 0; x < (1u << 20); x++) {
        u32 t = ((x & 0xFFFFu) << 16) | ((x * 2654435761u) & 0xFFFFu);
        if (inF10(t)) { w_ok = t; break; }
    }
    u32 ok_hi = w_ok & 0xFFFF0000u, ok_lo = w_ok & 0xFFFFu;
    for (u32 lo = 0; lo < 65536; lo++) f10_lo[lo] = (uint8_t)inF10(ok_hi | lo);
    for (u32 hi = 0; hi < 65536; hi++) f10_hi[hi] = (uint8_t)inF10((hi << 16) | ok_lo);
}

static u32 *g_F11 = NULL, *g_F12 = NULL; static u64 g_nF11 = 0, g_nF12 = 0;
typedef struct { int tid, nt; u32 *b11, *b12; u64 c11, c12, cap11, cap12; } PreArg;
static void *pre_thr(void *arg) {
    PreArg *pa = (PreArg *)arg;
    u64 lo = ((u64)pa->tid * (1ULL << 32)) / (u64)pa->nt, hi = ((u64)(pa->tid + 1) * (1ULL << 32)) / (u64)pa->nt;
    pa->cap11 = 1 << 18; pa->cap12 = 1 << 20;
    pa->b11 = (u32 *)malloc(pa->cap11 * 4); pa->b12 = (u32 *)malloc(pa->cap12 * 4);
    pa->c11 = pa->c12 = 0;
    const u32 dw11 = dW_mod[11], ds11 = ds0_11, dw12 = dW_mod[12], ds12 = ds0_12;
    for (u64 w = lo; w < hi; w++) {
        u32 x = (u32)w, sx = s0(x);
        if ((s0(x + dw11) - sx) == ds11) {
            if (pa->c11 == pa->cap11) { pa->cap11 *= 2; pa->b11 = (u32 *)realloc(pa->b11, pa->cap11 * 4); }
            pa->b11[pa->c11++] = x;
        }
        if ((s0(x + dw12) - sx) == ds12) {
            if (pa->c12 == pa->cap12) { pa->cap12 *= 2; pa->b12 = (u32 *)realloc(pa->b12, pa->cap12 * 4); }
            pa->b12[pa->c12++] = x;
        }
    }
    return NULL;
}
static void build_F11_F12(int nt) {
    pthread_t th[8]; PreArg pa[8];
    for (int t = 0; t < nt; t++) { pa[t].tid = t; pa[t].nt = nt; pthread_create(&th[t], NULL, pre_thr, &pa[t]); }
    for (int t = 0; t < nt; t++) { pthread_join(th[t], NULL); g_nF11 += pa[t].c11; g_nF12 += pa[t].c12; }
    g_F11 = (u32 *)malloc(g_nF11 * 4); g_F12 = (u32 *)malloc(g_nF12 * 4);
    u64 p11 = 0, p12 = 0;
    for (int t = 0; t < nt; t++) {
        memcpy(g_F11 + p11, pa[t].b11, pa[t].c11 * 4); p11 += pa[t].c11; free(pa[t].b11);
        memcpy(g_F12 + p12, pa[t].b12, pa[t].c12 * 4); p12 += pa[t].c12; free(pa[t].b12);
    }
}

static inline double exact_sl(u32 dv, u32 bmask) {
    u64 dp0 = 1, dp1 = 0;
    for (int b = 0; b < 32; b++) {
        u32 db = (dv >> b) & 1u, inB = (bmask >> b) & 1u;
        u64 nd0 = 0, nd1 = 0;
        if (dp0 && (inB || db == 0u)) { nd0 += dp0; if (db) nd1 += dp0; else nd0 += dp0; }
        if (dp1 && (inB || db == 1u)) { if (db) nd1 += dp1; else nd0 += dp1; nd1 += dp1; }
        dp0 = nd0; dp1 = nd1;
    }
    return (double)(dp0 + dp1) / 4294967296.0;
}

static u64 exact_T_split_dp(u32 a8, u32 a7, u32 e12, u32 e11, u32 c6, u32 g10, u32 vt, u32 rb) {
    u64 c_lo[8] = {0};
    for (u32 lo = 0; lo < 65536; lo++) {
        u32 e10 = lo + (c6 & 0xFFFFu);
        u32 cc = e10 >> 16;
        u32 w10 = (g10 & 0xFFFFu) - lo;
        u32 bw = (w10 >> 31) & 1u;
        if (!f10_lo[w10 & 0xFFFFu]) continue;
        u32 mj = MJ(a8 & 0xFFFFu, a7 & 0xFFFFu, lo);
        u32 ch = CH(e12 & 0xFFFFu, e11 & 0xFFFFu, e10 & 0xFFFFu);
        u32 vv = mj - ch;
        if ((vv & 0xFFFFu) != (vt & 0xFFFFu)) continue;
        u32 bv = (vv >> 31) & 1u;
        c_lo[(cc << 2) | (bv << 1) | bw]++;
    }
    u64 tot = 0;
    u32 a8h = a8 >> 16, a7h = a7 >> 16, e12h = e12 >> 16, e11h = e11 >> 16;
    u32 c6h = c6 >> 16, g10h = g10 >> 16, vth = vt >> 16;
    for (int st = 0; st < 8; st++) {
        if (!c_lo[st]) continue;
        u32 cc = (u32)(st >> 2), bv = (u32)((st >> 1) & 1), bw = (u32)(st & 1);
        u64 cnt = 0;
        for (u32 hi = 0; hi < 65536; hi++) {
            u32 e10h = (hi + c6h + cc) & 0xFFFFu;
            if (((e10h >> 14) & 1u) != rb) continue;
            u32 w10h = (g10h - hi - bw) & 0xFFFFu;
            if (!f10_hi[w10h]) continue;
            u32 mj = MJ(a8h, a7h, hi);
            u32 ch = CH(e12h, e11h, e10h);
            if (((mj - ch - bv) & 0xFFFFu) == vth) cnt++;
        }
        tot += c_lo[st] * cnt;
    }
    return tot;
}

typedef struct { u32 E17, E16, E15, E14, E13; } Base;
static Base g_bases[256]; static int g_nbases = 0;
static void load_file(const char *fn) {
    FILE *f = fopen(fn, "r"); if (!f) return;
    char ln[256];
    while (fgets(ln, sizeof(ln), f) && g_nbases < 256) {
        u32 a,b,c,d,e;
        if (sscanf(ln, "%x %x %x %x %x", &a,&b,&c,&d,&e) == 5) {
            int dup = 0;
            for (int i=0; i<g_nbases; i++)
                if (g_bases[i].E17==a && g_bases[i].E16==b && g_bases[i].E15==c && g_bases[i].E14==d && g_bases[i].E13==e) dup=1;
            if (!dup) g_bases[g_nbases++] = (Base){a,b,c,d,e};
        }
    }
    fclose(f);
}

typedef struct { u32 e11, a7, c6, g10, rb; } Sib;
typedef struct { u32 E15, E14, E13, E12, anc5, m5, vtop; int nsib, md; double top1_v, k5_full, k6_full; } TopRec;
static TopRec g_top[12];
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;
static int g_next_b = 0;

static void print_bits(u32 m) {
    printf("["); int f=1;
    for (int b=0;b<32;b++) if ((m>>b)&1u) { if (!f) printf(","); printf("%d",b); f=0; }
    printf("]");
}

static void *sweep_thr(void *arg) {
    (void)arg;
    Sib *sibs = (Sib *)malloc(4096 * sizeof(Sib));
    const int HSZ = 1 << 18;
    u32 *hk = (u32 *)malloc(HSZ * 4), *hc = (u32 *)malloc(HSZ * 4);
    for (;;) {
        pthread_mutex_lock(&g_mtx); int bi = g_next_b++; pthread_mutex_unlock(&g_mtx);
        if (bi >= g_nbases) break;
        const Base *br = &g_bases[bi];
        u32 A0[22], A1[22], E0[22], E1[22];
        for (int i = 14; i < 22; i++) { A0[i] = Av0[i]; A1[i] = Av1[i]; }
        for (int i = 18; i < 22; i++) { E0[i] = Ev0[i]; E1[i] = Ev1[i]; }
        E0[17]=br->E17; E0[16]=br->E16; E0[15]=br->E15; E0[14]=br->E14; E0[13]=br->E13;
        for (int i = 13; i <= 17; i++) E1[i] = E0[i] + dE_mod[i];
        int ok = 1;
        for (int k = 17; k >= 13; k--) {
            A0[k-4] = E0[k] - A0[k] + S0(A0[k-1]) + MJ(A0[k-1], A0[k-2], A0[k-3]);
            A1[k-4] = (k - 4 >= 12) ? (A0[k-4] + dA_mod[k-4]) : A0[k-4];
            if ((E1[k] + S0(A1[k-1]) + MJ(A1[k-1], A1[k-2], A1[k-3])) != (A1[k-4] + A1[k])) { ok = 0; break; }
        }
        if (!ok) continue;
        u32 C12_0 = E0[16]-A0[12]-S1(E0[15])-CH(E0[15],E0[14],E0[13])-K[12];
        u32 C12_1 = E1[16]-A1[12]-S1(E1[15])-CH(E1[15],E1[14],E1[13])-K[12];
        if ((C12_1 - C12_0 - dE_mod[12]) != dW_mod[12]) continue;
        u32 req_dch11 = dE_mod[15] - (S1(E1[14]) - S1(E0[14])) - dW_mod[11];
        u32 req_dch10 = (E1[14] - S1(E1[13])) - (E0[14] - S1(E0[13])) - dW_mod[10];
        u32 t2_12_0 = S0(A0[11]) + MJ(A0[11], A0[10], A0[9]), t2_12_1 = S0(A1[11]) + MJ(A1[11], A1[10], A1[9]);
        u32 a9=A0[9], a10=A0[10], a11=A0[11], a12=A0[12], a12_1=A1[12];
        u32 a10_m_s0a9 = a10 - S0(a9), s0_a10 = S0(a10);
        u32 c11_base = E0[15]-a11-S1(E0[14])-K[11], g10_base = E0[14]-a10-S1(E0[13])-K[10];

        for (u64 i12 = 0; i12 < g_nF12; i12++) {
            u32 e12 = C12_0 - g_F12[i12];
            if ((e12 >> 30) & 1u) continue;
            u32 e12_1 = e12 + 0x40000000u;
            if ((S1(e12_1) - S1(e12)) != req_dS1_12) continue;
            if ((CH(E1[14], E1[13], e12_1) - CH(E0[14], E0[13], e12)) != req_dch11) continue;
            u32 a8 = e12 - a12 + t2_12_0;
            if ((e12_1 + t2_12_1) != (a8 + a12_1)) continue;
            u32 C11 = c11_base - CH(E0[14], E0[13], e12);
            u32 a7_base = s0_a10 + MJ(a10, a9, a8) - a11;
            int nsib = 0, md = 32;
            for (u64 i11 = 0; i11 < g_nF11; i11++) {
                u32 e11 = C11 - g_F11[i11];
                if ((CH(E1[13], e12_1, e11) - CH(E0[13], e12, e11)) != req_dch10) continue;
                u32 a7 = e11 + a7_base, c6 = a10_m_s0a9 - MJ(a9, a8, a7);
                int diff = __builtin_popcount((a8 ^ a7) ^ (~e12));
                if (diff < md) md = diff;
                if (nsib < 4096) sibs[nsib++] = (Sib){e11, a7, c6, g10_base - c6 - CH(E0[13], e12, e11), (e11 >> 30) & 1u};
            }
            if (nsib == 0 || md > 10) continue;
            memset(hc, 0, HSZ * 4);
            u64 rs = 0x55AA1234ULL ^ e12 ^ br->E13, ns = 500000ULL;
            for (u64 i = 0; i < ns; i++) {
                const Sib *s = &sibs[sm64(&rs) % (u64)nsib];
                u32 a2 = (u32)sm64(&rs), e10 = a2 + s->c6;
                if (((e10 >> 30) & 1u) != s->rb || !inF10(s->g10 - a2)) continue;
                u32 v = MJ(a8, s->a7, a2) - CH(e12, s->e11, e10);
                u32 h = (v * 2654435761u) & (HSZ - 1);
                for (int pr = 0; pr < 32; pr++) {
                    if (!hc[h]) { hk[h] = v; hc[h] = 1; break; }
                    if (hk[h] == v) { hc[h]++; break; }
                    h = (h + 1u) & (HSZ - 1);
                }
            }
            /* FIXED: true top-128 extraction (NO hash-table truncation!) */
            u32 tv[128], tc[128]; int ntv = 0;
            for (int h = 0; h < HSZ; h++) if (hc[h] >= 2u) {
                if (ntv < 128) { tv[ntv]=hk[h]; tc[ntv]=hc[h]; ntv++; }
                else {
                    int mn=0; for (int j=1;j<128;j++) if (tc[j]<tc[mn]) mn=j;
                    if (hc[h]>tc[mn]) { tv[mn]=hk[h]; tc[mn]=hc[h]; }
                }
            }
            if (!ntv) continue;
            for (int i=0;i<ntv;i++) for (int j=i+1;j<ntv;j++) if (tc[j]>tc[i]){u32 x=tc[i];tc[i]=tc[j];tc[j]=x;x=tv[i];tv[i]=tv[j];tv[j]=x;}
            double sc = ((double)nsib * 4294967296.0) / (double)ns;
            /* Greedy k=5, k=6 across top-16 anchors! */
            double best5 = 0, best6 = 0; u32 bm5 = 0, ba5 = tv[0];
            int na = ntv < 16 ? ntv : 16;
            for (int a = 0; a < na; a++) {
                u32 anc = tv[a], m = 0;
                for (int st = 1; st <= 6; st++) {
                    int bb = -1; double bv = -1.0;
                    for (int b = 0; b < 32; b++) {
                        if ((m >> b) & 1u) continue;
                        u32 tm = m | (1u << b);
                        double s = 0; for (int i = 0; i < ntv; i++) s += (double)tc[i] * exact_sl(tv[i] - anc, tm);
                        if (s > bv) { bv = s; bb = b; }
                    }
                    if (bb >= 0) m |= (1u << bb);
                    if (st == 5 && bv > best5) { best5 = bv; bm5 = m; ba5 = anc; }
                    if (st == 6 && bv > best6) { best6 = bv; }
                }
            }
            TopRec rec = {br->E15, br->E14, br->E13, e12, ba5, bm5, tv[0], nsib, md, tc[0]*sc, best5*sc, best6*sc};
            pthread_mutex_lock(&g_mtx);
            if (rec.k5_full > g_top[11].k5_full) {
                int p = 11; while (p > 0 && rec.k5_full > g_top[p-1].k5_full) { g_top[p] = g_top[p-1]; p--; }
                g_top[p] = rec;
            }
            pthread_mutex_unlock(&g_mtx);
        }
    }
    free(sibs); free(hk); free(hc);
    return NULL;
}

/* Deep exact-DP & global centroid-anchor optimizer for a specific (E15..E12) */
static void deep_exact_opt(const char *tag, u32 e15, u32 e14, u32 e13, u32 e12) {
    u32 A0[22], E0[22], E1[22];
    for (int i = 14; i < 22; i++) A0[i] = Av0[i];
    for (int i = 18; i < 22; i++) { E0[i] = Ev0[i]; E1[i] = Ev1[i]; }
    E0[17]=0xa87dbd19u; E0[16]=0xbc4a3994u; E0[15]=e15; E0[14]=e14; E0[13]=e13;
    for (int i = 13; i <= 17; i++) E1[i] = E0[i] + dE_mod[i];
    for (int k = 17; k >= 13; k--) A0[k-4] = E0[k] - A0[k] + S0(A0[k-1]) + MJ(A0[k-1], A0[k-2], A0[k-3]);
    u32 req_dch10 = (E1[14] - S1(E1[13])) - (E0[14] - S1(E0[13])) - dW_mod[10];
    u32 a9=A0[9], a10=A0[10], a11=A0[11], a12=A0[12];
    u32 a8 = e12 - a12 + S0(a11) + MJ(a11, a10, a9);
    u32 C11 = E0[15]-a11-S1(E0[14])-K[11] - CH(E0[14], E0[13], e12);
    u32 a7_base = S0(a10) + MJ(a10, a9, a8) - a11;
    u32 a10_m_s0a9 = a10 - S0(a9), g10_base = E0[14]-a10-S1(E0[13])-K[10];
    u32 e12_1 = e12 + 0x40000000u;

    Sib *sibs = (Sib *)malloc(4096 * sizeof(Sib)); int nsib = 0;
    for (u64 i11 = 0; i11 < g_nF11; i11++) {
        u32 e11 = C11 - g_F11[i11];
        if ((CH(E1[13], e12_1, e11) - CH(E0[13], e12, e11)) != req_dch10) continue;
        u32 a7 = e11 + a7_base, c6 = a10_m_s0a9 - MJ(a9, a8, a7);
        sibs[nsib++] = (Sib){e11, a7, c6, g10_base - c6 - CH(E0[13], e12, e11), (e11 >> 30) & 1u};
    }

    /* Dense sampling: 6M samples -> true top-256 v's */
    const int HSZ = 1 << 19;
    u32 *hk = (u32 *)malloc(HSZ * 4), *hc = (u32 *)calloc(HSZ, 4);
    u64 rs = 0x1122334455ULL ^ e12 ^ e13, ns = 6000000ULL;
    for (u64 i = 0; i < ns; i++) {
        const Sib *s = &sibs[sm64(&rs) % (u64)nsib];
        u32 a2 = (u32)sm64(&rs), e10 = a2 + s->c6;
        if (((e10 >> 30) & 1u) != s->rb || !inF10(s->g10 - a2)) continue;
        u32 v = MJ(a8, s->a7, a2) - CH(e12, s->e11, e10);
        u32 h = (v * 2654435761u) & (HSZ - 1);
        for (int pr = 0; pr < 64; pr++) {
            if (!hc[h]) { hk[h] = v; hc[h] = 1; break; }
            if (hk[h] == v) { hc[h]++; break; }
            h = (h + 1u) & (HSZ - 1);
        }
    }
    u32 tv[256], tc[256]; int ntv = 0;
    for (int h = 0; h < HSZ; h++) if (hc[h] >= 2u) {
        if (ntv < 256) { tv[ntv]=hk[h]; tc[ntv]=hc[h]; ntv++; }
        else { int mn=0; for (int j=1;j<256;j++) if (tc[j]<tc[mn]) mn=j; if (hc[h]>tc[mn]) { tv[mn]=hk[h]; tc[mn]=hc[h]; } }
    }
    free(hk); free(hc);
    for (int i=0;i<ntv;i++) for (int j=i+1;j<ntv;j++) if (tc[j]>tc[i]){u32 x=tc[i];tc[i]=tc[j];tc[j]=x;x=tv[i];tv[i]=tv[j];tv[j]=x;}
    double scale = ((double)nsib * 4294967296.0) / (double)ns;

    /* EXACT 2^32 split-DP check of top-1 single-bucket v*! */
    u64 exact_top1 = 0;
    for (int i = 0; i < nsib; i++) {
        /* quick DP feasibility filter */
        exact_top1 += exact_T_split_dp(a8, sibs[i].a7, e12, sibs[i].e11, sibs[i].c6, sibs[i].g10, tv[0], sibs[i].rb);
    }
    printf("\n==================== DEEP CENTROID OPT: %s (E12=%08x, %d sibs) ====================\n", tag, e12, nsib);
    printf("  EXACT 2^32 single-bucket v* = 0x%08x: EXACT |T(v*)| = %llu (%.2fM | est %.2fM | ABS 2^%.2f)\n",
           tv[0], (unsigned long long)exact_top1, (double)exact_top1/1e6, tc[0]*scale/1e6,
           9.807707 + (32.0 - log2((double)exact_top1)) + 74.3531);

    /* Test ALL top-48 anchors with greedy k=5,6,7 + coordinate ascent over (anc, mask)! */
    int na = ntv < 48 ? ntv : 48;
    for (int k = 5; k <= 7; k++) {
        double best_sc = 0; u32 best_m = 0, best_anc = tv[0];
        for (int a = 0; a < na; a++) {
            u32 anc = tv[a], m = 0;
            for (int st = 0; st < k; st++) {
                int bb = -1; double bv = -1.0;
                for (int b = 0; b < 32; b++) {
                    if ((m >> b) & 1u) continue;
                    u32 tm = m | (1u << b);
                    double s = 0; for (int i = 0; i < ntv; i++) s += (double)tc[i] * exact_sl(tv[i] - anc, tm);
                    if (s > bv) { bv = s; bb = b; }
                }
                if (bb >= 0) m |= (1u << bb);
            }
            /* Coordinate ascent: try swapping any bit in m + trying all 2^k toggles of anc on m! */
            int improved = 1;
            while (improved) {
                improved = 0;
                double cur = 0; for (int i = 0; i < ntv; i++) cur += (double)tc[i] * exact_sl(tv[i] - anc, m);
                /* Try 1-bit swap in mask */
                for (int b1 = 0; b1 < 32; b1++) if ((m >> b1) & 1u) {
                    for (int b2 = 0; b2 < 32; b2++) if (!((m >> b2) & 1u)) {
                        u32 tm = (m ^ (1u << b1)) | (1u << b2);
                        double s = 0; for (int i = 0; i < ntv; i++) s += (double)tc[i] * exact_sl(tv[i] - anc, tm);
                        if (s > cur + 1e-6) { cur = s; m = tm; improved = 1; }
                    }
                }
                /* Try shifting anc by +-2^b for any b in m (centroid optimization!) */
                for (int b = 0; b < 32; b++) if ((m >> b) & 1u) {
                    for (int sgn = -1; sgn <= 1; sgn += 2) {
                        u32 tanc = anc + (u32)sgn * (1u << b);
                        double s = 0; for (int i = 0; i < ntv; i++) s += (double)tc[i] * exact_sl(tv[i] - tanc, m);
                        if (s > cur + 1e-6) { cur = s; anc = tanc; improved = 1; }
                    }
                }
            }
            double sc = 0; for (int i = 0; i < ntv; i++) sc += (double)tc[i] * exact_sl(tv[i] - anc, m);
            if (sc > best_sc) { best_sc = sc; best_m = m; best_anc = anc; }
        }
        /* Independent 3M-sample validation of (best_anc, best_m) + exact Quad breakdown + active slots! */
        u32 qk[64]; double qs[64]={0}; int nq=0; double tot_s = 0;
        u64 n2 = 3000000ULL; double sc2 = ((double)nsib * 4294967296.0) / (double)n2;
        for (u64 i = 0; i < n2; i++) {
            const Sib *s = &sibs[sm64(&rs) % (u64)nsib];
            u32 a2 = (u32)sm64(&rs), e10 = a2 + s->c6;
            if (((e10 >> 30) & 1u) != s->rb || !inF10(s->g10 - a2)) continue;
            u32 v = MJ(a8, s->a7, a2) - CH(e12, s->e11, e10);
            double sl = exact_sl(v - best_anc, best_m);
            if (sl <= 0.0) continue;
            tot_s += sl;
            u32 ql = s->g10 & 0x0FFFFFFFu;
            int fq=-1; for (int j=0;j<nq;j++) if (qk[j]==ql){fq=j;break;}
            if (fq<0 && nq<64){fq=nq++;qk[fq]=ql;}
            if (fq>=0) qs[fq]+=sl;
        }
        for (int i=0;i<nq;i++) for (int j=i+1;j<nq;j++) if (qs[j]>qs[i]){double x=qs[i];qs[i]=qs[j];qs[j]=x;u32 y=qk[i];qk[i]=qk[j];qk[j]=y;}
        double exp_sl = 0; int nv_act = 0;
        for (int i = 0; i < ntv; i++) { double sl = exact_sl(tv[i] - best_anc, best_m); if (sl > 0) { exp_sl += sl; nv_act++; } }
        double mf = tot_s * sc2, m1 = mf * 0.633673;
        printf("  [CENTROID k=%d] anc=%08x m=%08x ", k, best_anc, best_m); print_bits(best_m);
        printf("\n    FULL=%6.1fM (ABS 2^%.2f) | 1R=%6.1fM (ABS 2^%.2f) | slots=%.2f/%d (%d v's) | F9surv/a0: 1R=%.3f FULL=%.3f\n",
               mf/1e6, 9.807707+(32.0-log2(mf))+74.3531, m1/1e6, 9.807707+(32.0-log2(m1))+74.3531,
               exp_sl, 1<<k, nv_act, exp_sl*0.633673*(65.0/4096.0), exp_sl*(65.0/4096.0));
        double cum = 0;
        printf("    Quads: ");
        for (int i=0;i<nq && i<8;i++) { cum += qs[i]*sc2; printf("Q%d(%07x):%.1fM[%.1fM] ", i+1, qk[i], qs[i]*sc2/1e6, cum/1e6); }
        printf("\n");
    }
    free(sibs);
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    double t0 = now_sec();
    init_v2();
    build_F11_F12(4);
    const char *files[] = {
        "fixedv2_all_e13_e17_bases.txt", "fixedv2_all_bases.txt", "fixedv2_harvested_bases.txt",
        "bases_m1max.txt", "bases_m3.txt", "bases_m1max_w2.txt", "bases_m3_w2.txt"
    };
    for (int i = 0; i < 7; i++) load_file(files[i]);
    printf("[18c] Fixed zero-truncation sweep across ALL %d FixedV2 bases...\n", g_nbases);
    pthread_t th[4];
    for (int t = 0; t < 4; t++) pthread_create(&th[t], NULL, sweep_thr, NULL);
    for (int t = 0; t < 4; t++) pthread_join(th[t], NULL);
    printf("\n=== TRUE TOP 10 (base, E12) ACROSS ALL %d FIXED-V2 BASES (ZERO TRUNCATION, %.2fs) ===\n", g_nbases, now_sec()-t0);
    for (int i = 0; i < 10 && g_top[i].k5_full > 0; i++) {
        TopRec *r = &g_top[i];
        printf("#%2d k5_FULL=%5.1fM | k6_FULL=%5.1fM | top1_v*=%5.1fM (%08x) | nsib=%4d md=%2d | E15..12=%08x %08x %08x %08x\n",
               i+1, r->k5_full/1e6, r->k6_full/1e6, r->top1_v/1e6, r->vtop, r->nsib, r->md, r->E15, r->E14, r->E13, r->E12);
    }
    /* Deep exact centroid opt on top 2 distinct winners + Monster #1! */
    deep_exact_opt("GLOBAL #1", g_top[0].E15, g_top[0].E14, g_top[0].E13, g_top[0].E12);
    if (g_top[1].k5_full > 0) deep_exact_opt("GLOBAL #2", g_top[1].E15, g_top[1].E14, g_top[1].E13, g_top[1].E12);
    if (g_top[2].k5_full > 0) deep_exact_opt("GLOBAL #3", g_top[2].E15, g_top[2].E14, g_top[2].E13, g_top[2].E12);
    printf("\n[18c] Complete in %.2fs.\n", now_sec() - t0);
    free(g_F11); free(g_F12);
    return 0;
}
