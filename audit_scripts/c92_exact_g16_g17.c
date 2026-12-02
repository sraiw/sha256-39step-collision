// c92_exact_g16_g17.c: Exhaustively check all (W16, W17) pairs on T23.dat dense base
// with ONLY ROW_MASKS[16..17] + exact message schedule (dW18=0, dW31=0, dW19=0, dW32=0)
// + row-18 modular compatibility, WITHOUT arbitrary boolean CONDs on rows 16..17.
// Also diagnoses why w16=0xbca1c121 failed G17_full and checks if it survives relaxed G17.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>

typedef uint32_t u32;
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

typedef struct { u32 A[2][43], E[2][43], W[2][39]; } St;
#define AA(s, m, i) (s)->A[m][(i) + 4]
#define EE(s, m, i) (s)->E[m][(i) + 4]

static u32 MA[39], SA[39], ME[39], SE[39], MW[39], SW[39];
static St base;
static u32 D8, T8;

static void load(const char *fn) {
    FILE *f = fopen(fn, "r"); if (!f) { perror(fn); exit(1); }
    char key[32];
    while (fscanf(f, "%31s", key) == 1) {
        if (!strcmp(key, "D8")) fscanf(f, "%x", &D8);
        else if (!strcmp(key, "T8")) fscanf(f, "%x", &T8);
        else if (!strcmp(key, "ROW")) {
            int r; u32 a, b, c, d, e, g;
            fscanf(f, "%d %x %x %x %x %x %x", &r, &a, &b, &c, &d, &e, &g);
            MA[r] = a; SA[r] = b; ME[r] = c; SE[r] = d; MW[r] = e; SW[r] = g;
        }
        else if (!strcmp(key, "ST")) {
            int m, i; u32 a, e;
            fscanf(f, "%d %d %x %x", &m, &i, &a, &e);
            AA(&base, m, i) = a; EE(&base, m, i) = e;
        }
        else if (!strcmp(key, "W")) {
            int m, i; u32 w;
            fscanf(f, "%d %d %x", &m, &i, &w);
            base.W[m][i] = w;
        }
        else if (!strcmp(key, "COND")) {
            int k, n, a, b, c; u32 al;
            fscanf(f, "%d %d", &k, &n);
            for (int q = 0; q < n; q++) fscanf(f, "%d %d %d", &a, &b, &c);
            fscanf(f, "%x", &al);
        }
    }
    fclose(f);
}

static void step_given_w(St *s, int r, u32 w0, u32 w1) {
    s->W[0][r] = w0; s->W[1][r] = w1;
    for (int m = 0; m < 2; m++) {
        u32 a = AA(s, m, r - 1), b = AA(s, m, r - 2), c = AA(s, m, r - 3), d = AA(s, m, r - 4);
        u32 e = EE(s, m, r - 1), f = EE(s, m, r - 2), g = EE(s, m, r - 3), h = EE(s, m, r - 4);
        u32 T1 = h + S1(e) + CH(e, f, g) + K[r] + s->W[m][r];
        EE(s, m, r) = d + T1;
        AA(s, m, r) = T1 + S0(a) + MAJ(a, b, c);
    }
}

// Check if row r+1 has modular compatibility with ROW_MASKS[r+1]
static int mod_compat_next(const St *s, int r) {
    int nr = r + 1;
    u32 dsch = (s1(s->W[1][nr - 2]) + s->W[1][nr - 7] + s0(s->W[1][nr - 15]))
             - (s1(s->W[0][nr - 2]) + s->W[0][nr - 7] + s0(s->W[0][nr - 15]));
    u32 T1_0 = EE(s, 0, nr - 4) + S1(EE(s, 0, nr - 1)) + CH(EE(s, 0, nr - 1), EE(s, 0, nr - 2), EE(s, 0, nr - 3)) + K[nr];
    u32 T1_1 = EE(s, 1, nr - 4) + S1(EE(s, 1, nr - 1)) + CH(EE(s, 1, nr - 1), EE(s, 1, nr - 2), EE(s, 1, nr - 3)) + K[nr];
    u32 T2_0 = S0(AA(s, 0, nr - 1)) + MAJ(AA(s, 0, nr - 1), AA(s, 0, nr - 2), AA(s, 0, nr - 3));
    u32 T2_1 = S0(AA(s, 1, nr - 1)) + MAJ(AA(s, 1, nr - 1), AA(s, 1, nr - 2), AA(s, 1, nr - 3));
    u32 CE0 = AA(s, 0, nr - 4) + T1_0;
    u32 CE1 = AA(s, 1, nr - 4) + T1_1 + dsch;
    u32 CA0 = T1_0 + T2_0;
    u32 CA1 = T1_1 + T2_1 + dsch;
    u32 de = SE[nr] - (ME[nr] ^ SE[nr]);
    u32 da = SA[nr] - (MA[nr] ^ SA[nr]);
    return (CE0 - CE1 == de) && (CA0 - CA1 == da);
}

// Fast DFS for row 16 (no CONDs, checks exact s1/s0 schedule at b==32)
static u32 g16_list[1000000];
static int n_g16 = 0;
static u32 g16_dw, g16_CE0, g16_CE1, g16_CA0, g16_CA1, dW11, dW24;

static void dfs16(int b, u32 w_low) {
    if (b == 32) {
        u32 w1 = w_low + g16_dw;
        if ((s1(w1) - s1(w_low) + dW11) == 0 && (s0(w1) - s0(w_low) + dW24) == 0) {
            if (n_g16 < 1000000) g16_list[n_g16++] = w_low;
        }
        return;
    }
    u32 mw = (MW[16] >> b) & 1, sw = (SW[16] >> b) & 1;
    u32 me = (ME[16] >> b) & 1, se = (SE[16] >> b) & 1;
    u32 ma = (MA[16] >> b) & 1, sa = (SA[16] >> b) & 1;
    for (u32 bit = 0; bit < 2; bit++) {
        u32 w = w_low | (bit << b);
        u32 wx1 = ((w + g16_dw) >> b) & 1;
        if ((bit ^ wx1) != mw || (bit & mw) != sw) continue;
        u32 ex0 = ((g16_CE0 + w) >> b) & 1, ex1 = ((g16_CE1 + w) >> b) & 1;
        if ((ex0 ^ ex1) != me || (ex0 & me) != se) continue;
        u32 ax0 = ((g16_CA0 + w) >> b) & 1, ax1 = ((g16_CA1 + w) >> b) & 1;
        if ((ax0 ^ ax1) != ma || (ax0 & ma) != sa) continue;
        dfs16(b + 1, w);
    }
}

// Fast DFS for row 17 (no CONDs, checks exact s1/s0 schedule + row-18 mod compat at b==32)
static u32 g17_dw, g17_CE0, g17_CE1, g17_CA0, g17_CA1, dW12, dW16;
static St g17_parent;
static u32 g17_found[10000];
static int n_g17_found = 0;
static int n_g17_sched_only = 0;

static void dfs17(int b, u32 w_low) {
    if (b == 32) {
        u32 w1 = w_low + g17_dw;
        if ((s1(w1) - s1(w_low) + dW12) == 0 && (s0(w1) - s0(w_low) + dW16) == 0) {
            n_g17_sched_only++;
            St s = g17_parent;
            step_given_w(&s, 17, w_low, w1);
            if (mod_compat_next(&s, 17)) {
                if (n_g17_found < 10000) g17_found[n_g17_found++] = w_low;
            }
        }
        return;
    }
    u32 mw = (MW[17] >> b) & 1, sw = (SW[17] >> b) & 1;
    u32 me = (ME[17] >> b) & 1, se = (SE[17] >> b) & 1;
    u32 ma = (MA[17] >> b) & 1, sa = (SA[17] >> b) & 1;
    for (u32 bit = 0; bit < 2; bit++) {
        u32 w = w_low | (bit << b);
        u32 wx1 = ((w + g17_dw) >> b) & 1;
        if ((bit ^ wx1) != mw || (bit & mw) != sw) continue;
        u32 ex0 = ((g17_CE0 + w) >> b) & 1, ex1 = ((g17_CE1 + w) >> b) & 1;
        if ((ex0 ^ ex1) != me || (ex0 & me) != se) continue;
        u32 ax0 = ((g17_CA0 + w) >> b) & 1, ax1 = ((g17_CA1 + w) >> b) & 1;
        if ((ax0 ^ ax1) != ma || (ax0 & ma) != sa) continue;
        dfs17(b + 1, w);
    }
}

int main(int argc, char **argv) {
    const char *t23_path = (argc > 1) ? argv[1] : "T23.dat";
    load(t23_path);
    dW11 = base.W[1][11] - base.W[0][11];
    dW12 = base.W[1][12] - base.W[0][12];
    dW24 = (MW[24] ^ SW[24]) - SW[24]; // W1[24] - W0[24]

    g16_dw = (s1(base.W[1][14]) + base.W[1][9] + s0(base.W[1][1]))
           - (s1(base.W[0][14]) + base.W[0][9] + s0(base.W[0][1]));
    dW16 = g16_dw;
    u32 T1_0 = EE(&base, 0, 12) + S1(EE(&base, 0, 15)) + CH(EE(&base, 0, 15), EE(&base, 0, 14), EE(&base, 0, 13)) + K[16];
    u32 T1_1 = EE(&base, 1, 12) + S1(EE(&base, 1, 15)) + CH(EE(&base, 1, 15), EE(&base, 1, 14), EE(&base, 1, 13)) + K[16];
    u32 T2_0 = S0(AA(&base, 0, 15)) + MAJ(AA(&base, 0, 15), AA(&base, 0, 14), AA(&base, 0, 13));
    u32 T2_1 = S0(AA(&base, 1, 15)) + MAJ(AA(&base, 1, 15), AA(&base, 1, 14), AA(&base, 1, 13));
    g16_CE0 = AA(&base, 0, 12) + T1_0;
    g16_CE1 = AA(&base, 1, 12) + T1_1 + g16_dw;
    g16_CA0 = T1_0 + T2_0;
    g16_CA1 = T1_1 + T2_1 + g16_dw;

    dfs16(0, 0);
    printf("Exhaustive G16 (ROW_MASKS[16] + exact dW18=0 & dW31=0, NO extra CONDs): %d\n", n_g16);

    int n_mod17_ok = 0, tot_sched17 = 0, tot_mod18_ok = 0;
    for (int i = 0; i < n_g16; i++) {
        u32 w16 = g16_list[i];
        St s = base;
        step_given_w(&s, 16, w16, w16 + g16_dw);
        if (!mod_compat_next(&s, 16)) continue;
        n_mod17_ok++;

        g17_parent = s;
        g17_dw = (s1(s.W[1][15]) + s.W[1][10] + s0(s.W[1][2]))
               - (s1(s.W[0][15]) + s.W[0][10] + s0(s.W[0][2]));
        u32 t1_0 = EE(&s, 0, 13) + S1(EE(&s, 0, 16)) + CH(EE(&s, 0, 16), EE(&s, 0, 15), EE(&s, 0, 14)) + K[17];
        u32 t1_1 = EE(&s, 1, 13) + S1(EE(&s, 1, 16)) + CH(EE(&s, 1, 16), EE(&s, 1, 15), EE(&s, 1, 14)) + K[17];
        u32 t2_0 = S0(AA(&s, 0, 16)) + MAJ(AA(&s, 0, 16), AA(&s, 0, 15), AA(&s, 0, 14));
        u32 t2_1 = S0(AA(&s, 1, 16)) + MAJ(AA(&s, 1, 16), AA(&s, 1, 15), AA(&s, 1, 14));
        g17_CE0 = AA(&s, 0, 13) + t1_0;
        g17_CE1 = AA(&s, 1, 13) + t1_1 + g17_dw;
        g17_CA0 = t1_0 + t2_0;
        g17_CA1 = t1_1 + t2_1 + g17_dw;

        n_g17_found = 0;
        n_g17_sched_only = 0;
        dfs17(0, 0);
        tot_sched17 += n_g17_sched_only;
        tot_mod18_ok += n_g17_found;
        if (n_g17_found > 0 || w16 == 0xbca1c121 || w16 == 0xbca1c321) {
            printf("  w16=0x%08x: sched17_ok=%d, mod18_ok=%d", w16, n_g17_sched_only, n_g17_found);
            if (n_g17_found > 0) {
                printf(" -> w17[0..%d]:", n_g17_found < 4 ? n_g17_found - 1 : 3);
                for (int j = 0; j < n_g17_found && j < 4; j++) printf(" 0x%08x", g17_found[j]);
            }
            printf("\n");
        }
    }
    printf("Summary: n_g16=%d, n_mod17_ok=%d, tot_sched17=%d, tot_mod18_ok=%d\n",
           n_g16, n_mod17_ok, tot_sched17, tot_mod18_ok);
    return 0;
}
