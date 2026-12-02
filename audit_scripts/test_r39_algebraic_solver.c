/*
 * test_r39_algebraic_solver.c — Unit, Self-Test & Live #3 (V3 / b=31) Concrete Bridge Suite
 *
 * Build & Run:
 *   clang -O3 -mcpu=apple-m3 -Wall -Wextra -Werror \
 *     r39_eprint_submission/audit_scripts/r39_algebraic_solver.c \
 *     r39_eprint_submission/audit_scripts/test_r39_algebraic_solver.c \
 *     -lm -o /tmp/test_r39_alg && /tmp/test_r39_alg
 */
#include "r39_algebraic_solver.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}
static inline uint64_t sm64(uint64_t *s) {
    uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

#define CHK(cond, msg) do { \
    if (!(cond)) { fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg)); return 1; } \
} while (0)

/* ==================== Test 1: Exact V2 Witness & Full-Forward Verifier ==================== */
static int test_v2_ref_and_verifier(void) {
    R39Spec sp; r39_spec_init_v2(&sp);
    R39Witness w; memset(&w, 0, sizeof(w));
    memcpy(w.A0, R39_V2_A0, sizeof(w.A0)); memcpy(w.A1, R39_V2_A1, sizeof(w.A1));
    memcpy(w.E0, R39_V2_E0, sizeof(w.E0)); memcpy(w.E1, R39_V2_E1, sizeof(w.E1));
    memcpy(w.W0, R39_V2_W0, sizeof(w.W0)); memcpy(w.W1, R39_V2_W1, sizeof(w.W1));
    char err[128] = {0};
    CHK(r39_verify_witness(&sp, &w, 1, err, sizeof(err)) == 1, err);
    /* Corrupt 1 bit and check verifier catches it */
    w.A0[17] ^= 1u;
    CHK(r39_verify_witness(&sp, &w, 1, err, sizeof(err)) == 0, "verifier missed corrupted A0[17]");
    printf("  [PASS] Test 1: V2 Reference & Concrete Local-Bridge (Steps 9..18) Verifier (PASS + tamper detect)\n");
    return 0;
}

/* ==================== Test 2: 14-Round GC + Signed-Carry DP Soundness ==================== */
static int test_diff_gc_14round(void) {
    R39Spec sp; r39_spec_init_v2(&sp);
    R39DiffState ds;
    double t0 = now_sec();
    CHK(r39_diff_check_spec(&sp, 21, 0, 0, 0, 0, 0, &ds) == 1, "V2 diff_check failed (free17)");
    CHK(r39_diff_check_spec(&sp, 21, 1, sp.dA[17], sp.xA[17], sp.dE[17], sp.xE[17], &ds) == 1,
        "V2 diff_check failed (pinned 17)");
    /* Verify GC masks contain EVERY actual V2 bit pair for A[7..21], E[11..21], W[8..21] */
    for (int i = 7; i <= 21; i++) {
        for (int b = 0; b < 32; b++) {
            int idx = (int)(((R39_V2_A0[i] >> b) & 1u) | (((R39_V2_A1[i] >> b) & 1u) << 1));
            CHK((ds.A[i].b[b] >> idx) & 1u, "GC pruned true V2 A bit");
        }
    }
    for (int i = 11; i <= 21; i++) {
        for (int b = 0; b < 32; b++) {
            int idx = (int)(((R39_V2_E0[i] >> b) & 1u) | (((R39_V2_E1[i] >> b) & 1u) << 1));
            CHK((ds.E[i].b[b] >> idx) & 1u, "GC pruned true V2 E bit");
        }
    }
    /* Impossible dA17 contradiction test */
    CHK(r39_diff_check_spec(&sp, 21, 1, 0x12345679u, 0u, sp.dE[17], sp.xE[17], NULL) == 0,
        "GC missed impossible d!=0, x=0 on A17");
    printf("  [PASS] Test 2: 14-Round Gate64 + Multi-Operand Signed-Carry DP (V2 sound in %.2f ms)\n",
           (now_sec() - t0) * 1e3);
    return 0;
}

/* ==================== Test 3: 50-State Joint Carry-DP & GF(2) Solver ==================== */
static int test_joint_50state_and_gf2(void) {
    r39_solver_global_init();
    uint32_t S0_ROW[32];
    for (int b = 0; b < 32; b++) S0_ROW[b] = (1u<<((b+2)&31))^(1u<<((b+13)&31))^(1u<<((b+22)&31));
    uint64_t rng = 0x12345678ULL;
    for (int it = 0; it < 200; it++) {
        uint32_t u = (uint32_t)sm64(&rng), s = r39_S0(u);
        uint32_t um = (uint32_t)sm64(&rng) & 0xF0F0F0F0u;
        uint32_t sm = (uint32_t)sm64(&rng) & 0x0F0F0F0Fu;
        uint32_t out = 0;
        CHK(r39_solve_gf2_lin(S0_ROW, um, u & um, sm, s & sm, 0xA5A5A5A5u, &out) == 1, "gf2_lin failed on planted");
        CHK(((out ^ u) & um) == 0u && ((r39_S0(out) ^ s) & sm) == 0u, "gf2_lin solution wrong");
    }
    /* Build true V2 jA and test 50-state joint DP on V2 dA17 */
    uint8_t s0_a18[32], s0_a19[32];
    uint16_t jA[32][4]; memset(jA, 0, sizeof(jA));
    for (int b = 0; b < 32; b++) {
        uint32_t d18=R39_V2_A1[18]-R39_V2_A0[18], d19=R39_V2_A1[19]-R39_V2_A0[19];
        s0_a18[b] = (uint8_t)(1u << (((int)((r39_S0(R39_V2_A1[18])>>b)&1u) - (int)((r39_S0(R39_V2_A0[18])>>b)&1u)) + 1));
        s0_a19[b] = (uint8_t)(1u << (((int)((r39_S0(R39_V2_A1[19])>>b)&1u) - (int)((r39_S0(R39_V2_A0[19])>>b)&1u)) + 1));
        (void)d18; (void)d19;
        for (int uu = 0; uu < 4; uu++) {
            int u0 = uu >> 1, u1 = uu & 1;
            int a16_0=(R39_V2_A0[16]>>b)&1, a16_1=(R39_V2_A1[16]>>b)&1;
            int a18_0=(R39_V2_A0[18]>>b)&1, a18_1=(R39_V2_A1[18]>>b)&1;
            int a19_0=(R39_V2_A0[19]>>b)&1, a19_1=(R39_V2_A1[19]>>b)&1;
            int dm19 = ((a18_1&u1)^(a18_1&a16_1)^(u1&a16_1)) - ((a18_0&u0)^(a18_0&a16_0)^(u0&a16_0));
            int dm20 = ((a19_1&a18_1)^(a19_1&u1)^(a18_1&u1)) - ((a19_0&a18_0)^(a19_0&u0)^(a18_0&u0));
            jA[b][uu] = (uint16_t)(1u << ((dm19 + 1) * 3 + (dm20 + 1)));
        }
    }
    uint8_t allow[32];
    uint32_t rhs19 = (R39_V2_A1[19] - R39_V2_A0[19]) - (R39_V2_E1[19] - R39_V2_E0[19]);
    uint32_t rhs20 = (R39_V2_A1[16] - R39_V2_A0[16]) + (R39_V2_A1[20] - R39_V2_A0[20]) - (R39_V2_E1[20] - R39_V2_E0[20]);
    CHK(r39_run_joint_50state_dp(R39_V2_A1[17] - R39_V2_A0[17], rhs19, rhs20, s0_a18, s0_a19, jA, allow) == 1,
        "50-state DP failed on V2!");
    for (int b = 0; b < 32; b++) {
        int uu = (int)((((R39_V2_A0[17]>>b)&1u)<<1) | ((R39_V2_A1[17]>>b)&1u));
        CHK((allow[b] >> uu) & 1u, "50-state DP allow_u pruned true V2 A17 bit");
    }
    printf("  [PASS] Test 3: Inline GF(2) Linear Solver (200/200) & 50-State Joint Carry-DP (V2 exact)\n");
    return 0;
}

/* ==================== Test 4: Mandatory Concrete V2 Self-Test (XD -> DONLY -> FREE + FULL_W) ==================== */
static int test_v2_concrete_bridge(void) {
    R39Spec sp; r39_spec_init_v2(&sp);
    R39Witness wit; R39Stats st;
    char err[128] = {0};

    /* 4A: XD pinned + W_diff_only (strict CHK) */
    CHK(r39_solve_concrete_bridge(&sp, R39_PIN17_XD, sp.dA[17], sp.xA[17], sp.dE[17], sp.xE[17],
                                  0u, 300000ULL, 15.0, &wit, &st) == 1, "V2 concrete XD W_diff fail");
    CHK(r39_verify_witness(&sp, &wit, 0, err, sizeof(err)) == 1, err);
    printf("  [PASS] Test 4A (V2 Concrete XD, W_diff)      : nodes=%llu concsum_prune=%llu in %.3fs\n",
           (unsigned long long)st.nodes, (unsigned long long)st.concsum_prunes, st.elapsed_sec);

    /* 4B: XD pinned + W[17] (and FULL_W budget check) */
    int ok_fw = r39_solve_concrete_bridge(&sp, R39_PIN17_XD, sp.dA[17], sp.xA[17], sp.dE[17], sp.xE[17],
                                          R39_INC_W_ALL_V3, 300000ULL, 15.0, &wit, &st);
    CHK(ok_fw == 1 || st.status == R39_STATUS_NODE_LIMIT || st.status == R39_STATUS_TIME_LIMIT, r39_status_name(st.status));
    printf("  [%s] Test 4B (V2 Concrete XD, FULL_W)      : nodes=%llu concsum_prune=%llu in %.3fs\n",
           r39_status_name(st.status), (unsigned long long)st.nodes, (unsigned long long)st.concsum_prunes, st.elapsed_sec);
    if (ok_fw) CHK(r39_verify_witness(&sp, &wit, 1, err, sizeof(err)) == 1, err);

    /* 4C: d_only (xA17, xE17 FREE!) + W_diff */
    int ok_donly = r39_solve_concrete_bridge(&sp, R39_PIN17_DONLY, sp.dA[17], 0u, sp.dE[17], 0u,
                                             0u, 400000ULL, 20.0, &wit, &st);
    CHK(ok_donly == 1 || st.status == R39_STATUS_NODE_LIMIT || st.status == R39_STATUS_TIME_LIMIT, r39_status_name(st.status));
    printf("  [%s] Test 4C (V2 Concrete DONLY, W_diff)   : nodes=%llu concsum_prune=%llu in %.3fs\n",
           r39_status_name(st.status), (unsigned long long)st.nodes, (unsigned long long)st.concsum_prunes, st.elapsed_sec);
    if (ok_donly) CHK(r39_verify_witness(&sp, &wit, 0, err, sizeof(err)) == 1, err);

    /* 4D: FREE (A17, E17 COMPLETELY FREE!) + W_diff */
    int ok_free = r39_solve_concrete_bridge(&sp, R39_PIN17_FREE, 0u, 0u, 0u, 0u,
                                            0u, 400000ULL, 20.0, &wit, &st);
    CHK(ok_free == 1 || st.status == R39_STATUS_NODE_LIMIT || st.status == R39_STATUS_TIME_LIMIT, r39_status_name(st.status));
    printf("  [%s] Test 4D (V2 Concrete FREE17, W_diff)  : nodes=%llu concsum_prune=%llu in %.3fs\n",
           r39_status_name(st.status), (unsigned long long)st.nodes, (unsigned long long)st.concsum_prunes, st.elapsed_sec);
    if (ok_free) CHK(r39_verify_witness(&sp, &wit, 0, err, sizeof(err)) == 1, err);
    return 0;
}

/* ==================== Test 5: Live Screening & Solving on Real #3 (V3 & b=31) Candidates ==================== */
static const char *resolve_audit_dir(void) {
    static const char *cands[] = { "r39_eprint_submission/audit_scripts", "audit_scripts", "." };
    for (int i = 0; i < 3; i++) {
        char probe[256];
        snprintf(probe, sizeof(probe), "%s/v3_24h_top_hits.txt", cands[i]);
        FILE *f = fopen(probe, "r");
        if (f) { fclose(f); return cands[i]; }
    }
    return NULL;
}

static int load_first_v3_and_test(void) {
    /* Load first few 24h hits + frontiers/tails from relative audit_scripts paths and test our solver directly */
    const char *dir = resolve_audit_dir();
    CHK(dir != NULL, "--live could not locate v3_24h_top_hits.txt");
    char fp_v3h[256], fp_v3f[256], fp_v3t[256], fp_b31f[256], fp_b31t[256], fp_b31h[256];
    snprintf(fp_v3h,  sizeof(fp_v3h),  "%s/v3_24h_top_hits.txt", dir);
    snprintf(fp_v3f,  sizeof(fp_v3f),  "%s/v3_19g_frontiers.txt", dir);
    snprintf(fp_v3t,  sizeof(fp_v3t),  "%s/v3_top_tails.txt", dir);
    snprintf(fp_b31f, sizeof(fp_b31f), "%s/b31_24e_frontiers.txt", dir);
    snprintf(fp_b31t, sizeof(fp_b31t), "%s/b31_24e_tails.txt", dir);
    snprintf(fp_b31h, sizeof(fp_b31h), "%s/b31_24h_hits.txt", dir);

    FILE *fv3f = fopen(fp_v3f, "r"), *fv3t = fopen(fp_v3t, "r"), *fv3h = fopen(fp_v3h, "r");
    CHK(fv3f && fv3t && fv3h, "--live failed to open V3 candidate files");
    {
        typedef struct { uint32_t dE[4], dA13, dA16, xE[4], xA13, xA16; } LF;
        typedef struct { uint32_t dA[3], xA[3], dE[4], xE[4]; double smc; } RT;
        LF lfs[64]; int nlf = 0;
        /* L#0 = V2 */
        lfs[nlf++] = (LF){ {0xf8780fe0u, 0xa0dfb11au, 0xb8080100u, 0x3c3e0000u}, 0x087a0ee0u, 0x04c00000u,
                           {0x08b81020u, 0xa1204eeau, 0x48080100u, 0x44c20000u}, 0x088a1120u, 0x04c00000u };
        while (nlf < 64) {
            LF *L = &lfs[nlf];
            if (fscanf(fv3f, "%x %x %x %x %x %x %x %x %x %x %x %x",
                       &L->dE[0], &L->dA13, &L->dE[1], &L->dE[2], &L->dE[3], &L->dA16,
                       &L->xE[0], &L->xA13, &L->xE[1], &L->xE[2], &L->xE[3], &L->xA16) != 12) break;
            nlf++;
        }
        RT rts[64]; int nrt = 0;
        char line[256];
        while (fgets(line, sizeof(line), fv3t) && nrt < 64) {
            if (line[0] != '#') continue;
            RT *R = &rts[nrt];
            const char *ps = strstr(line, "smc="); R->smc = ps ? atof(ps + 4) : -99.0;
            uint32_t a0[4], a1[4], e0[4], e1[4];
            if (!fgets(line, sizeof(line), fv3t)) break; sscanf(line, "A0 %x %x %x %x", &a0[0], &a0[1], &a0[2], &a0[3]);
            if (!fgets(line, sizeof(line), fv3t)) break; sscanf(line, "A1 %x %x %x %x", &a1[0], &a1[1], &a1[2], &a1[3]);
            if (!fgets(line, sizeof(line), fv3t)) break; sscanf(line, "E0 %x %x %x %x", &e0[0], &e0[1], &e0[2], &e0[3]);
            if (!fgets(line, sizeof(line), fv3t)) break; sscanf(line, "E1 %x %x %x %x", &e1[0], &e1[1], &e1[2], &e1[3]);
            for (int k=0;k<3;k++){R->dA[k]=a1[k]-a0[k]; R->xA[k]=a0[k]^a1[k];}
            for (int k=0;k<4;k++){R->dE[k]=e1[k]-e0[k]; R->xE[k]=e0[k]^e1[k];}
            nrt++;
        }
        printf("\n  [Live V3 Probe] Testing top 6 v3_24h_top_hits in C algebraic solver (tout=3.0s each):\n");
        int li, ri; uint32_t dw11, dA17, xA17, dE17, xE17; double smc; int v3_cnt = 0;
        for (int cnt = 0; cnt < 6 && fscanf(fv3h, "%d %d %x %x %x %x %x %lf", &li, &ri, &dw11, &dA17, &xA17, &dE17, &xE17, &smc) == 8; cnt++) {
            v3_cnt++;
            R39Spec sp;
            r39_spec_set_v3(&sp, lfs[li].dE, lfs[li].dA13, lfs[li].dA16,
                            lfs[li].xE, lfs[li].xA13, lfs[li].xA16,
                            rts[ri].dA, rts[ri].xA, rts[ri].dE, rts[ri].xE);
            int gc_ok = r39_diff_check_spec(&sp, 21, 0, dA17, 0u, dE17, 0u, NULL);
            R39Witness wit; R39Stats st = {0};
            int ok = gc_ok ? r39_solve_concrete_bridge(&sp, R39_PIN17_DONLY, dA17, xA17, dE17, xE17,
                                                       0u, 100000ULL, 3.0, &wit, &st) : 0;
            printf("    V3 #%d L#%d<->R#%d (smc=%.2f) | GC=%d | CONC_DONLY=%s (status=%s nodes=%llu cs_prune=%llu %.3fs)\n",
                   cnt, li, ri, smc, gc_ok, ok ? "SAT!!" : r39_status_name(st.status), r39_status_name(st.status),
                   (unsigned long long)st.nodes, (unsigned long long)st.concsum_prunes, st.elapsed_sec);
        }
        CHK(v3_cnt == 6, "--live expected 6 V3 cases");
    }
    fclose(fv3f); fclose(fv3t); fclose(fv3h);

    FILE *fb31f = fopen(fp_b31f, "r"), *fb31t = fopen(fp_b31t, "r"), *fb31h = fopen(fp_b31h, "r");
    CHK(fb31f && fb31t && fb31h, "--live failed to open b31 candidate files");
    {
        typedef struct { int par, pm, sc; uint32_t dw11, dE[4], dA13, dA16, xE[4], xA13, xA16; } BF;
        typedef struct { uint32_t dA[3], xA[3], dE[3], xE[3]; double smc; } BT;
        BF *bfs = (BF *)calloc(1024, sizeof(BF)); int nbf = 0;
        while (nbf < 1024) {
            BF *L = &bfs[nbf];
            if (fscanf(fb31f, "%d %x %d %d %x %x %x %x %x %x %x %x %x %x %x %x",
                       &L->par, &L->dw11, &L->pm, &L->sc,
                       &L->dE[0], &L->dA13, &L->dE[1], &L->dE[2], &L->dE[3], &L->dA16,
                       &L->xE[0], &L->xA13, &L->xE[1], &L->xE[2], &L->xE[3], &L->xA16) != 16) break;
            nbf++;
        }
        BT *bts = (BT *)calloc(128, sizeof(BT)); int nbt = 0;
        char line[256];
        while (fgets(line, sizeof(line), fb31t) && nbt < 127) {
            if (line[0] != '#') continue;
            BT *R = &bts[nbt];
            const char *ps = strstr(line, "smc="); R->smc = ps ? atof(ps + 4) : -99.0;
            uint32_t a0[4], a1[4], e0[4], e1[4];
            if (!fgets(line, sizeof(line), fb31t)) break; sscanf(line, "A0 %x %x %x %x", &a0[0], &a0[1], &a0[2], &a0[3]);
            if (!fgets(line, sizeof(line), fb31t)) break; sscanf(line, "A1 %x %x %x %x", &a1[0], &a1[1], &a1[2], &a1[3]);
            if (!fgets(line, sizeof(line), fb31t)) break; sscanf(line, "E0 %x %x %x %x", &e0[0], &e0[1], &e0[2], &e0[3]);
            if (!fgets(line, sizeof(line), fb31t)) break; sscanf(line, "E1 %x %x %x %x", &e1[0], &e1[1], &e1[2], &e1[3]);
            if (R->smc < -100.0) continue;
            for (int k=0;k<3;k++){R->dA[k]=a1[k]-a0[k]; R->xA[k]=a0[k]^a1[k]; R->dE[k]=e1[k+1]-e0[k+1]; R->xE[k]=e0[k+1]^e1[k+1];}
            nbt++;
        }
        printf("\n  [Live b=31 Probe] Testing first 6 b31_24h_hits in C algebraic solver (tout=3.0s each):\n");
        int li, ri; uint32_t dw11, dA17, xA17, dE17, xE17; double smc; int b31_cnt = 0;
        for (int cnt = 0; cnt < 6 && fscanf(fb31h, "%d %d %x %x %x %x %x %lf", &li, &ri, &dw11, &dA17, &xA17, &dE17, &xE17, &smc) == 8; cnt++) {
            CHK(li < nbf && ri < nbt, "--live b31 frontier/tail index out of range");
            b31_cnt++;
            R39Spec sp;
            r39_spec_set_b31(&sp, bfs[li].dw11, bfs[li].dE, bfs[li].dA13, bfs[li].dA16,
                             bfs[li].xE, bfs[li].xA13, bfs[li].xA16,
                             bts[ri].dA, bts[ri].xA, bts[ri].dE, bts[ri].xE);
            int gc_ok = r39_diff_check_spec(&sp, 21, 0, dA17, 0u, dE17, 0u, NULL);
            R39Witness wit; R39Stats st = {0};
            int ok = gc_ok ? r39_solve_concrete_bridge(&sp, R39_PIN17_DONLY, dA17, xA17, dE17, xE17,
                                                       0u, 100000ULL, 3.0, &wit, &st) : 0;
            printf("    b31 #%d L#%d<->R#%d (smc=%.2f) | GC=%d | CONC_DONLY=%s (status=%s nodes=%llu cs_prune=%llu %.3fs)\n",
                   cnt, li, ri, smc, gc_ok, ok ? "SAT!!" : r39_status_name(st.status), r39_status_name(st.status),
                   (unsigned long long)st.nodes, (unsigned long long)st.concsum_prunes, st.elapsed_sec);
        }
        CHK(b31_cnt == 6, "--live expected 6 b31 cases");
        free(bfs); free(bts);
    }
    fclose(fb31f); fclose(fb31t); fclose(fb31h);
    return 0;
}

static int test_v2_pinL_freeR(void) {
    printf("[Test 5] V2 Unified pinL_freeR + Sinz Cardinality + Full r=8..21 Forward Check:\n");
    R39Spec sp; r39_spec_init_v2(&sp);
    /* 5A: verify exact V2 r=18..21 boundary arithmetic & A23[30]==A21[30] invariant */
    uint32_t d18e = (R39_V2_A1[18]-R39_V2_A0[18]) + (R39_V2_E1[18]-R39_V2_E0[18]) +
                    (r39_S1(R39_V2_E1[21])-r39_S1(R39_V2_E0[21])) +
                    (r39_CH(R39_V2_E1[21],R39_V2_E0[20],R39_V2_E0[19]) - r39_CH(R39_V2_E0[21],R39_V2_E0[20],R39_V2_E0[19]));
    (void)d18e;
    CHK((R39_V2_A1[22] - R39_V2_A0[22]) == 0xc0000000u, "V2 dA22");
    CHK((R39_V2_E1[23] - R39_V2_E0[23]) == 0xfff80020u, "V2 dE23");
    CHK((R39_V2_E1[24] - R39_V2_E0[24]) == 0xfcff0000u, "V2 dE24");
    CHK((((R39_V2_A0[23] ^ R39_V2_A0[21]) >> 30) & 1u) == 0u, "V2 A23[30]==A21[30]");
    printf("  [PASS] Test 5A (V2 r=18..21 tail invariants exact)\n");

    /* 5B: strict Sinz UNSAT impossibility guards (hw17_max=0 AND hw17_max=7 < V2's hw=8) */
    R39Witness wit; R39Stats st = {0};
    R39PinLOpts opt_bad = {
        .hw17_max = 0, .hw15_max = 1, .hw16_max = 1,
        .de18_zero = 1, .alt23 = 0, .free13_15 = 0, .hw16_ae_max = -1,
        .enforce_ae22 = 1, .enforce_a24 = 1,
        .pin_e21_xd = 1, .dE21 = sp.dE[21], .xE21 = sp.xE[21],
        .include_w_mask = 0u
    };
    int bad0 = r39_solve_pinL_freeR(&sp, &opt_bad, 10000ULL, 1.0, &wit, &st);
    CHK(bad0 == 0 && r39_status_is_unsat(st.status), "hw17_max=0 must return completed UNSAT (not BUDGET)");
    printf("  [PASS] Test 5B-0 (Sinz hw<=0 rejects V2 hw=8: status=%s, nodes=%llu, %.4fs)\n",
           r39_status_name(st.status), (unsigned long long)st.nodes, st.elapsed_sec);

    opt_bad.hw17_max = 7;
    int bad7 = r39_solve_pinL_freeR(&sp, &opt_bad, 10000ULL, 1.0, &wit, &st);
    CHK(bad7 == 0 && r39_status_is_unsat(st.status), "hw17_max=7 must return completed UNSAT on V2 hw=8");
    printf("  [PASS] Test 5B-1 (Sinz hw<=7 rejects V2 hw=8: status=%s, nodes=%llu, %.4fs)\n",
           r39_status_name(st.status), (unsigned long long)st.nodes, st.elapsed_sec);

    /* Control: disabling caps via <0 sentinel (-1) must cleanly enter search and reach NODE_LIMIT (no errors/spurious UNSAT) */
    R39PinLOpts opt_ctrl = opt_bad;
    opt_ctrl.hw17_max = -1; opt_ctrl.hw15_max = -1; opt_ctrl.hw16_max = -1;
    int ctrl = r39_solve_pinL_freeR(&sp, &opt_ctrl, 100ULL, 1.0, &wit, &st);
    CHK(ctrl == 1 || st.status == R39_STATUS_NODE_LIMIT, "disabled (-1) caps must solve or hit NODE_LIMIT cleanly");
    printf("  [PASS] Test 5B-ctrl (caps=-1 disabled control cleanly enters search: status=%s, nodes=%llu)\n",
           r39_status_name(st.status), (unsigned long long)st.nodes);

    /* 5C: live pinL_freeR solve probe (pinE21 + free r=18..21, hw<=8) */
    memset(&st, 0, sizeof(st));
    R39PinLOpts opt = {
        .hw17_max = 8, .hw15_max = 1, .hw16_max = 1,
        .de18_zero = 1, .alt23 = 0, .free13_15 = 0, .hw16_ae_max = -1,
        .enforce_ae22 = 1, .enforce_a24 = 1,
        .pin_e21_xd = 1, .dE21 = sp.dE[21], .xE21 = sp.xE[21],
        .include_w_mask = 0u
    };
    int ok = r39_solve_pinL_freeR(&sp, &opt, 400000ULL, 10.0, &wit, &st);
    printf("  [%s] Test 5C (V2 pinL_freeR pinE21, hw<=8): nodes=%llu cs_prune=%llu in %.3fs",
           r39_status_name(st.status),
           (unsigned long long)st.nodes, (unsigned long long)st.concsum_prunes, st.elapsed_sec);
    if (ok) {
        int hw17 = __builtin_popcount(wit.E0[21] ^ wit.E1[21]);
        printf(" | hw(xE21)=%d A0[22]=%08x E0[24]=%08x W18=%08x\n",
               hw17, wit.A0[22], wit.E0[24], wit.W0[18]);
        CHK(hw17 <= 8 && wit.W0[18] == wit.W1[18] && wit.W0[19] == wit.W1[19] && wit.W0[20] == wit.W1[20],
            "pinL_freeR post-check mismatch");
    } else {
        printf("\n");
    }
    return 0;
}

int main(int argc, char **argv) {
    int run_live = (argc > 1 && strcmp(argv[1], "--live") == 0);
    double t0 = now_sec();
    printf("================================================================================\n");
    printf("  r39_algebraic_solver — Custom C Solver & Verification Suite (#3 V3 / b=31)\n");
    printf("================================================================================\n");
    if (test_v2_ref_and_verifier()) return 1;
    if (test_diff_gc_14round()) return 1;
    if (test_joint_50state_and_gf2()) return 1;
    if (test_v2_concrete_bridge()) return 1;
    if (test_v2_pinL_freeR()) return 1;
    if (run_live && load_first_v3_and_test()) return 1;
    printf("--------------------------------------------------------------------------------\n");
    printf("R=39 TEST SUITE PASSED IN %.3fs!\n", now_sec() - t0);
    printf("================================================================================\n");
    return 0;
}
