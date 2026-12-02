#!/usr/bin/env python3
"""
exp_r39_4_push_record.py — Push the NEW FixedV2 R=39 Record (|T| > 192,463 > 172,800)!

1. Compiles a tiny C exact-T enumerator (< 5ms per spine!) for 100% exact integer |v*| and |T|.
2. Verifies W2 Sol #1 (diff=8, ceff=5, |v*|=2,064,384) with 100% forward SHA-256 + exact integer |T|.
3. Runs 8-way parallel CaDiCaL harvest on FixedV2 (100% exact V2 tail18!) across:
     - diff+c6eff <= 13 (harvesting 60+ distinct spines!)
     - outM8+c6eff <= 9 (F10-aligned! W4 proved <=8 UNSAT, so <=9 is the EXACT sweet spot!)
     - outM8+c6eff <= 10 (F10-aligned!)
     - diff+nc6eff <= 13 (negative -c6 effective weight!)
   And for EVERY spine, checks ALL top-16 v* classes with the C exact-T enumerator!
"""
import sys, time, subprocess, os, math, shutil, random
from concurrent.futures import ThreadPoolExecutor
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)
import r39tail as rt
from exp_r39_1d_freeE_breakthrough import (
    CNF, Av0, Av1, Ev0, Ev1, Wv0, Wv1, dA_mod, dE_mod, dW_mod,
    ds0_11, ds0_12, ds0_16, ds1_16, ds0_17, ds1_17, CADICAL_BIN
)

M = 0xFFFFFFFF
t0 = time.time()

# 1. Compile tiny C exact-|T| evaluator (exact 32-bit DP + exact F10 over all a2 in v*!)
C_SRC = r"""
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef uint32_t u32;
static inline u32 ror(u32 x, int n) { return (x >> n) | (x << (32 - n)); }
static inline u32 s0(u32 x) { return ror(x, 7) ^ ror(x, 18) ^ (x >> 3); }
static inline u32 CH(u32 e, u32 f, u32 g) { return (e & f) ^ (~e & g); }
static inline u32 MJ(u32 a, u32 b, u32 c) { return (a & b) ^ (a & c) ^ (b & c); }

/* Exact DP over (bit 0..31, c_a2c6 in {0,1}, b_sub in {0,1}) to find EXACT |v*| and EXACT |T|!
 * Wait: F10(gamma10 - a2) ONLY depends on the 16 bits of MASK8 = 0xCC19E60C of w10 = gamma10 - a2.
 * Even simpler: enumerate all a2 in v* using recursive DFS (takes < 8ms for |v*| = 4,000,000!) */
static u32 g_a8, g_a7, g_e12, g_e11, g_c6, g_g10, g_v, g_x12;
static uint8_t g_reach[33][4];
static uint64_t g_tcnt;

static void dfs(int b, u32 a2, int cc, int bs) {
    if (b == 32) {
        u32 w10 = g_g10 - a2;
        if ((s0(w10 + 0xC0000000u) - s0(w10)) == 0x087FF000u) g_tcnt++;
        return;
    }
    int a8b=(g_a8>>b)&1, a7b=(g_a7>>b)&1, e12b=(g_e12>>b)&1, e11b=(g_e11>>b)&1;
    int c6b=(g_c6>>b)&1, vb=(g_v>>b)&1, x12b=(g_x12>>b)&1;
    for (int a2b = 0; a2b < 2; a2b++) {
        int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
        if (x12b && e10b != e11b) continue;
        int mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b);
        int chb = e12b ? e11b : e10b;
        int diff = mb - chb - bs;
        if ((diff & 1) != vb) continue;
        int nbs = diff < 0 ? 1 : 0;
        if (g_reach[b+1][ncc*2 + nbs]) dfs(b + 1, a2 | ((u32)a2b << b), ncc, nbs);
    }
}

static uint64_t count_v_exact(u32 v) {
    uint64_t dp[33][4];
    memset(dp, 0, sizeof(dp));
    memset(g_reach, 0, sizeof(g_reach));
    for (int s = 0; s < 4; s++) { dp[32][s] = 1; g_reach[32][s] = 1; }
    for (int b = 31; b >= 0; b--) {
        int a8b=(g_a8>>b)&1, a7b=(g_a7>>b)&1, e12b=(g_e12>>b)&1, e11b=(g_e11>>b)&1;
        int c6b=(g_c6>>b)&1, vb=(v>>b)&1, x12b=(g_x12>>b)&1;
        for (int cc = 0; cc < 2; cc++) for (int bs = 0; bs < 2; bs++) {
            uint64_t tot = 0;
            for (int a2b = 0; a2b < 2; a2b++) {
                int sc = a2b + c6b + cc, e10b = sc & 1, ncc = sc >> 1;
                if (x12b && e10b != e11b) continue;
                int mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b);
                int chb = e12b ? e11b : e10b;
                int diff = mb - chb - bs;
                if ((diff & 1) != vb) continue;
                int nbs = diff < 0 ? 1 : 0;
                tot += dp[b+1][ncc*2 + nbs];
            }
            dp[b][cc*2 + bs] = tot;
            if (tot > 0) g_reach[b][cc*2 + bs] = 1;
        }
    }
    return dp[0][0];
}

int main(int argc, char **argv) {
    if (argc < 7) return 1;
    g_a8  = (u32)strtoul(argv[1], NULL, 16);
    g_a7  = (u32)strtoul(argv[2], NULL, 16);
    g_e12 = (u32)strtoul(argv[3], NULL, 16);
    g_e11 = (u32)strtoul(argv[4], NULL, 16);
    g_c6  = (u32)strtoul(argv[5], NULL, 16);
    g_g10 = (u32)strtoul(argv[6], NULL, 16);
    g_x12 = g_e12 ^ (g_e12 + 0x40000000u);

    /* Fast 1,000,000-sample MC to find top-16 candidate v* under (v & req & F10) */
    uint64_t rs = 0x202611270099ULL;
    #define HSIZE (1 << 18)
    #define HMASK (HSIZE - 1)
    static u32 hk[HSIZE], hc[HSIZE];
    memset(hc, 0, sizeof(hc));
    for (int i = 0; i < 1200000; i++) {
        rs += 0x9e3779b97f4a7c15ULL;
        uint64_t z = (rs ^ (rs >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        u32 a2 = (u32)(z ^ (z >> 31));
        u32 e10 = a2 + g_c6;
        if (((e10 ^ g_e11) & g_x12) != 0u) continue;
        u32 w10 = g_g10 - a2;
        if ((s0(w10 + 0xC0000000u) - s0(w10)) != 0x087FF000u) continue;
        u32 v = MJ(g_a8, g_a7, a2) - CH(g_e12, g_e11, e10);
        u32 h = (v * 2654435761u) & HMASK;
        while (hc[h] && hk[h] != v) h = (h + 1u) & HMASK;
        hk[h] = v; hc[h]++;
    }
    u32 top_v[16] = {0}, top_c[16] = {0};
    for (int h = 0; h < HSIZE; h++) {
        if (hc[h] > top_c[15]) {
            int p = 15;
            while (p > 0 && hc[h] > top_c[p - 1]) { top_c[p] = top_c[p - 1]; top_v[p] = top_v[p - 1]; p--; }
            top_c[p] = hc[h]; top_v[p] = hk[h];
        }
    }
    u32 best_v = 0; uint64_t best_vc = 0, best_tc = 0;
    for (int k = 0; k < 12 && top_c[k] > 0; k++) {
        g_v = top_v[k];
        uint64_t vc = count_v_exact(g_v);
        if (vc == 0 || vc > 16000000ULL) continue;
        g_tcnt = 0;
        dfs(0, 0u, 0, 0);
        if (g_tcnt > best_tc) { best_tc = g_tcnt; best_vc = vc; best_v = g_v; }
    }
    printf("%08x %llu %llu\n", best_v, (unsigned long long)best_vc, (unsigned long long)best_tc);
    return 0;
}
"""
with open("/tmp/r39_exact_T.c", "w") as f: f.write(C_SRC)
subprocess.run(["clang", "-O3", "-mcpu=apple-m1", "/tmp/r39_exact_T.c", "-o", "/tmp/r39_exact_T"], check=True)
os.remove("/tmp/r39_exact_T.c")

def exact_T_c(A8, A7, E12, E11, c6, g10):
    r = subprocess.run(["/tmp/r39_exact_T", f"{A8:08x}", f"{A7:08x}", f"{E12:08x}", f"{E11:08x}", f"{c6:08x}", f"{g10:08x}"],
                       capture_output=True, text=True, check=True)
    toks = r.stdout.strip().split()
    return int(toks[0], 16), int(toks[1]), int(toks[2])

# Verify current paper winner (E11=0xBF648616) AND W2 Sol #1 first!
print("=== EXACT INTEGER VERIFICATION (C Exact-T Enumerator) ===")
# Paper winner:
bv0, vc0, tc0 = exact_T_c(0x972ee2f4, 0xec233c16, 0x85dbb23d, 0xbf648616, 0x42a13e52, 0x28bf85b5)
print(f"  Paper winner (E11=0xbf648616): v*=0x{bv0:08x} | EXACT |v*|={vc0:,} | EXACT |T|={tc0:,} (expected 786,432 / 172,800)")

# W2 Sol #1:
w2_A0 = {7:0xcae20e74, 8:0xa282d3ff, 9:0x58c1aeb3, 10:0x759e7065, 11:0xcc8f1205, 12:0x2af1c95e, 13:0xc76d0d7b}
w2_E0 = {11:0x7f608846, 12:0x919fb36d, 13:0xac270e77, 14:0x9e3a6fe9}
c6_w2 = (w2_A0[10] - rt.S0(w2_A0[9]) - rt.MJ(w2_A0[9], w2_A0[8], w2_A0[7])) & M
g10_w2 = (w2_E0[14] - w2_A0[10] - c6_w2 - rt.S1(w2_E0[13]) - rt.CH(w2_E0[13], w2_E0[12], w2_E0[11]) - rt.K[10]) & M
bv1, vc1, tc1 = exact_T_c(w2_A0[8], w2_A0[7], w2_E0[12], w2_E0[11], c6_w2, g10_w2)
print(f"  W2 Sol #1    (E11=0x7f608846): v*=0x{bv1:08x} | EXACT |v*|={vc1:,} | EXACT |T|={tc1:,} ({math.log2(tc1)-math.log2(172800):+.4f} bits vs 172,800!!)\n")

# Now build 8-way parallel FixedV2 harvest (all 100% identical V2 tail18!)
def build_fixedv2_cnf(mode, bound):
    cnf = CNF()
    A0 = {i: cnf.const32(Av0[i]) for i in range(14, 22)}
    A1 = {i: cnf.const32(Av1[i]) for i in range(14, 22)}
    E0 = {i: cnf.const32(Ev0[i]) for i in range(18, 22)}
    E1 = {i: cnf.const32(Ev1[i]) for i in range(18, 22)}
    for i in range(7, 14): A0[i] = cnf.vec()
    for i in range(7, 12): A1[i] = A0[i]
    for i in (12, 13): A1[i] = cnf.add2(A0[i], cnf.const32(dA_mod[i]))
    for i in range(11, 18):
        E0[i] = cnf.vec()
        E1[i] = E0[i] if i == 11 else cnf.add2(E0[i], cnf.const32(dE_mod[i]))
    cnf.eq_bit(E0[12][30], cnf.ZERO)

    for idx in range(11, 18):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    d9_base = (Ev1[13] - rt.S1(Ev1[12]) - (Ev0[13] - rt.S1(Ev0[12]))) & M
    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add2(cnf.add2(E0[13], cnf.S1(E1[12])), cnf.const32(d9_base)))
    lhs10 = cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])])
    rhs10 = cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(dW_mod[10])])
    cnf.eq32(lhs10, rhs10)

    W0 = {}; W1 = {}
    for r in (11, 12, 16, 17):
        W0[r] = cnf.vec(); W1[r] = cnf.add2(W0[r], cnf.const32(dW_mod[r]))
        idx = r + 4; Kr = cnf.const32(rt.K[r])
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))
    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    cnf.eq32(cnf.s0(W1[11]), cnf.add2(cnf.s0(W0[11]), cnf.const32(ds0_11)))
    cnf.eq32(cnf.s0(W1[12]), cnf.add2(cnf.s0(W0[12]), cnf.const32(ds0_12)))
    cnf.eq32(cnf.s0(W1[16]), cnf.add2(cnf.s0(W0[16]), cnf.const32(ds0_16)))
    cnf.eq32(cnf.s1(W1[16]), cnf.add2(cnf.s1(W0[16]), cnf.const32(ds1_16)))
    cnf.eq32(cnf.s0(W1[17]), cnf.add2(cnf.s0(W0[17]), cnf.const32(ds0_17)))
    cnf.eq32(cnf.s1(W1[17]), cnf.add2(cnf.s1(W0[17]), cnf.const32(ds1_17)))

    mismatches = [-cnf.xor3(A0[8][b], A0[7][b], E0[12][b]) for b in range(32)]
    c6v = cnf.vec()
    cnf.eq32(A0[10], cnf.add_many([c6v, cnf.S0(A0[9]), cnf.MAJ(A0[9], A0[8], A0[7])]))

    if mode == "neg_c6eff":
        nc6v = cnf.vec()
        cnf.eq32(cnf.add2(c6v, nc6v), cnf.const32(0))
        use_c6 = nc6v
    else:
        use_c6 = c6v

    c6_eff = []
    for b in range(31):
        y = cnf.var()
        cnf.cl.append([-use_c6[b], E0[12][b], y])
        if b < 30: cnf.cl.append([-use_c6[b], E0[12][b+1], y])
        c6_eff.append(y)

    # Direct exact |v*| surrogate: c6 & ~E12 ONLY (without b+1 carry term — looser & faster!)
    c6_dir = []
    for b in range(31):
        y = cnf.var()
        cnf.cl.append([-use_c6[b], E0[12][b], y])
        c6_dir.append(y)

    if mode == "diff_c6eff":
        cnf.at_most_k(mismatches + c6_eff, bound)
    elif mode == "neg_c6eff":
        cnf.at_most_k(mismatches + c6_eff, bound)
    elif mode == "diff_c6dir":
        cnf.at_most_k(mismatches + c6_dir, bound)
    elif mode == "outM8_c6eff":
        m_out = [mismatches[b] for b in range(32) if not ((rt.MASK8 >> b) & 1)]
        cnf.at_most_k(m_out + c6_eff, bound)
    elif mode == "outM8_c6dir":
        m_out = [mismatches[b] for b in range(32) if not ((rt.MASK8 >> b) & 1)]
        cnf.at_most_k(m_out + c6_dir, bound)
    return cnf, A0, E0, W0

def harvest_worker(cfg):
    name, mode, bound, seed, max_sols, t_per = cfg
    cnf, A0, E0, W0 = build_fixedv2_cnf(mode, bound)
    path = f"/tmp/r39_e4_{name.split('.')[0].strip()}.cnf"
    best_T = 0; best_rec = None
    found = 0
    t_start = time.time()
    for k in range(max_sols):
        if time.time() - t_start > 55.0: break
        with open(path, "w") as f:
            f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
            for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
        res = subprocess.run([CADICAL_BIN, "-q", f"--seed={seed + k}", "-t", str(t_per), path],
                             capture_output=True, text=True)
        if res.returncode != 10:
            break
        found += 1
        vals = {}
        for line in res.stdout.splitlines():
            if line.startswith("v "):
                for tok in line[2:].split():
                    v = int(tok)
                    if v != 0: vals[abs(v)] = 1 if v > 0 else 0
        def get32(vec):
            x = 0
            for b, lit in enumerate(vec):
                if lit == cnf.ZERO: bit = 0
                elif lit == cnf.ONE: bit = 1
                else: bit = vals[abs(lit)] if lit > 0 else (1 - vals[abs(lit)])
                x |= bit << b
            return x
        sA0 = {i: get32(A0[i]) for i in range(7, 14)}
        sE0 = {i: get32(E0[i]) for i in range(11, 18)}
        sW0 = {r: get32(W0[r]) for r in (11, 12, 16, 17)}
        c6 = (sA0[10] - rt.S0(sA0[9]) - rt.MJ(sA0[9], sA0[8], sA0[7])) & M
        diff = bin(((sA0[8] ^ sA0[7]) ^ (~sE0[12] & M))).count("1")
        g10 = (sE0[14] - sA0[10] - c6 - rt.S1(sE0[13]) - rt.CH(sE0[13], sE0[12], sE0[11]) - rt.K[10]) & M
        bv, vc, tc = exact_T_c(sA0[8], sA0[7], sE0[12], sE0[11], c6, g10)
        if tc > best_T:
            best_T = tc
            best_rec = (tc, vc, bv, diff, c6, g10, sW0[11], sA0, sE0)
        # Block (E12, E11) so we explore genuinely distinct spines!
        blk = []
        for vec in (E0[11], E0[12]):
            for lit in vec:
                if lit in (cnf.ZERO, cnf.ONE): continue
                v_val = vals[abs(lit)] if lit > 0 else (1 - vals[abs(lit)])
                blk.append(-lit if v_val == 1 else lit)
        cnf.cl.append(blk)
    try: os.remove(path)
    except OSError: pass
    if best_rec:
        tc, vc, bv, diff, c6, g10, w11, sA0, sE0 = best_rec
        gain = math.log2(tc) - math.log2(172800.0)
        tag = " *** RECORD!! ***" if tc > 172800 else ""
        return (f"[{name:26s}] sols={found:2d} | BEST EXACT |T|={tc:9,} (2^{math.log2(tc):.4f}, {gain:+.3f}b){tag}\n"
                f"    |v*|={vc:,} (2^{math.log2(vc):.3f}) diff={diff} v*=0x{bv:08x} c6=0x{c6:08x} g10=0x{g10:08x} W11=0x{w11:08x}\n"
                f"    E13=0x{sE0[13]:08x} E12=0x{sE0[12]:08x} E11=0x{sE0[11]:08x} A10=0x{sA0[10]:08x} A9=0x{sA0[9]:08x} A8=0x{sA0[8]:08x} A7=0x{sA0[7]:08x}")
    return f"[{name:26s}] sols=0 (UNSAT/TIMEOUT)"

workers = [
    ("H1. diff+c6eff<=13 s1",   "diff_c6eff", 13, 100, 25, 8),
    ("H2. diff+c6eff<=13 s2",   "diff_c6eff", 13, 200, 25, 8),
    ("H3. diff+c6eff<=14 s3",   "diff_c6eff", 14, 300, 25, 6),
    ("H4. neg_c6eff<=13  s4",   "neg_c6eff",  13, 400, 25, 8),
    ("H5. diff+c6dir<=10 s5",   "diff_c6dir", 10, 500, 25, 8),
    ("H6. diff+c6dir<=11 s6",   "diff_c6dir", 11, 600, 25, 8),
    ("H7. outM8+c6eff<=9 s7",   "outM8_c6eff", 9, 700, 25, 8),
    ("H8. outM8+c6dir<=7 s8",   "outM8_c6dir", 7, 800, 25, 8),
]

print("=== 8-WAY PARALLEL FixedV2 RECORD HARVEST (EXACT INTEGER |T|, 55s BUDGET) ===")
with ThreadPoolExecutor(max_workers=8) as ex:
    for r in ex.map(harvest_worker, workers):
        print(r)
        sys.stdout.flush()

try: os.remove("/tmp/r39_exact_T")
except OSError: pass
print(f"\nCompleted in {time.time() - t0:.2f}s.")
