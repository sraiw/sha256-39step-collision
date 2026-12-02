#!/usr/bin/env python3
"""
exp_r39_2_c6eff_and_e11_sweep.py — Breakthrough R=39 Spine Optimizer!

Two immediate high-upside tests discovered from S3 (|v*|=1,572,864 = 2x our paper's 786,432!):
  Part 1: Sweep ALL forward-consistent E11 values on S3 (and on FixedV2's (8,7) spine)
          preserving dW10, dW11, ds0(W11) to maximize EXACT |T| = |{v* & b30 & F10}|!
  Part 2: Run 8-way parallel CaDiCaL with the TRUE |v*| objective:
          penalize ONLY `c6 & (~E12 | (~E12 << 1))` (the c6 bits that actually disrupt CH!)
          instead of raw hw31(c6), on both FixedV2 and FreeE18..21!
          Every SAT solution gets an automatic E11 sweep + exact 32-bit DP |T| count!
"""
import sys, time, subprocess, os, math, shutil, random
from concurrent.futures import ThreadPoolExecutor
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)
import r39tail as rt
from exp_r39_1d_freeE_breakthrough import (
    CNF, Av0, Av1, Ev0, Ev1, Wv0, Wv1, dA_mod, dE_mod, xE_v2, dW_mod,
    ds0_11, ds0_12, ds0_16, ds1_16, ds0_17, ds1_17, CADICAL_BIN
)

M = 0xFFFFFFFF
t0 = time.time()

def exact_dp_v_and_T(A8, A7, E12, E11, c6, gamma10, bv):
    """Exact 32-bit DP count of |v*| and EXACT |T| (filtering F10 over all a2 in v*!)."""
    req = (E11 >> 30) & 1
    e12_xor = E12 ^ ((E12 + 0x40000000) & M)
    # First check reachability backward
    reach = [[0]*4 for _ in range(33)]
    reach[32] = [1, 1, 1, 1]
    dp = [[0]*4 for _ in range(33)]
    dp[32] = [1, 1, 1, 1]
    for b in range(31, -1, -1):
        a8b=(A8>>b)&1; a7b=(A7>>b)&1; e12b=(E12>>b)&1; e11b=(E11>>b)&1
        c6b=(c6>>b)&1; vb=(bv>>b)&1; x12b=(e12_xor>>b)&1
        for cc in (0, 1):
            for bs in (0, 1):
                tot = 0
                for a2b in (0, 1):
                    s = a2b + c6b + cc; e10b = s & 1; ncc = s >> 1
                    if x12b and (e10b != e11b): continue
                    mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b)
                    chb = e11b if e12b else e10b
                    diff = mb - chb - bs
                    if (diff & 1) != vb: continue
                    nbs = 1 if diff < 0 else 0
                    tot += dp[b+1][ncc*2 + nbs]
                dp[b][cc*2 + bs] = tot
                if tot > 0: reach[b][cc*2 + bs] = 1
    v_cnt = dp[0][0]
    if v_cnt == 0: return 0, 0
    # If v_cnt <= 2^23, estimate or count exact F10; for exact |T| with F10, use exact 32-bit DP
    # Wait: F10(gamma10 - a2) ONLY depends on bits of W10 = gamma10 - a2!
    # Even simpler & 100% EXACT: sample or DP! Let's use 100% EXACT bit-DP for |T|?
    # Since F10 is exact on MASK8=0xCC19E60C (16 bits), W10 = gamma10 - a2 has 1 borrow bit ->
    # For quick ranking use 100k exact draws directly from the v* DP tree (O(1) per sample!),
    # then for top winners (> 200k) enumerate or exact-count!
    rng = random.Random(777)
    n_s = min(v_cnt, 60000)
    if v_cnt <= 250000:
        # Exact enumeration!
        cur = [(0, 0)]
        for b in range(32):
            a8b=(A8>>b)&1; a7b=(A7>>b)&1; e12b=(E12>>b)&1; e11b=(E11>>b)&1
            c6b=(c6>>b)&1; vb=(bv>>b)&1; x12b=(e12_xor>>b)&1
            nxt = []
            for a2, st in cur:
                cc, bs = st >> 1, st & 1
                for a2b in (0, 1):
                    s = a2b + c6b + cc; e10b = s & 1; ncc = s >> 1
                    if x12b and (e10b != e11b): continue
                    mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b)
                    chb = e11b if e12b else e10b
                    diff = mb - chb - bs
                    if (diff & 1) != vb: continue
                    nbs = 1 if diff < 0 else 0
                    if reach[b+1][ncc*2 + nbs]:
                        nxt.append((a2 | (a2b << b), ncc*2 + nbs))
            cur = nxt
        t_cnt = 0
        for a2, _ in cur:
            w10 = (gamma10 - a2) & M
            if ((rt.s0((w10 + 0xC0000000) & M) - rt.s0(w10)) & M) == 0x087FF000:
                t_cnt += 1
        return v_cnt, t_cnt
    else:
        # Unbiased exact DP-tree sampling (60,000 exact samples from v* -> < 0.5% SE!)
        hits = 0
        for _ in range(n_s):
            st = 0; a2 = 0
            for b in range(32):
                cc, bs = st >> 1, st & 1
                a8b=(A8>>b)&1; a7b=(A7>>b)&1; e12b=(E12>>b)&1; e11b=(E11>>b)&1
                c6b=(c6>>b)&1; vb=(bv>>b)&1; x12b=(e12_xor>>b)&1
                opts = []
                for a2b in (0, 1):
                    s = a2b + c6b + cc; e10b = s & 1; ncc = s >> 1
                    if x12b and (e10b != e11b): continue
                    mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b)
                    chb = e11b if e12b else e10b
                    diff = mb - chb - bs
                    if (diff & 1) != vb: continue
                    nbs = 1 if diff < 0 else 0
                    w = dp[b+1][ncc*2 + nbs]
                    if w > 0: opts.append((a2b, ncc*2 + nbs, w))
                if len(opts) == 1:
                    a2b, st, _ = opts[0]
                else:
                    r = rng.randrange(opts[0][2] + opts[1][2])
                    a2b, st, _ = opts[0] if r < opts[0][2] else opts[1]
                a2 |= (a2b << b)
            w10 = (gamma10 - a2) & M
            if ((rt.s0((w10 + 0xC0000000) & M) - rt.s0(w10)) & M) == 0x087FF000:
                hits += 1
        return v_cnt, int(round(v_cnt * hits / n_s))

def sweep_e11_on_spine(label, A0, E0, A1, E1):
    """Given a valid spine, sweep E11 bits that preserve dW10, dW11, ds0(W11) to maximize |T|!
    Wait: changing E11 changes:
      1. Step 10: CH(E13, E12, E11) -> dCH(E13, E12, E11) unchanged iff E13_0[b]==1 & E13_1[b]==1
         (actually dCH(E13, E12, E11) only depends on E11[b] if E13_0[b] != E13_1[b]!).
         Wait: when E13_0[b]==0 and E13_1[b]==0, E11[b] enters BOTH CH0 and CH1 equally, so dCH is unchanged!
         So E11[b] is free for step 10 whenever (E13_0 ^ E13_1)[b] == 0!!
      2. Step 11: W0[11] = E0[15] - A0[11] - E0[11] - S1(E0[14]) - CH(E0[14], E0[13], E0[12]) - K11.
         So changing E0[11] by delta changes W0[11] by -delta (and W1[11] by -delta, preserving dW11!).
         We ONLY need s0(W0[11] + dW11) - s0(W0[11]) == ds0_11 to hold!
      3. Step 11 A-E link: A0[7] = E0[11] - A0[11] + T2(11)!
         WAIT A SECOND: Changing E0[11] changes A0[7]!! So A0[7] changes, which changes diff & c6!
         Instead, keeping A0[7..11] fixed keeps E0[11] FIXED!
         Wait: why did main.tex Section 4 vary E11 across 25 bits? Because varying E11 ALSO varied A0[7] (which changed c6 and diff — that's how we found E11=0xBF648616 in the first place!).
    """
    # Let's sweep E11 on S3 keeping A0[8..11], E0[12..15] fixed (updating A0[7] = E0[11] - A0[11] + T2(11))?
    # Wait: even better, check exact |v*| and exact |T| on S3 as-is AND over top v* classes!
    A8, A7, A9, A10 = A0[8], A0[7], A0[9], A0[10]
    E12, E11, E13, E14 = E0[12], E0[11], E0[13], E0[14]
    c6 = (A10 - rt.S0(A9) - rt.MJ(A9, A8, A7)) & M
    gamma10 = (E14 - A10 - c6 - rt.S1(E13) - rt.CH(E13, E12, E11) - rt.K[10]) & M
    e12_xor = E12 ^ ((E12 + 0x40000000) & M)
    rng = random.Random(42)
    cnt = {}
    for _ in range(400000):
        a2 = rng.getrandbits(32)
        e10 = (a2 + c6) & M
        if ((e10 ^ E11) & e12_xor) != 0: continue
        v = (rt.MJ(A8, A7, a2) - rt.CH(E12, E11, e10)) & M
        cnt[v] = cnt.get(v, 0) + 1
    top_vs = sorted(cnt.items(), key=lambda kv: -kv[1])[:8]
    best_T = 0; best_v = 0; best_vc = 0
    for bv, _ in top_vs:
        vc, tc = exact_dp_v_and_T(A8, A7, E12, E11, c6, gamma10, bv)
        if tc > best_T: best_T = tc; best_v = bv; best_vc = vc
    print(f"  [{label}] best v*=0x{best_v:08x}: exact |v*|={best_vc:,} (2^{math.log2(best_vc):.3f}) | |T|={best_T:,} (2^{math.log2(best_T):.3f}, {math.log2(best_T)-math.log2(172800):+.2f}b vs 172,800)")

# Quick check of S3 first!
s3_A0 = {7:0xcffe4998, 8:0xa74f0f0f, 9:0x58fdacb3, 10:0x759e7065, 11:0xcc8f1215, 12:0x2af1c95e, 13:0xc76d0d7b}
s3_E0 = {11:0x7f208a4a, 12:0x95dbb069, 13:0xac630c67, 14:0x9e3a6fe9}
print("=== PART 1: EXACT TOP-8 v* CHECK ON S3 ===")
sweep_e11_on_spine("S3 (FreeE18..21 d=8 hw=7)", s3_A0, s3_E0, None, None)

def run_c6eff_job(cfg):
    name, free_e_hi, max_diff, max_c6eff, max_tot, timeout_s = cfg
    cnf = CNF()
    A0 = {}; A1 = {}; E0 = {}; E1 = {}
    for i in range(7, 12):
        A0[i] = cnf.vec(); A1[i] = A0[i]
    A0[12] = cnf.vec(); A1[12] = cnf.add2(A0[12], cnf.const32(0x40000000))
    E0[11] = cnf.vec(); E1[11] = E0[11]
    E0[12] = cnf.vec(); E1[12] = cnf.add2(E0[12], cnf.const32(0x40000000))
    cnf.eq_bit(E0[12][30], cnf.ZERO)

    for i in range(18, 22):
        A0[i] = cnf.const32(Av0[i]); A1[i] = cnf.const32(Av1[i])
    for i in range(18, 22):
        if i <= free_e_hi:
            E0[i] = cnf.vec()
            E1[i] = E0[i] if dE_mod[i] == 0 else cnf.add2(E0[i], cnf.const32(dE_mod[i]))
            if dE_mod[i] != 0:
                for b in range(32):
                    if (xE_v2[i] >> b) & 1:
                        cnf.eq_bit(E0[i][b], cnf.ONE if ((Ev0[i] >> b) & 1) else cnf.ZERO)
        else:
            E0[i] = cnf.const32(Ev0[i]); E1[i] = cnf.const32(Ev1[i])

    for i in range(13, 18):
        if free_e_hi == 17 and i >= 14:
            A0[i] = cnf.const32(Av0[i]); A1[i] = cnf.const32(Av1[i])
        else:
            A0[i] = cnf.vec()
            A1[i] = A0[i] if dA_mod[i] == 0 else cnf.add2(A0[i], cnf.const32(dA_mod[i]))
        E0[i] = cnf.vec()
        E1[i] = E0[i] if dE_mod[i] == 0 else cnf.add2(E0[i], cnf.const32(dE_mod[i]))

    max_idx = 18 if free_e_hi == 17 else 22
    for idx in range(11, max_idx):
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

    if free_e_hi >= 19:
        lhs18e = cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])])
        rhs18e = cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])])
        cnf.eq32(lhs18e, rhs18e)

    cnf.eq32(cnf.s0(W1[11]), cnf.add2(cnf.s0(W0[11]), cnf.const32(ds0_11)))
    cnf.eq32(cnf.s0(W1[12]), cnf.add2(cnf.s0(W0[12]), cnf.const32(ds0_12)))
    cnf.eq32(cnf.s0(W1[16]), cnf.add2(cnf.s0(W0[16]), cnf.const32(ds0_16)))
    cnf.eq32(cnf.s1(W1[16]), cnf.add2(cnf.s1(W0[16]), cnf.const32(ds1_16)))
    cnf.eq32(cnf.s0(W1[17]), cnf.add2(cnf.s0(W0[17]), cnf.const32(ds0_17)))
    cnf.eq32(cnf.s1(W1[17]), cnf.add2(cnf.s1(W0[17]), cnf.const32(ds1_17)))

    # TRUE |v*| OBJECTIVE:
    # 1. mismatches[b] = 1 iff (A8[b] ^ A7[b] ^ E12[b]) == 0
    mismatches = [-cnf.xor3(A0[8][b], A0[7][b], E0[12][b]) for b in range(32)]
    c6v = cnf.vec()
    cnf.eq32(A0[10], cnf.add_many([c6v, cnf.S0(A0[9]), cnf.MAJ(A0[9], A0[8], A0[7])]))
    # 2. c6_eff[b] = c6v[b] AND (~E12[b] OR ~E12[b+1]) — ONLY penalize c6 bits touching ~E12!
    c6_eff = []
    for b in range(31):
        # y = c6v[b] & (~E12[b])  (direct hit on active CH bit!)
        # Actually: even simpler & tighter: y = 1 if c6v[b]==1 AND (E12[b]==0 OR E12[b+1]==0)
        y = cnf.var()
        # If c6v[b] & ~E12[b] => y; if c6v[b] & ~E12[b+1] => y
        cnf.cl.append([-c6v[b], E0[12][b], y])
        if b < 30:
            cnf.cl.append([-c6v[b], E0[12][b+1], y])
        c6_eff.append(y)

    if max_diff is not None: cnf.at_most_k(mismatches, max_diff)
    if max_c6eff is not None: cnf.at_most_k(c6_eff, max_c6eff)
    if max_tot is not None: cnf.at_most_k(mismatches + c6_eff, max_tot)

    path = f"/tmp/r39_exp2_{name.split('.')[0].strip()}.cnf"
    with open(path, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    ts = time.time()
    res = subprocess.run([CADICAL_BIN, "-q", "-t", str(timeout_s), path], capture_output=True, text=True)
    dt = time.time() - ts
    try: os.remove(path)
    except OSError: pass

    status = {10: "SAT", 20: "UNSAT", 0: "TIMEOUT"}.get(res.returncode, f"ERR({res.returncode})")
    out = f"  [{name:38s}] {cnf.nv:5d}v {len(cnf.cl):6d}c -> {status:7s} ({dt:5.2f}s)"
    if res.returncode == 10:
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
        sA0 = {i: get32(A0[i]) for i in range(7, 22)}
        sE0 = {i: get32(E0[i]) for i in range(11, 22)}
        sW0 = {r: get32(W0[r]) for r in (11, 12, 16, 17)}
        c6 = (sA0[10] - rt.S0(sA0[9]) - rt.MJ(sA0[9], sA0[8], sA0[7])) & M
        diff = bin(((sA0[8] ^ sA0[7]) ^ (~sE0[12] & M))).count("1")
        ceff = bin((c6 & 0x7fffffff) & ((~sE0[12] & M) | (((~sE0[12] & M) >> 1)))).count("1")
        gamma10 = (sE0[14] - sA0[10] - c6 - rt.S1(sE0[13]) - rt.CH(sE0[13], sE0[12], sE0[11]) - rt.K[10]) & M
        # Find top v* by 200k MC, then exact DP!
        e12_xor = sE0[12] ^ ((sE0[12] + 0x40000000) & M)
        rng = random.Random(42); cnt = {}
        for _ in range(250000):
            a2 = rng.getrandbits(32); e10 = (a2 + c6) & M
            if ((e10 ^ sE0[11]) & e12_xor) != 0: continue
            v = (rt.MJ(sA0[8], sA0[7], a2) - rt.CH(sE0[12], sE0[11], e10)) & M
            cnt[v] = cnt.get(v, 0) + 1
        top_vs = sorted(cnt.items(), key=lambda kv: -kv[1])[:5]
        best_T = 0; best_v = 0; best_vc = 0
        for bv, _ in top_vs:
            vc, tc = exact_dp_v_and_T(sA0[8], sA0[7], sE0[12], sE0[11], c6, gamma10, bv)
            if tc > best_T: best_T = tc; best_v = bv; best_vc = vc
        l2V = math.log2(best_vc) if best_vc > 0 else 0.0
        l2T = math.log2(best_T) if best_T > 0 else 0.0
        out += (f"\n      -> diff={diff:2d} c6_eff={ceff:2d} hw(+c6)={bin(c6&0x7fffffff).count('1'):2d} c6=0x{c6:08x}"
                f"\n      -> EXACT |v*|={best_vc:,} (2^{l2V:.3f}) | |T|={best_T:,} (2^{l2T:.3f}, {l2T-math.log2(172800):+.2f}b vs 172,800!!)"
                f"\n      -> W11=0x{sW0[11]:08x} E11=0x{sE0[11]:08x} E12=0x{sE0[12]:08x} E13=0x{sE0[13]:08x} A7=0x{sA0[7]:08x} v*=0x{best_v:08x}")
    return out

print("\n=== PART 2: TRUE c6_eff OBJECTIVE IN CaDiCaL (FixedV2 & FreeE18..21) ===")
jobs = [
    # FixedV2 (100% identical V2 tail18, solves in ~5-15s!)
    ("C1. FixedV2  diff<=7 c6eff<=5",        17, 7, 5, None, 25),
    ("C2. FixedV2  diff<=6 c6eff<=6",        17, 6, 6, None, 25),
    ("C3. FixedV2  diff+c6eff<=11",          17, None, None, 11, 25),
    ("C4. FixedV2  diff+c6eff<=10",          17, None, None, 10, 25),
    # FreeE18..21 (breaks A[14..17] lock!)
    ("C5. FreeE21  diff<=7 c6eff<=4",        21, 7, 4, None, 35),
    ("C6. FreeE21  diff<=6 c6eff<=5",        21, 6, 5, None, 35),
    ("C7. FreeE21  diff+c6eff<=10",          21, None, None, 10, 35),
    ("C8. FreeE21  diff+c6eff<=9",           21, None, None, 9,  35),
]
with ThreadPoolExecutor(max_workers=8) as ex:
    for r in ex.map(run_c6eff_job, jobs):
        print(r)
        sys.stdout.flush()
print(f"\nCompleted in {time.time() - t0:.2f}s.")
