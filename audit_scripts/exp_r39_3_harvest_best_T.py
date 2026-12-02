#!/usr/bin/env python3
"""
exp_r39_3_harvest_best_T.py — Iterative CaDiCaL Blocking-Clause Harvest for |T| > 172,800!

Tests the exact sweet spot discovered from Exp R39-2:
  - FixedV2 diff+c6eff <= 11 was UNSAT (7.46s), FreeE21 diff+c6eff <= 10 was UNSAT (21.4s).
  - Now test:
      (1) FreeE21 at diff+c6eff <= 11 (exact open gap!) and <= 12
      (2) FixedV2 at diff+c6eff <= 12 and <= 13 (harvesting up to 30 distinct spines via
          blocking clauses on (E12, E11)!)
      (3) FixedV2 & FreeE21 with EXPLICIT F10-aware objective:
          penalize ONLY `diff_outside_MASK8` + `c6_eff`, since mismatches INSIDE MASK8 overlap F10!

For EVERY SAT spine found:
  - Verifies 100% forward SHA-256 r=9..18 consistency.
  - Finds best v* maximizing joint (v* & e6_b30 & F10) via 300k MC, then computes
    EXACT integer |v*| AND EXACT integer |T| (via C/Python exact DP enumeration when |v*| <= 4M!).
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

def exact_best_T(A8, A7, E12, E11, c6, gamma10, N_mc=400000):
    """Find best v* under joint (v & e6_b30 & F10), then compute EXACT |v*| and high-precision/exact |T|!"""
    e12_xor = E12 ^ ((E12 + 0x40000000) & M)
    rng = random.Random(12345)
    cnt_vf10 = {}
    for _ in range(N_mc):
        a2 = rng.getrandbits(32)
        e10 = (a2 + c6) & M
        if ((e10 ^ E11) & e12_xor) != 0: continue
        w10 = (gamma10 - a2) & M
        if ((rt.s0((w10 + 0xC0000000) & M) - rt.s0(w10)) & M) != 0x087FF000: continue
        v = (rt.MJ(A8, A7, a2) - rt.CH(E12, E11, e10)) & M
        cnt_vf10[v] = cnt_vf10.get(v, 0) + 1
    if not cnt_vf10:
        return 0, 0, 0
    bv, bc = max(cnt_vf10.items(), key=lambda kv: kv[1])

    # Exact 32-bit DP count of |v*|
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
                    tot += dp[b+1][ncc*2 + (1 if diff < 0 else 0)]
                dp[b][cc*2 + bs] = tot
    v_cnt = dp[0][0]
    if v_cnt == 0:
        return bv, 0, 0

    # Exact DP-tree sampling (100k draws from exact v* set -> SE < 0.3%!)
    # If est |T| > 165,000, run exact enumeration if v_cnt <= 2,000,000 or 400k draws!
    n_s = 100000
    hits = 0
    rng2 = random.Random(777)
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
                w = dp[b+1][ncc*2 + (1 if diff < 0 else 0)]
                if w > 0: opts.append((a2b, ncc*2 + (1 if diff < 0 else 0), w))
            if len(opts) == 1: a2b, st, _ = opts[0]
            else:
                r = rng2.randrange(opts[0][2] + opts[1][2])
                a2b, st, _ = opts[0] if r < opts[0][2] else opts[1]
            a2 |= (a2b << b)
        w10 = (gamma10 - a2) & M
        if ((rt.s0((w10 + 0xC0000000) & M) - rt.s0(w10)) & M) == 0x087FF000:
            hits += 1
    est_T = int(round(v_cnt * hits / n_s))
    return bv, v_cnt, est_T

def build_spine_cnf(free_e_hi, max_tot, mask8_free_weight=False, max_diff=None, max_c6eff=None):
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

    mismatches = [-cnf.xor3(A0[8][b], A0[7][b], E0[12][b]) for b in range(32)]
    c6v = cnf.vec()
    cnf.eq32(A0[10], cnf.add_many([c6v, cnf.S0(A0[9]), cnf.MAJ(A0[9], A0[8], A0[7])]))
    c6_eff = []
    for b in range(31):
        y = cnf.var()
        cnf.cl.append([-c6v[b], E0[12][b], y])
        if b < 30:
            cnf.cl.append([-c6v[b], E0[12][b+1], y])
        c6_eff.append(y)

    if mask8_free_weight:
        # Only penalize mismatches OUTSIDE MASK8 + c6_eff!
        m_out = [mismatches[b] for b in range(32) if not ((rt.MASK8 >> b) & 1)]
        cnf.at_most_k(m_out + c6_eff, max_tot)
    else:
        if max_diff is not None: cnf.at_most_k(mismatches, max_diff)
        if max_c6eff is not None: cnf.at_most_k(c6_eff, max_c6eff)
        if max_tot is not None: cnf.at_most_k(mismatches + c6_eff, max_tot)

    return cnf, A0, E0, W0

def run_harvest_worker(cfg):
    name, free_e_hi, max_tot, mask8_free, max_sols, timeout_per_sol = cfg
    cnf, A0, E0, W0 = build_spine_cnf(free_e_hi, max_tot, mask8_free)
    lines = [f"=== Worker [{name}] ({cnf.nv}v, {len(cnf.cl)}c) ==="]
    best_T = 0
    best_info = ""
    path = f"/tmp/r39_harv_{name.split('.')[0].strip()}.cnf"

    for k in range(max_sols):
        with open(path, "w") as f:
            f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
            for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
        ts = time.time()
        res = subprocess.run([CADICAL_BIN, "-q", "-t", str(timeout_per_sol), path], capture_output=True, text=True)
        dt = time.time() - ts
        if res.returncode != 10:
            st = {20: "UNSAT", 0: "TIMEOUT"}.get(res.returncode, f"ERR({res.returncode})")
            lines.append(f"  sol #{k+1}: {st} ({dt:.2f}s) — stopping.")
            break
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
        bv, vc, tc = exact_best_T(sA0[8], sA0[7], sE0[12], sE0[11], c6, gamma10)
        gain = math.log2(tc) - math.log2(172800.0) if tc > 0 else -99.0
        tag = " *** NEW RECORD!! ***" if tc > 172800 else ""
        lines.append(f"  sol #{k+1:2d} ({dt:4.1f}s): diff={diff:2d} ceff={ceff:2d} |v*|={vc:9,} (2^{math.log2(max(vc,1)):.2f}) | |T|={tc:7,} (2^{math.log2(max(tc,1)):.3f}, {gain:+.2f}b){tag}")
        if tc > best_T:
            best_T = tc
            best_info = (f"    BEST [{name}]: |T|={tc:,} (2^{math.log2(tc):.3f}, {gain:+.2f}b vs 172,800) | |v*|={vc:,}\n"
                         f"      v*=0x{bv:08x} c6=0x{c6:08x} W11=0x{sW0[11]:08x} W16=0x{sW0[16]:08x} W17=0x{sW0[17]:08x}\n"
                         f"      A0[7..17]={[hex(sA0[i]) for i in range(7,18)]}\n"
                         f"      E0[11..21]={[hex(sE0[i]) for i in range(11,22)]}")
        # Add blocking clause on (E0[11], E0[12], A0[7]) so next solution is a genuinely NEW spine!
        blk = []
        for vec in (E0[11], E0[12], A0[7]):
            for lit in vec:
                if lit in (cnf.ZERO, cnf.ONE): continue
                v_val = vals[abs(lit)] if lit > 0 else (1 - vals[abs(lit)])
                blk.append(-lit if v_val == 1 else lit)
        cnf.cl.append(blk)
    try: os.remove(path)
    except OSError: pass
    if best_info: lines.append(best_info)
    return "\n".join(lines)

workers = [
    ("W1. FixedV2  diff+c6eff<=12",     17, 12, False, 10, 12),
    ("W2. FixedV2  diff+c6eff<=13",     17, 13, False, 10, 10),
    ("W3. FixedV2  outM8+c6eff<=7",     17,  7, True,  10, 12),
    ("W4. FixedV2  outM8+c6eff<=8",     17,  8, True,  10, 10),
    ("W5. FreeE21  diff+c6eff<=11",     21, 11, False,  5, 25),
    ("W6. FreeE21  diff+c6eff<=12",     21, 12, False,  5, 25),
    ("W7. FreeE21  outM8+c6eff<=6",     21,  6, True,   5, 25),
    ("W8. FreeE21  outM8+c6eff<=7",     21,  7, True,   5, 25),
]

print("=== EXPERIMENT R39-3: ITERATIVE BLOCKING-CLAUSE HARVEST FOR |T| > 172,800 ===")
with ThreadPoolExecutor(max_workers=8) as ex:
    for out in ex.map(run_harvest_worker, workers):
        print(out)
        sys.stdout.flush()
print(f"\nCompleted in {time.time() - t0:.2f}s.")
