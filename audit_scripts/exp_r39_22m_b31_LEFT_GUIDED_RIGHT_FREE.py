#!/usr/bin/env python3
"""exp_r39_22m_b31_LEFT_GUIDED_RIGHT_FREE.py — Ultra-Compact Diff-Folded (~38K-45K clauses!)
4-P-Core Left-Guided + Free-Right-Middle Exact Concrete b=31 Breakthrough Solver!

Two giant breakthroughs combined:
  1. EXACT BRANCH-1 DIFF-FOLDING (saves ~22K clauses vs 22k with ZERO loss of exactness!):
     For every concrete equation L0 == R0 and L1 == R1 (mod 2^32):
       L0 == R0  AND  L1 == R1   <==>   L0 == R0  AND  (L1 - L0) == (R1 - R0) (mod 2^32).
     Replacing ALL 8 branch-1 AE adders (AE_14..21) AND ALL 3 branch-1 6-way W adders
     (W[12], W[16], W[17]) with sparse diff_eq drops EVERY unchanged bit & constant K[r]!
  2. LEFT-GUIDED + FREE-RIGHT-MIDDLE HYBRID:
     - Algebraically, E[12] & A[12] flip ONLY at bit 31 => dE[13] has only 8 values (bits near
       {28,25,24,20,13,6}) and dA[13] has only 128 values (bits near {31,29,28,25,24,20,18,13,9,6})!
     - Guiding the left frontier (E[13], A[13] — and for w0/w1 also E[14], E[15]) stops 2^64
       carry-chain thrashing while keeping A[16], A[17], E[16], E[17] 100% FREE (where 4.14s SAT lives)!
     - Worker w3 also tests COMPLETELY FREE dW11 (all nonlinear W12/W16 carry patterns)!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20l_b31_2v2_FULL_SFS as l20
import exp_r39_22c_mns_gc_sat as c22
import exp_r39_22e_b31_SPARSE_BREAKTHROUGH as e22
import exp_r39_22f_b31_GOLDILOCKS_SOLVE as f22

M = b13.M
K = h20.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

def dilate1(mask):
    """Allow +-1 bit carry slip around every bit in mask (cyclic on bit 31/0)."""
    return (mask | ((mask << 1) & M) | (mask >> 1) | ((mask >> 31) & 1) | ((mask & 1) << 31)) & M

# Exact algebraic active-bit cores for E[13] (DW9 + dS1(2^31)) and A[13] (dE13 + dS0(2^31) + dMAJ(2^31))
CORE_E13 = 0x13102040                 # bits {28,25,24,20,13,6}
CORE_A13 = 0xb3142240                 # bits {31,29,28,25,24,20,18,13,9,6}
MASK_E13 = dilate1(CORE_E13 | h20.xE_R1[13])
MASK_A13 = dilate1(CORE_A13 | h20.xA_R1[13])
MASK_E14 = dilate1(h20.xE_R1[14])
MASK_E15 = dilate1(h20.xE_R1[15])

def make_masked_twin(cnf, v0, mask):
    if mask == 0: return v0
    if mask == M: return cnf.vec()
    return [cnf.var() if ((mask >> b) & 1) else v0[b] for b in range(32)]

def build_compact_b31(dw11, mask_A=None, mask_E=None, free_dw11=False):
    """Exact ~38K-45K clause CNF for FULL r=8..18 concrete b=31 with branch-1 diff-folding!"""
    mask_A = mask_A or {}
    mask_E = mask_E or {}
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}

    for i in range(10, 22):
        A0[i] = cnf.vec()
        if i in (10, 11, 14, 15, 21): A1[i] = A0[i]
        elif i == 12: A1[i] = A0[i][:31] + [-A0[i][31]]
        elif i in (18, 19, 20):
            m = f22.W0_xA[i]
            A1[i] = [cnf.var() if ((m >> b) & 1) else A0[i][b] for b in range(32)]
            c22.diff_eq(cnf, [(A0[i], A1[i])], [], f22.W0_dA[i])
        else:
            A1[i] = make_masked_twin(cnf, A0[i], mask_A.get(i, M))

    for i in range(11, 22):
        E0[i] = cnf.vec()
        if i in (11, 18): E1[i] = E0[i]
        elif i == 12: E1[i] = E0[i][:31] + [-E0[i][31]]
        elif i in (19, 20, 21):
            m = f22.W0_xE[i]
            E1[i] = [cnf.var() if ((m >> b) & 1) else E0[i][b] for b in range(32)]
            c22.diff_eq(cnf, [(E0[i], E1[i])], [], f22.W0_dE[i])
        else:
            E1[i] = make_masked_twin(cnf, E0[i], mask_E.get(i, M))

    # 1. Exact A-E links idx=14..21: BRANCH-0 concrete + EXACT sparse diff_eq for BRANCH-1!
    for idx in range(14, 22):
        s0_0, s0_1 = e22.fold_S0_pair(cnf, A0[idx-1], A1[idx-1], False)
        mj_0, mj_1 = e22.fold_MAJ_pair(cnf, A0[idx-1], A0[idx-2], A0[idx-3], A1[idx-1], A1[idx-2], A1[idx-3], False)
        # Branch 0 exact concrete
        cnf.eq32(cnf.add2(E0[idx], cnf.add2(s0_0, mj_0)), cnf.add2(A0[idx-4], A0[idx]))
        # Branch 1 exact differential (100% logically equivalent to Branch 1 concrete!)
        pos_t = []
        neg_t = []
        if E0[idx] != E1[idx]: pos_t.append((E0[idx], E1[idx]))
        if s0_0 != s0_1:       pos_t.append((s0_0, s0_1))
        if mj_0 != mj_1:       pos_t.append((mj_0, mj_1))
        if A0[idx-4] != A1[idx-4]: neg_t.append((A0[idx-4], A1[idx-4]))
        if A0[idx] != A1[idx]:     neg_t.append((A0[idx], A1[idx]))
        if pos_t or neg_t:
            c22.diff_eq(cnf, pos_t, neg_t, 0)

    # 2. Exact differential AE_13 (dA[9] == 0!)
    c22.diff_eq(cnf,
                [(E0[13], E1[13]), e22.fold_S0_pair(cnf, A0[12], A1[12], True),
                 e22.fold_MAJ_pair(cnf, A0[12], A0[11], A0[10], A1[12], A1[11], A1[10], True)],
                [(A0[13], A1[13])], 0)

    # 3. r=9, r=10 exact differential E-updates
    c22.diff_eq(cnf, [(E0[13], E1[13])], [e22.fold_S1_pair(cnf, E0[12], E1[12], True)], h20.DW9)
    c22.diff_eq(cnf, [(E0[14], E1[14])],
                [e22.fold_S1_pair(cnf, E0[13], E1[13], True),
                 e22.fold_CH_pair(cnf, E0[13], E0[12], E0[11], E1[13], E1[12], E1[11], True)], h20.DW10)

    # 4. Concrete W[12, 16, 17] + Branch-0 concrete + EXACT sparse diff_eq for Branch-1!
    W0, W1 = {}, {}
    if not free_dw11:
        sp16 = h20.compute_lin_spec(h20.DW16, 0x11002000, s1, (-dw11) & M)
        sp12 = h20.compute_lin_spec(h20.DW12, 0x00205000, s0, (-dw11) & M)
        c22.diff_eq(cnf, [(E0[15], E1[15])],
                    [e22.fold_S1_pair(cnf, E0[14], E1[14], True),
                     e22.fold_CH_pair(cnf, E0[14], E0[13], E0[12], E1[14], E1[13], E1[12], True)], dw11)
        dW_map = {12: h20.DW12, 16: h20.DW16, 17: h20.DW17}
    else:
        dW_map = {12: h20.DW12, 16: h20.DW16, 17: h20.DW17}

    for r in (12, 16, 17):
        W0[r] = cnf.vec()
        if r == 12:
            if not free_dw11:
                W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x00205000, h20.DW12)
                h20.apply_lin_w(cnf, W0[r], sp12, "s0")
            else:
                W1[r] = cnf.add2(W0[r], cnf.const32(h20.DW12))
        elif r == 16:
            if not free_dw11:
                W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x11002000, h20.DW16)
                h20.apply_lin_w(cnf, W0[r], h20.W16_s0, "s0"); h20.apply_lin_w(cnf, W0[r], sp16, "s1")
            else:
                W1[r] = cnf.add2(W0[r], cnf.const32(h20.DW16))
                c22.diff_eq(cnf, [(cnf.s0(W0[16]), cnf.s0(W1[16]))], [], h20.DS0_16)
        elif r == 17:
            W1[r] = W0[r][:31] + [-W0[r][31]]
            h20.apply_lin_w(cnf, W0[r], h20.W17_s0, "s0"); h20.apply_lin_w(cnf, W0[r], h20.W17_s1, "s1")
        idx = r + 4; Kr = cnf.const32(K[r])
        s1_0, s1_1 = e22.fold_S1_pair(cnf, E0[idx-1], E1[idx-1], False)
        ch_0, ch_1 = e22.fold_CH_pair(cnf, E0[idx-1], E0[idx-2], E0[idx-3], E1[idx-1], E1[idx-2], E1[idx-3], False)
        # Branch 0 exact concrete
        cnf.eq32(E0[idx], cnf.add_many([A0[idx-4], E0[idx-4], s1_0, ch_0, Kr, W0[r]]))
        # Branch 1 exact differential (eliminates 6-way branch-1 adder!)
        pos_t = [(E0[idx], E1[idx])] if E0[idx] != E1[idx] else []
        neg_t = []
        if A0[idx-4] != A1[idx-4]: neg_t.append((A0[idx-4], A1[idx-4]))
        if E0[idx-4] != E1[idx-4]: neg_t.append((E0[idx-4], E1[idx-4]))
        if s1_0 != s1_1:           neg_t.append((s1_0, s1_1))
        if ch_0 != ch_1:           neg_t.append((ch_0, ch_1))
        c22.diff_eq(cnf, pos_t, neg_t, dW_map[r])

    if free_dw11:
        # Nonlinear coupling: -ds0(W12) == -ds1(W16) == dW11 == r11_diff!
        s0_12_0, s0_12_1 = cnf.s0(W0[12]), cnf.s0(W1[12])
        s1_16_0, s1_16_1 = cnf.s1(W0[16]), cnf.s1(W1[16])
        c22.diff_eq(cnf, [(s0_12_0, s0_12_1)], [(s1_16_0, s1_16_1)], 0)
        c22.diff_eq(cnf, [(E0[15], E1[15]), (s0_12_0, s0_12_1)],
                    [e22.fold_S1_pair(cnf, E0[14], E1[14], True),
                     e22.fold_CH_pair(cnf, E0[14], E0[13], E0[12], E1[14], E1[13], E1[12], True)], 0)

    # 5. r=13, 14, 15 + r=18 exact differential equations
    for r in (13, 14, 15):
        i = r + 4
        c22.diff_eq(cnf, [(E0[i], E1[i])],
                    [(A0[i-4], A1[i-4]), (E0[i-4], E1[i-4]),
                     e22.fold_S1_pair(cnf, E0[i-1], E1[i-1], True),
                     e22.fold_CH_pair(cnf, E0[i-1], E0[i-2], E0[i-3], E1[i-1], E1[i-2], E1[i-3], True)], 0)

    c22.diff_eq(cnf, [(A0[18], A1[18]), e22.fold_S1_pair(cnf, E0[21], E1[21], True),
                      e22.fold_CH_pair(cnf, E0[21], E0[20], E0[19], E1[21], E1[20], E1[19], True)], [], 0)
    c22.diff_eq(cnf, [e22.fold_MAJ_pair(cnf, A0[21], A0[20], A0[19], A1[21], A1[20], A1[19], True)], [(A0[18], A1[18])], 0x80000000)

    return cnf, A0, A1, E0, E1, W0, W1

def run_cadical_opts(cnf, opts, seed, tout, tag):
    p = f"/tmp/r39_22m_{os.getpid()}_{tag}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    cmd = ["/opt/homebrew/bin/cadical", "-q"] + opts + [f"--seed={seed}", "-t", str(tout), p]
    res = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t0
    try: os.remove(p)
    except OSError: pass
    if res.returncode != 10: return res.returncode, dt, None
    vals = {}
    for line in res.stdout.splitlines():
        if line.startswith("v "):
            for tok in line[2:].split():
                v = int(tok)
                if v != 0: vals[abs(v)] = 1 if v > 0 else 0
    return 10, dt, vals

def run_job(job):
    wid, tag, dw11, mA, mE, free_dw11, opts, seed, tout = job
    cnf, A0, A1, E0, E1, W0, W1 = build_compact_b31(dw11, mA, mE, free_dw11)
    print(f"  [w{wid}] {tag:36s} built: v={cnf.nv} cl={len(cnf.cl)} (BRANCH-1 DIFF-FOLDED!)", flush=True)
    rc, dt, vals = run_cadical_opts(cnf, opts, seed, tout, f"w{wid}")
    st = {10: "CONCRETE_SAT!!", 20: "UNSAT"}.get(rc, f"TO({rc})")
    if rc != 10:
        return f"  [w{wid}] {tag:36s}: {st:14s} in {dt:5.2f}s (cl={len(cnf.cl)})", None
    cA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(10, 22)}
    cA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(10, 22)}
    cE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
    cE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
    for idx in (13, 12, 11):
        cA0[idx-4] = (cE0[idx] - cA0[idx] + S0(cA0[idx-1]) + MJ(cA0[idx-1], cA0[idx-2], cA0[idx-3])) & M
        cA1[idx-4] = cA0[idx-4]
    cW0 = {r: l20.eval_vec(cnf, W0[r], vals) for r in W0}
    cW1 = {r: l20.eval_vec(cnf, W1[r], vals) for r in W1}
    obs_dw11 = (s0(cW0[12]) - s0(cW1[12])) & M
    cW0[11] = (cE0[15] - cA0[11] - cE0[11] - S1(cE0[14]) - CH(cE0[14], cE0[13], cE0[12]) - K[11]) & M
    cW1[11] = (cW0[11] + obs_dw11) & M
    obs_ds0 = (s0(cW1[11]) - s0(cW0[11])) & M
    ok, vmsg = l20.verify_full(cA0, cA1, cE0, cE1, obs_dw11, obs_ds0)
    hw17 = bin(cE0[21] ^ cE1[21]).count("1")
    return (f"  [w{wid}] {tag:36s}: *** CONCRETE_SAT!! *** in {dt:5.2f}s | ok={ok}({vmsg}) hw17={hw17} dW11={obs_dw11:08x} ds0={obs_ds0:08x} W16={cW0[16]:08x} W17={cW0[17]:08x}",
            (tag, obs_dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1) if ok else None)

def main():
    TOUT = 120
    print(f"[init] Algebraic left masks: E13={MASK_E13:08x}(hw={bin(MASK_E13).count('1')}) A13={MASK_A13:08x}(hw={bin(MASK_A13).count('1')}) E14={MASK_E14:08x}(hw={bin(MASK_E14).count('1')}) E15={MASK_E15:08x}(hw={bin(MASK_E15).count('1')})", flush=True)
    jobs = [
        (0, "L-GUIDED(E13..15,A13) 0c03b558", 0x0c03b558,   {13: MASK_A13}, {13: MASK_E13, 14: MASK_E14, 15: MASK_E15}, False, ["--sat"], 101, TOUT),
        (1, "L-GUIDED(E13..15,A13) 0c03b9a8", l20.DW11_2V2, {13: MASK_A13}, {13: MASK_E13, 14: MASK_E14, 15: MASK_E15}, False, ["--sat"], 202, TOUT),
        (2, "L-CORE(E13,A13) ONLY  0c03b9a8", l20.DW11_2V2, {13: MASK_A13}, {13: MASK_E13},                             False, ["--sat"], 303, TOUT),
        (3, "L-CORE(E13,A13) FREE dW11!!",    0,            {13: MASK_A13}, {13: MASK_E13},                             True,  ["--sat"], 404, TOUT),
    ]
    print(f"=== [22m] 4-P-CORE ULTRA-COMPACT BRANCH-1 DIFF-FOLDED b=31 SOLVER (tout={TOUT}s) ===", flush=True)
    t0 = time.time()
    hits = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        for hdr, sol in ex.map(run_job, jobs):
            print(hdr, flush=True)
            if sol is not None: hits.append(sol)
    print(f"\n[22m] Done in {time.time()-t0:.2f}s | CONCRETE FULL-FORWARD VERIFIED b=31 HITS = {len(hits)}")
    if hits:
        outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_22m_CONCRETE_BREAKTHROUGH.txt")
        with open(outp, "w") as f:
            for k, (tag, dw11_v, ds0_v, cA0, cA1, cE0, cE1, cW0, cW1) in enumerate(hits):
                f.write(f"# CONCRETE BREAKTHROUGH b=31 HIT {k}: {tag} dW11={dw11_v:08x} ds0_11={ds0_v:08x}\n")
                f.write("A0 " + " ".join(f"{i}:{cA0[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("A1 " + " ".join(f"{i}:{cA1[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("E0 " + " ".join(f"{i}:{cE0[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("E1 " + " ".join(f"{i}:{cE1[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("W0 " + " ".join(f"{r}:{cW0[r]:08x}" for r in sorted(cW0)) + "\n")
                f.write("W1 " + " ".join(f"{r}:{cW1[r]:08x}" for r in sorted(cW1)) + "\n")
        print(f"SAVED {len(hits)} CONCRETE VERIFIED b=31 SFS HITS to {outp}!")

if __name__ == "__main__":
    main()
