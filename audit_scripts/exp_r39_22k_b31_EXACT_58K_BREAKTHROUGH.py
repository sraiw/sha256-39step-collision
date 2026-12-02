#!/usr/bin/env python3
"""exp_r39_22k_b31_EXACT_58K_BREAKTHROUGH.py — Exact Eliminated ~60K-Clause Free-Middle b=31 Solver!

Algebraic Exact Elimination (saves ~13K clauses vs 22j with ZERO loss of exactness!):
  - A[7] (AE_11), A[8] (AE_12), A[9] (AE_13 concrete), and W0[11]/W1[11] concrete adders are
    100% redundant for r=8..18 satisfiability:
      * AE_11 & AE_12 hold unconditionally for ANY (A[9..12], E[11..12]) (dA[12]==dE[12]==2^31)!
      * AE_13 reduces to its exact 4-bit-active differential equation dE[13]+dS0(A[12])+dMAJ=dA[13]!
      * r=11 reduces to its exact (u,n) diff equation dE[15]-dS1(E[14])-dCH(E[14..12])=dW[11]!
      * Once SAT, (A[9], A[8], A[7], W0[11]) reconstruct in 4 lines of exact arithmetic and
        verify 100% full-forward across ALL rounds r=8..18 + all schedule equations!
  - And remember: once we have ONE concrete (A[10..21], E[12..21]), we can sweep ALL valid E[11]
    siblings preserving dCH10 to hit the best ds0(W[11]) = -ds1(W[24]) AND build a b=31 Monster cluster!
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

def build_exact_60k_b31(dw11):
    """Exact eliminated ~60K-clause CNF for FULL r=8..18 concrete b=31 (with [w0] right boundary)!"""
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}

    # A[10..21] ONLY (A[7,8,9] reconstruct uniquely afterwards!)
    for i in range(10, 22):
        A0[i] = cnf.vec()
        if i in (10, 11, 14, 15, 21): A1[i] = A0[i]
        elif i == 12: A1[i] = A0[i][:31] + [-A0[i][31]]
        elif i in (18, 19, 20):
            m = f22.W0_xA[i]
            A1[i] = [cnf.var() if ((m >> b) & 1) else A0[i][b] for b in range(32)]
            c22.diff_eq(cnf, [(A0[i], A1[i])], [], f22.W0_dA[i])
        else:
            A1[i] = cnf.vec() # FREE A[13], A[16], A[17]!

    # E[11..21]
    for i in range(11, 22):
        E0[i] = cnf.vec()
        if i in (11, 18): E1[i] = E0[i]
        elif i == 12: E1[i] = E0[i][:31] + [-E0[i][31]]
        elif i in (19, 20, 21):
            m = f22.W0_xE[i]
            E1[i] = [cnf.var() if ((m >> b) & 1) else E0[i][b] for b in range(32)]
            c22.diff_eq(cnf, [(E0[i], E1[i])], [], f22.W0_dE[i])
        else:
            E1[i] = cnf.vec() # FREE E[13..17]!

    # 1. Exact concrete A-E links ONLY for idx = 14..21 (8 links: defines A[10], A[11] and couples 16..21!)
    for idx in range(14, 22):
        s0_0, s0_1 = e22.fold_S0_pair(cnf, A0[idx-1], A1[idx-1], False)
        mj_0, mj_1 = e22.fold_MAJ_pair(cnf, A0[idx-1], A0[idx-2], A0[idx-3], A1[idx-1], A1[idx-2], A1[idx-3], False)
        t2_0 = cnf.add2(s0_0, mj_0)
        cnf.eq32(cnf.add2(E0[idx], t2_0), cnf.add2(A0[idx-4], A0[idx]))
        t2_1 = t2_0 if (s0_0 == s0_1 and mj_0 == mj_1) else cnf.add2(s0_1, mj_1)
        cnf.eq32(cnf.add2(E1[idx], t2_1), cnf.add2(A1[idx-4], A1[idx]))

    # 2. Exact differential AE_13 (only 3 active bits in S0(A[12]) + 1 bit in MAJ! Defines branch-consistency of A[9]!)
    c22.diff_eq(cnf,
                [(E0[13], E1[13]), e22.fold_S0_pair(cnf, A0[12], A1[12], True),
                 e22.fold_MAJ_pair(cnf, A0[12], A0[11], A0[10], A1[12], A1[11], A1[10], True)],
                [(A0[13], A1[13])], 0)

    # 3. r=9, r=10, r=11 exact differential E-updates (ZERO W0[11] concrete adder!)
    c22.diff_eq(cnf, [(E0[13], E1[13])], [e22.fold_S1_pair(cnf, E0[12], E1[12], True)], h20.DW9)
    c22.diff_eq(cnf, [(E0[14], E1[14])],
                [e22.fold_S1_pair(cnf, E0[13], E1[13], True),
                 e22.fold_CH_pair(cnf, E0[13], E0[12], E0[11], E1[13], E1[12], E1[11], True)], h20.DW10)
    c22.diff_eq(cnf, [(E0[15], E1[15])],
                [e22.fold_S1_pair(cnf, E0[14], E1[14], True),
                 e22.fold_CH_pair(cnf, E0[14], E0[13], E0[12], E1[14], E1[13], E1[12], True)], dw11)

    # 4. Exact concrete W[12, 16, 17] + linear schedule specs!
    W0, W1 = {}, {}
    sp16 = h20.compute_lin_spec(h20.DW16, 0x11002000, s1, (-dw11) & M)
    sp12 = h20.compute_lin_spec(h20.DW12, 0x00205000, s0, (-dw11) & M)
    for r in (12, 16, 17):
        W0[r] = cnf.vec()
        if r == 12:
            W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x00205000, h20.DW12)
            h20.apply_lin_w(cnf, W0[r], sp12, "s0")
        elif r == 16:
            W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x11002000, h20.DW16)
            h20.apply_lin_w(cnf, W0[r], h20.W16_s0, "s0"); h20.apply_lin_w(cnf, W0[r], sp16, "s1")
        elif r == 17:
            W1[r] = W0[r][:31] + [-W0[r][31]]
            h20.apply_lin_w(cnf, W0[r], h20.W17_s0, "s0"); h20.apply_lin_w(cnf, W0[r], h20.W17_s1, "s1")
        idx = r + 4; Kr = cnf.const32(K[r])
        s1_0, s1_1 = e22.fold_S1_pair(cnf, E0[idx-1], E1[idx-1], False)
        ch_0, ch_1 = e22.fold_CH_pair(cnf, E0[idx-1], E0[idx-2], E0[idx-3], E1[idx-1], E1[idx-2], E1[idx-3], False)
        cnf.eq32(E0[idx], cnf.add_many([A0[idx-4], E0[idx-4], s1_0, ch_0, Kr, W0[r]]))
        cnf.eq32(E1[idx], cnf.add_many([A1[idx-4], E1[idx-4], s1_1, ch_1, Kr, W1[r]]))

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
    p = f"/tmp/r39_22k_{os.getpid()}_{tag}.cnf"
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
    wid, tag, dw11, opts, seed, tout = job
    cnf, A0, A1, E0, E1, W0, W1 = build_exact_60k_b31(dw11)
    print(f"  [w{wid}] {tag} built: v={cnf.nv} cl={len(cnf.cl)} (EXACT ELIMINATED!)", flush=True)
    rc, dt, vals = run_cadical_opts(cnf, opts, seed, tout, f"w{wid}")
    st = {10: "CONCRETE_SAT!!", 20: "UNSAT"}.get(rc, f"TO({rc})")
    if rc != 10:
        return f"  [w{wid}] {tag:36s}: {st:14s} in {dt:5.2f}s (cl={len(cnf.cl)})", None
    # Reconstruct A[9], A[8], A[7] and W[11] in exact closed form!
    cA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(10, 22)}
    cA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(10, 22)}
    cE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
    cE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
    for idx in (13, 12, 11):
        cA0[idx-4] = (cE0[idx] - cA0[idx] + S0(cA0[idx-1]) + MJ(cA0[idx-1], cA0[idx-2], cA0[idx-3])) & M
        cA1[idx-4] = cA0[idx-4]
    cW0 = {r: l20.eval_vec(cnf, W0[r], vals) for r in W0}
    cW1 = {r: l20.eval_vec(cnf, W1[r], vals) for r in W1}
    cW0[11] = (cE0[15] - cA0[11] - cE0[11] - S1(cE0[14]) - CH(cE0[14], cE0[13], cE0[12]) - K[11]) & M
    cW1[11] = (cW0[11] + dw11) & M
    obs_ds0 = (s0(cW1[11]) - s0(cW0[11])) & M
    ok, vmsg = l20.verify_full(cA0, cA1, cE0, cE1, dw11, obs_ds0)
    hw17 = bin(cE0[21] ^ cE1[21]).count("1")
    return (f"  [w{wid}] {tag:36s}: *** CONCRETE_SAT!! *** in {dt:5.2f}s | ok={ok}({vmsg}) hw17={hw17} W16={cW0[16]:08x} W17={cW0[17]:08x} ds0={obs_ds0:08x}",
            (tag, dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1) if ok else None)

def main():
    TOUT = 120
    jobs = [
        (0, "0c03b558 --sat   s=101",   0x0c03b558,   ["--sat"],             101, TOUT),
        (1, "0c03b558 default s=202",   0x0c03b558,   [],                    202, TOUT),
        (2, "0c03b558 --sat   s=303",   0x0c03b558,   ["--sat", "--walk=1"], 303, TOUT),
        (3, "0c03b9a8 --sat   s=404",   l20.DW11_2V2, ["--sat"],             404, TOUT),
    ]
    print(f"=== [22k] 4-P-CORE EXACT-ELIMINATED ~60K-CLAUSE FREE-MIDDLE b=31 SOLVER (tout={TOUT}s) ===", flush=True)
    t0 = time.time()
    hits = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        for hdr, sol in ex.map(run_job, jobs):
            print(hdr, flush=True)
            if sol is not None: hits.append(sol)
    print(f"\n[22k] Done in {time.time()-t0:.2f}s | CONCRETE FULL-FORWARD VERIFIED b=31 HITS = {len(hits)}")
    if hits:
        outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_22k_CONCRETE_BREAKTHROUGH.txt")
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
