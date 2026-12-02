#!/usr/bin/env python3
"""exp_r39_26b_sparse_diff_conc.py — Sparsity-Capped 25a (hw(xA16,xE16,xA17,xE17) <= K) -> Warm Concrete AE!

Fixes why 25a Stage 2 stalled at 10s: unconstrained DIFF_SAT picked dense weight-20+ words at r=16..17.
Adds exact sequential-counter cardinality constraints on x16,x17 in DIFF_SAT, extracts sparse
characteristics, and feeds BOTH signed masks and --phase warm-start concrete AE_14..21!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor, as_completed

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_20l_b31_2v2_FULL_SFS as l20
import exp_r39_24g_v3_concrete_killshot as g24
import exp_r39_24d_b31_concrete_killshot as d24
import exp_r39_22k_b31_EXACT_58K_BREAKTHROUGH as k22
import exp_r39_25a_diff_then_concrete as a25

M = b13.M

def add_at_most_k(cnf, lits, k):
    """Sequential counter encoding: sum(lits) <= k."""
    n = len(lits)
    if k >= n:
        return
    if k == 0:
        for l in lits:
            cnf.cl.append([-l])
        return
    # s[i][j] = at least j+1 true among lits[0..i], 0 <= j < k
    s = [[cnf.var() for _ in range(k)] for _ in range(n - 1)]
    cnf.cl.append([-lits[0], s[0][0]])
    for j in range(1, k):
        cnf.cl.append([-s[0][j]])
    for i in range(1, n - 1):
        cnf.cl.append([-lits[i], s[i][0]])
        cnf.cl.append([-s[i - 1][0], s[i][0]])
        for j in range(1, k):
            cnf.cl.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
            cnf.cl.append([-s[i - 1][j], s[i][j]])
        cnf.cl.append([-lits[i], -s[i - 1][k - 1]])
    cnf.cl.append([-lits[n - 1], -s[n - 2][k - 1]])

def solve_job(job):
    idx, name, is_b31, lf, rt, hw_cap, seed, tout = job
    cnf, A0, A1, E0, E1 = a25.build_diff_free1617(is_b31, lf, rt)
    # Collect XOR active bits for A16, E16, A17, E17
    xlits = []
    for vec0, vec1 in ((A0[16], A1[16]), (E0[16], E1[16]), (A0[17], A1[17]), (E0[17], E1[17])):
        for b in range(32):
            v = cnf.var()
            # v <-> (vec0[b] != vec1[b])
            a, bbit = vec0[b], vec1[b]
            cnf.cl.extend([[-a, -bbit, -v], [a, bbit, -v], [-a, bbit, v], [a, -bbit, v]])
            xlits.append(v)
    add_at_most_k(cnf, xlits, hw_cap)

    rc, dt, vals = k22.run_cadical_opts(cnf, ["--sat"], seed, tout, f"26b_d_{idx}")
    if rc != 10:
        st = {20: "UNSAT"}.get(rc, "TO")
        return f"  [#{idx:2d}] {name:30s} cap<={hw_cap:2d} | DIFF: {st:5s} in {dt:5.2f}s (cl={len(cnf.cl)})", None

    cA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(10, 22)}
    cA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(10, 22)}
    cE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
    cE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
    lf2 = dict(lf)
    lf2["dA"] = {13: (cA1[13] - cA0[13]) & M, 16: (cA1[16] - cA0[16]) & M}
    lf2["xA"] = {13: cA0[13] ^ cA1[13], 16: cA0[16] ^ cA1[16]}
    lf2["dE"] = {i: (cE1[i] - cE0[i]) & M for i in (13, 14, 15, 16)}
    lf2["xE"] = {i: cE0[i] ^ cE1[i] for i in (13, 14, 15, 16)}
    dA17, xA17 = (cA1[17] - cA0[17]) & M, cA0[17] ^ cA1[17]
    dE17, xE17 = (cE1[17] - cE0[17]) & M, cE0[17] ^ cE1[17]
    hw16 = bin(lf2["xA"][16]).count("1") + bin(lf2["xE"][16]).count("1")
    hw17 = bin(xA17).count("1") + bin(xE17).count("1")
    print(f"  *** [#{idx:2d}] {name} cap<={hw_cap} DIFF_SAT!! in {dt:.2f}s | hw16={hw16} hw17={hw17} -> launching Stage 2 CONCRETE AE! ***", flush=True)

    # Test BOTH (xd) and (d_only on 16+17 -> build_direct_concrete) with 45s timeout!
    import exp_r39_25b_direct_concrete_killshot as b25
    res_msgs = []
    for tag, mode_fn in (
        ("xd16_xd17", lambda: d24.build_b31_from_hit(lf2, rt, dA17, xA17, dE17, xE17, "xd", ())[:5] if is_b31 else g24.build_v3_from_hit(lf2, rt, dA17, xA17, dE17, xE17, "xd", ())),
        ("d16_d17",   lambda: b25.build_direct_concrete(is_b31, lf2, rt, (), (lf2["dA"][16], lf2["dE"][16], dA17, dE17))),
    ):
        cnf2, A0_2, A1_2, E0_2, E1_2 = mode_fn()
        rc2, dt2, vals2 = k22.run_cadical_opts(cnf2, ["--sat"], seed + 900, 45, f"26b_c_{idx}_{tag}")
        st2 = {10: "CONC_SAT!!", 20: "UNSAT"}.get(rc2, "TO")
        res_msgs.append(f"{tag}:{st2}({dt2:.2f}s)")
        if rc2 == 10:
            # Verify full linear W next!
            cnf3, A0_3, A1_3, E0_3, E1_3 = b25.build_direct_concrete(is_b31, lf2, rt, (12, 16, 17) if is_b31 else (11, 12, 16, 17), (lf2["dA"][16], lf2["dE"][16], dA17, dE17))
            rc3, dt3, vals3 = k22.run_cadical_opts(cnf3, ["--sat"], seed + 1900, 60, f"26b_w_{idx}")
            st3 = {10: "FULL_W_SAT!!", 20: "UNSAT"}.get(rc3, "TO")
            return f"  [#{idx:2d}] {name:30s} cap<={hw_cap:2d} | hw={hw16}+{hw17} | {' '.join(res_msgs)} -> {st3}({dt3:.2f}s)", (name, hw16, hw17, lf2, dA17, dE17, vals3)
    return f"  [#{idx:2d}] {name:30s} cap<={hw_cap:2d} | DIFF({dt:.2f}s) hw={hw16}+{hw17} | {' '.join(res_msgs)}", None

def main():
    dirp = os.path.dirname(os.path.abspath(__file__))
    v3_fronts = g24.load_v3_fronts(os.path.join(dirp, "v3_19g_frontiers.txt"))
    v3_19l = g24.load_v3_tails(os.path.join(dirp, "v3_19l_de14zero.txt"))
    b31_fronts = d24.load_fronts(os.path.join(dirp, "b31_24e_frontiers.txt"))
    b31_tails  = d24.load_tails(os.path.join(dirp, "b31_24e_tails.txt"))
    f_b31_p1 = next(f for f in b31_fronts if f["par"] == 1)
    b31_best = sorted(b31_tails[:-1], key=lambda t: -t["smc"])
    b31_w0   = b31_tails[-1]

    TOUT = 90
    jobs = [
        (0, "V3  L0<->19l#15 (+4.72b)", False, v3_fronts[0], v3_19l[14], 24, 101, TOUT),
        (1, "V3  L0<->19l#15 (+4.72b)", False, v3_fronts[0], v3_19l[14], 18, 202, TOUT),
        (2, "V3  L0<->19l#12 (+4.71b)", False, v3_fronts[0], v3_19l[12], 22, 303, TOUT),
        (3, "V3  L0<->19l#12 (+4.71b)", False, v3_fronts[0], v3_19l[12], 16, 404, TOUT),
        (4, "b31 P1<->best#0 (+3.91b)", True,  f_b31_p1,     b31_best[0], 24, 505, TOUT),
        (5, "b31 P1<->best#0 (+3.91b)", True,  f_b31_p1,     b31_best[0], 18, 606, TOUT),
        (6, "b31 P1<->[w0]   (+0.91b)", True,  f_b31_p1,     b31_w0,      22, 707, TOUT),
        (7, "b31 P1<->[w0]   (+0.91b)", True,  f_b31_p1,     b31_w0,      16, 808, TOUT),
    ]
    print(f"=== [26b] SPARSITY-CAPPED DIFF_SAT (hw16+17<=cap) -> CONCRETE AE (tout={TOUT}s) ===", flush=True)
    with ThreadPoolExecutor(max_workers=8) as ex:
        for f in as_completed([ex.submit(solve_job, j) for j in jobs]):
            msg, win = f.result()
            print(msg, flush=True)

if __name__ == "__main__":
    main()
