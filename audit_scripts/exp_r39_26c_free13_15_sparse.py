#!/usr/bin/env python3
"""exp_r39_26c_free13_15_sparse.py — Test freeing (A13, E13..15) OR relaxed caps (28..40) on b31 & V3!

Since task-8382 proved DIFF_SAT UNSAT up to hw(x16,x17) <= 22..24 when (A13, E13..15) are pinned,
test whether freeing r=10..12 intermediate states (A13, E13..15 free; only r=8..9 dW + r=18..21 tail fixed)
unlocks sparse (A16,E16,A17,E17) <= 18..24 AND whether higher caps (28..40) with pin13..15 pass Stage 2 concrete AE!
"""
import sys, os, time
from concurrent.futures import ThreadPoolExecutor, as_completed

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_20l_b31_2v2_FULL_SFS as l20
import exp_r39_24g_v3_concrete_killshot as g24
import exp_r39_24d_b31_concrete_killshot as d24
import exp_r39_22k_b31_EXACT_58K_BREAKTHROUGH as k22
import exp_r39_25a_diff_then_concrete as a25
import exp_r39_26b_sparse_diff_conc as b26

M = b13.M

def run_job(job):
    idx, name, is_b31, lf, rt, pin1315, hw_cap, seed, tout = job
    pa = (13,) if pin1315 else ()
    pe = (13, 14, 15) if pin1315 else ()
    cnf, A0, A1, E0, E1 = a25.build_diff_free1617(is_b31, lf, rt, pin_A_set=pa, pin_E_set=pe)
    xlits = []
    for vec0, vec1 in ((A0[16], A1[16]), (E0[16], E1[16]), (A0[17], A1[17]), (E0[17], E1[17])):
        for b in range(32):
            v = cnf.var()
            a, bbit = vec0[b], vec1[b]
            cnf.cl.extend([[-a, -bbit, -v], [a, bbit, -v], [-a, bbit, v], [a, -bbit, v]])
            xlits.append(v)
    b26.add_at_most_k(cnf, xlits, hw_cap)

    rc, dt, vals = k22.run_cadical_opts(cnf, ["--sat"], seed, tout, f"26c_d_{idx}")
    if rc != 10:
        st = {20: "UNSAT"}.get(rc, "TO")
        return f"  [#{idx:2d}] {name:26s} p={int(pin1315)} cap<={hw_cap:2d} | DIFF: {st:5s} in {dt:5.2f}s", None

    cA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(10, 22)}
    cA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(10, 22)}
    cE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
    cE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
    lf2 = dict(lf)
    lf2["dA"] = {i: (cA1[i] - cA0[i]) & M for i in (13, 16)}
    lf2["xA"] = {i: cA0[i] ^ cA1[i] for i in (13, 16)}
    lf2["dE"] = {i: (cE1[i] - cE0[i]) & M for i in (13, 14, 15, 16)}
    lf2["xE"] = {i: cE0[i] ^ cE1[i] for i in (13, 14, 15, 16)}
    dA17, xA17 = (cA1[17] - cA0[17]) & M, cA0[17] ^ cA1[17]
    dE17, xE17 = (cE1[17] - cE0[17]) & M, cE0[17] ^ cE1[17]
    hw16 = bin(lf2["xA"][16]).count("1") + bin(lf2["xE"][16]).count("1")
    hw17 = bin(xA17).count("1") + bin(xE17).count("1")
    hw1315 = sum(bin(lf2["xE"][i]).count("1") for i in (13, 14, 15)) + bin(lf2["xA"][13]).count("1")
    print(f"  *** [#{idx:2d}] {name} p={int(pin1315)} cap<={hw_cap} DIFF_SAT! in {dt:.2f}s | hw13_15={hw1315} hw16+17={hw16}+{hw17} -> CONC AE ***", flush=True)

    import exp_r39_25b_direct_concrete_killshot as b25
    cnf2, A0_2, A1_2, E0_2, E1_2 = (
        d24.build_b31_from_hit(lf2, rt, dA17, xA17, dE17, xE17, "xd", ())[:5] if is_b31
        else g24.build_v3_from_hit(lf2, rt, dA17, xA17, dE17, xE17, "xd", ())
    )
    rc2, dt2, vals2 = k22.run_cadical_opts(cnf2, ["--sat"], seed + 700, 45, f"26c_c_{idx}")
    st2 = {10: "CONC_SAT!!", 20: "UNSAT"}.get(rc2, "TO")
    if rc2 != 10:
        cnf3, *_ = b25.build_direct_concrete(is_b31, lf2, rt, (), (lf2["dA"][16], lf2["dE"][16], dA17, dE17), pin_A13_only=pin1315)
        rc3, dt3, _ = k22.run_cadical_opts(cnf3, ["--sat"], seed + 800, 45, f"26c_d_{idx}")
        st3 = {10: "CONC_SAT!!", 20: "UNSAT"}.get(rc3, "TO")
        return f"  [#{idx:2d}] {name:26s} p={int(pin1315)} cap<={hw_cap:2d} | DIFF({dt:.2f}s) hw13_15={hw1315} hw={hw16}+{hw17} | xd:{st2}({dt2:.1f}s) d16_17:{st3}({dt3:.1f}s)", None

    # Full linear W check!
    inc_w = (12, 16, 17) if is_b31 else (11, 12, 16, 17)
    cnf4, A0_4, A1_4, E0_4, E1_4 = b25.build_direct_concrete(is_b31, lf2, rt, inc_w, (lf2["dA"][16], lf2["dE"][16], dA17, dE17), pin_A13_only=pin1315)
    rc4, dt4, vals4 = k22.run_cadical_opts(cnf4, ["--sat"], seed + 900, 90, f"26c_w_{idx}")
    st4 = {10: "FULL_W_SAT!!", 20: "UNSAT"}.get(rc4, "TO")
    return f"  [#{idx:2d}] {name:26s} p={int(pin1315)} cap<={hw_cap:2d} | xd:{st2}({dt2:.2f}s) -> {st4}({dt4:.2f}s)", (name, hw16, hw17, lf2, vals4)

def main():
    dirp = os.path.dirname(os.path.abspath(__file__))
    v3_fronts = g24.load_v3_fronts(os.path.join(dirp, "v3_19g_frontiers.txt"))
    v3_19l = g24.load_v3_tails(os.path.join(dirp, "v3_19l_de14zero.txt"))
    b31_fronts = d24.load_fronts(os.path.join(dirp, "b31_24e_frontiers.txt"))
    b31_tails  = d24.load_tails(os.path.join(dirp, "b31_24e_tails.txt"))
    f_b31_p1 = next(f for f in b31_fronts if f["par"] == 1)
    b31_best = sorted(b31_tails[:-1], key=lambda t: -t["smc"])

    TOUT = 90
    jobs = [
        (0, "V3  L0<->19l#15 (+4.72b)", False, v3_fronts[0], v3_19l[14], False, 18, 101, TOUT),
        (1, "V3  L0<->19l#15 (+4.72b)", False, v3_fronts[0], v3_19l[14], False, 24, 202, TOUT),
        (2, "V3  L0<->19l#15 (+4.72b)", False, v3_fronts[0], v3_19l[14], True,  32, 303, TOUT),
        (3, "V3  L0<->19l#15 (+4.72b)", False, v3_fronts[0], v3_19l[14], True,  40, 404, TOUT),
        (4, "b31 P1<->best#0 (+3.91b)", True,  f_b31_p1,     b31_best[0], False, 18, 505, TOUT),
        (5, "b31 P1<->best#0 (+3.91b)", True,  f_b31_p1,     b31_best[0], False, 24, 606, TOUT),
        (6, "b31 P1<->best#0 (+3.91b)", True,  f_b31_p1,     b31_best[0], True,  32, 707, TOUT),
        (7, "b31 P1<->best#0 (+3.91b)", True,  f_b31_p1,     b31_best[0], True,  40, 808, TOUT),
    ]
    print(f"=== [26c] FREE-(13..15) SPARSE & RELAXED-CAP DIFF -> CONCRETE AE (tout={TOUT}s) ===", flush=True)
    with ThreadPoolExecutor(max_workers=8) as ex:
        for f in as_completed([ex.submit(run_job, j) for j in jobs]):
            msg, _ = f.result()
            print(msg, flush=True)

if __name__ == "__main__":
    main()
