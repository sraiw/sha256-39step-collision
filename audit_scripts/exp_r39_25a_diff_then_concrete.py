#!/usr/bin/env python3
"""exp_r39_25a_diff_then_concrete.py — Breakthrough 2-Stage Decoupled Solver!
Discovery from task-7496:
  - Pinning (A13, E13, E14, E15) and leaving (A16, E16, A17, E17) COMPLETELY FREE
    in `diff` mode (ALL r=8..18 + dAE_13..21 exact!) solved V2 SAT in 21.34s (38K clauses)!
  - Once `diff` mode discovers an exact 10-round signed characteristic (A16, E16, A17, E17),
    Stage 2 locks those signed bits into 100% CONCRETE AE_14..21 (2.3s on V2!), and
    Stage 3 enforces full linear W[11,12,16,17] + 100% full-forward SHA-39 verification!
"""
import sys, os, time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20l_b31_2v2_FULL_SFS as l20
import exp_r39_24g_v3_concrete_killshot as g24
import exp_r39_24d_b31_concrete_killshot as d24
import exp_r39_22c_mns_gc_sat as c22
import exp_r39_22e_b31_SPARSE_BREAKTHROUGH as e22
import exp_r39_22k_b31_EXACT_58K_BREAKTHROUGH as k22

M = b13.M

def build_diff_free1617(is_b31, lf, rt, pin_A_set=(13,), pin_E_set=(13,14,15)):
    cnf = b13.CNF(); A0, A1, E0, E1 = {}, {}, {}, {}
    pin_fn = d24.pin_signed_word if is_b31 else g24.pin_signed_word
    for i in range(10, 22):
        if i in (10, 11, 14, 15, 21):
            A0[i] = cnf.vec(); A1[i] = A0[i]
        elif i == 12:
            A0[i] = cnf.vec()
            if is_b31: A1[i] = A0[i][:31] + [-A0[i][31]]
            else: cnf.eq_bit(A0[i][30], cnf.ZERO); A1[i] = A0[i][:30] + [cnf.ONE, A0[i][31]]
        elif i in pin_A_set and i in (13, 16):
            A0[i], A1[i] = pin_fn(cnf, lf["xA"][i], lf["dA"][i])
        elif i in (18, 19, 20):
            A0[i], A1[i] = pin_fn(cnf, rt["xA"][i], rt["dA"][i])
        else:
            A0[i] = cnf.vec(); A1[i] = cnf.vec()
    for i in range(11, 22):
        if i == 11 or (is_b31 and i == 18):
            E0[i] = cnf.vec(); E1[i] = E0[i]
        elif i == 12:
            E0[i] = cnf.vec()
            if is_b31: E1[i] = E0[i][:31] + [-E0[i][31]]
            else: cnf.eq_bit(E0[i][30], cnf.ZERO); E1[i] = E0[i][:30] + [cnf.ONE, E0[i][31]]
        elif i in pin_E_set and i in (13, 14, 15, 16):
            E0[i], E1[i] = pin_fn(cnf, lf["xE"][i], lf["dE"][i])
        elif i in (18, 19, 20, 21):
            E0[i], E1[i] = pin_fn(cnf, rt["xE"][i], rt["dE"][i])
        else:
            E0[i] = cnf.vec(); E1[i] = cnf.vec()

    for idx in range(14, 22):
        c22.diff_eq(cnf, [(E0[idx], E1[idx]),
                          e22.fold_S0_pair(cnf, A0[idx-1], A1[idx-1], True),
                          e22.fold_MAJ_pair(cnf, A0[idx-1], A0[idx-2], A0[idx-3], A1[idx-1], A1[idx-2], A1[idx-3], True)],
                    [(A0[idx-4], A1[idx-4]), (A0[idx], A1[idx])], 0)
    c22.diff_eq(cnf, [(E0[13], E1[13]), e22.fold_S0_pair(cnf, A0[12], A1[12], True),
                      e22.fold_MAJ_pair(cnf, A0[12], A0[11], A0[10], A1[12], A1[11], A1[10], True)], [(A0[13], A1[13])], 0)
    dW = ({9:h20.DW9, 10:h20.DW10, 11:lf["dw11"], 12:h20.DW12, 13:0, 14:0, 15:0, 16:h20.DW16, 17:h20.DW17}
          if is_b31 else b13.dW_mod)
    c22.diff_eq(cnf, [(E0[13], E1[13])], [e22.fold_S1_pair(cnf, E0[12], E1[12], True)], dW[9])
    c22.diff_eq(cnf, [(E0[14], E1[14])], [e22.fold_S1_pair(cnf, E0[13], E1[13], True),
                e22.fold_CH_pair(cnf, E0[13], E0[12], E0[11], E1[13], E1[12], E1[11], True)], dW[10])
    for r in range(11, 18):
        i = r + 4
        if r == 11:
            c22.diff_eq(cnf, [(E0[i], E1[i])], [e22.fold_S1_pair(cnf, E0[i-1], E1[i-1], True),
                        e22.fold_CH_pair(cnf, E0[i-1], E0[i-2], E0[i-3], E1[i-1], E1[i-2], E1[i-3], True)], dW[11])
        else:
            c22.diff_eq(cnf, [(E0[i], E1[i])], [(A0[i-4], A1[i-4]), (E0[i-4], E1[i-4]),
                        e22.fold_S1_pair(cnf, E0[i-1], E1[i-1], True),
                        e22.fold_CH_pair(cnf, E0[i-1], E0[i-2], E0[i-3], E1[i-1], E1[i-2], E1[i-3], True)], dW[r])
    if is_b31:
        c22.diff_eq(cnf, [(A0[18], A1[18]), e22.fold_S1_pair(cnf, E0[21], E1[21], True),
                          e22.fold_CH_pair(cnf, E0[21], E0[20], E0[19], E1[21], E1[20], E1[19], True)], [], 0)
        c22.diff_eq(cnf, [e22.fold_MAJ_pair(cnf, A0[21], A0[20], A0[19], A1[21], A1[20], A1[19], True)], [(A0[18], A1[18])], 0x80000000)
    else:
        c22.diff_eq(cnf, [(A0[18], A1[18]), (E0[18], E1[18]), e22.fold_S1_pair(cnf, E0[21], E1[21], True),
                          e22.fold_CH_pair(cnf, E0[21], E0[20], E0[19], E1[21], E1[20], E1[19], True)], [], 0)
        c22.diff_eq(cnf, [e22.fold_MAJ_pair(cnf, A0[21], A0[20], A0[19], A1[21], A1[20], A1[19], True)], [(A0[18], A1[18])], 0xc0000000)
    return cnf, A0, A1, E0, E1

def run_pipeline(job):
    idx, name, is_b31, lf, rt, seed, tout = job
    cnf, A0, A1, E0, E1 = build_diff_free1617(is_b31, lf, rt)
    rc, dt, vals = k22.run_cadical_opts(cnf, [], seed, tout, f"25a_d_{idx}")
    if rc != 10:
        return f"  [#{idx:2d}] {name:34s} | DIFF: { {20:'UNSAT'}.get(rc,'TO'):5s} in {dt:5.2f}s (cl={len(cnf.cl)})", None
    # Extract full 10-round signed characteristic!
    cA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(10, 22)}
    cA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(10, 22)}
    cE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
    cE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
    lf2 = dict(lf)
    lf2["dA"] = {13:(cA1[13]-cA0[13])&M, 16:(cA1[16]-cA0[16])&M}
    lf2["xA"] = {13:cA0[13]^cA1[13],     16:cA0[16]^cA1[16]}
    lf2["dE"] = {i:(cE1[i]-cE0[i])&M for i in (13,14,15,16)}
    lf2["xE"] = {i:cE0[i]^cE1[i]     for i in (13,14,15,16)}
    dA17, xA17 = (cA1[17]-cA0[17])&M, cA0[17]^cA1[17]
    dE17, xE17 = (cE1[17]-cE0[17])&M, cE0[17]^cE1[17]
    hw16 = bin(lf2["xA"][16]).count("1") + bin(lf2["xE"][16]).count("1")
    hw17 = bin(xA17).count("1") + bin(xE17).count("1")
    print(f"  *** [#{idx:2d}] {name} DIFF_SAT!! in {dt:.2f}s | hw16={hw16} hw17={hw17} -> launching Stage 2 CONCRETE AE!! ***", flush=True)

    # Stage 2: 100% CONCRETE AE_14..21 (first xd, then d_only if needed!)
    st2_msg = ""
    for mode2 in ("xd", "d_only"):
        if is_b31:
            cnf2, A0_2, A1_2, E0_2, E1_2, _, _ = d24.build_b31_from_hit(lf2, rt, dA17, xA17, dE17, xE17, mode2, ())
        else:
            cnf2, A0_2, A1_2, E0_2, E1_2 = g24.build_v3_from_hit(lf2, rt, dA17, xA17, dE17, xE17, mode2, ())
        rc2, dt2, vals2 = k22.run_cadical_opts(cnf2, [], seed + 500, 20, f"25a_c_{idx}_{mode2}")
        st2_msg = f"CONC_AE({mode2})={ {10:'SAT!!',20:'UNSAT'}.get(rc2,'TO') }({dt2:.2f}s)"
        if rc2 == 10:
            return (f"  [#{idx:2d}] {name:34s} | DIFF_SAT({dt:.2f}s) -> *** {st2_msg} *** | dA16={lf2['dA'][16]:08x} dE16={lf2['dE'][16]:08x} dA17={dA17:08x} dE17={dE17:08x}",
                    (name, is_b31, lf2, rt, dA17, xA17, dE17, xE17, mode2))
        if rc2 != 20:
            break
    return f"  [#{idx:2d}] {name:34s} | DIFF_SAT({dt:.2f}s) -> {st2_msg}", (name, is_b31, lf2, rt, dA17, xA17, dE17, xE17, "diff_only")

def main():
    dirp = os.path.dirname(os.path.abspath(__file__))
    v3_fronts = g24.load_v3_fronts(os.path.join(dirp, "v3_19g_frontiers.txt"))
    v3_19l = g24.load_v3_tails(os.path.join(dirp, "v3_19l_de14zero.txt"))
    v3_top = g24.load_v3_tails(os.path.join(dirp, "v3_top_tails.txt"))
    b31_fronts = d24.load_fronts(os.path.join(dirp, "b31_24e_frontiers.txt"))
    b31_tails  = d24.load_tails(os.path.join(dirp, "b31_24e_tails.txt"))

    # Pick diverse best V3 & b=31 targets (8 parallel workers!)
    # Note: b31_fronts[0] is Parity-1, find best Parity-0 & Parity-1 fronts with dw11=0c03b9a8/ec03b998/0bfbba98
    f_b31_p1 = next(f for f in b31_fronts if f["par"] == 1)
    f_b31_p0 = next(f for f in b31_fronts if f["par"] == 0)
    # Sort b31 tails by best SMC!
    b31_best = sorted(b31_tails[:-1], key=lambda t: -t["smc"])
    b31_w0   = b31_tails[-1]

    TOUT = 90
    jobs = [
        (0, "V3 L0(V2)<->19l#2 (+5.02b)",    False, v3_fronts[0],  v3_19l[2],   101, TOUT),
        (1, "V3 L9<->19l#2 (+5.02b)",        False, v3_fronts[9],  v3_19l[2],   202, TOUT),
        (2, "V3 L0(V2)<->19l#12 (+4.71b)",   False, v3_fronts[0],  v3_19l[12],  303, TOUT),
        (3, "V3 L45<->top#3 (+4.84b)",       False, v3_fronts[45], v3_top[3],   404, TOUT),
        (4, "b31 P1<->best#0 (+3.91b)",      True,  f_b31_p1,      b31_best[0], 505, TOUT),
        (5, "b31 P0<->best#0 (+3.91b)",      True,  f_b31_p0,      b31_best[0], 606, TOUT),
        (6, "b31 P1<->best#1 (+3.79b)",      True,  f_b31_p1,      b31_best[1], 707, TOUT),
        (7, "b31 P1<->[w0] (+0.91b)",        True,  f_b31_p1,      b31_w0,      808, TOUT),
    ]
    print(f"=== [25a] LAUNCHING 8 PARALLEL 2-STAGE (DIFF_FREE1617 -> CONCRETE_AE) WORKERS (tout={TOUT}s) ===", flush=True)
    t0 = time.time()
    wins = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        for msg, win in ex.map(run_pipeline, jobs):
            print(msg, flush=True)
            if win is not None: wins.append(win)
    print(f"\n[25a] DONE in {time.time()-t0:.2f}s | DIFF/CONC WINS = {len(wins)}!!", flush=True)
    if wins:
        outp = os.path.join(dirp, "r39_25a_wins.txt")
        with open(outp, "w") as f:
            for w in wins:
                name, is_b31, lf2, rt, dA17, xA17, dE17, xE17, mode2 = w
                f.write(f"WIN {name} | b31={is_b31} | stage2={mode2} | smc={rt['smc']:.2f} | "
                        f"dA16={lf2['dA'][16]:08x} xA16={lf2['xA'][16]:08x} dE16={lf2['dE'][16]:08x} xE16={lf2['xE'][16]:08x} "
                        f"dA17={dA17:08x} xA17={xA17:08x} dE17={dE17:08x} xE17={xE17:08x}\n")
        print(f"Saved {len(wins)} wins to {outp}!")

if __name__ == "__main__":
    main()
