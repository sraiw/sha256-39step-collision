#!/usr/bin/env python3
"""exp_r39_25b_direct_concrete_killshot.py — DIRECT 100% Concrete AE_14..21 + Full W[11,12,16,17] Killshot!

Uses the `pin(A13, E13, E14, E15), free(A16, E16, A17, E17)` breakthrough from task-7496/7509
DIRECTLY on 100% CONCRETE AE_14..21 (and full linear message schedule W[12,16,17] / W[11,12,16,17]),
plus staged escalation:
  Phase 1: Direct CONCRETE AE_14..21 + W_diff_ONLY (`pin(13..15), free(16,17)`)
  Phase 2: Direct CONCRETE AE_14..21 + FULL W_LIN (`W12+W17` then `W12+W16+W17` or `W11+W12+W16+W17`)
           + 100% FULL-FORWARD SHA-256 verification!
"""
import sys, os, time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13e_v3_linearW_connect_m1max as e13
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20l_b31_2v2_FULL_SFS as l20
import exp_r39_24g_v3_concrete_killshot as g24
import exp_r39_24d_b31_concrete_killshot as d24
import exp_r39_22c_mns_gc_sat as c22
import exp_r39_22e_b31_SPARSE_BREAKTHROUGH as e22
import exp_r39_22k_b31_EXACT_58K_BREAKTHROUGH as k22

M = b13.M
K = b13.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

def build_direct_concrete(is_b31, lf, rt, include_W=(), pin_d1617=None, pin_A13_only=True):
    """
    100% CONCRETE AE_14..21 + r=9..18 with pin(A13, E13, E14, E15), free(A16, E16, A17, E17)!
    If pin_d1617 = (dA16, dE16, dA17, dE17), pins ONLY modular diffs (free XOR/values!) on 16,17.
    """
    cnf = b13.CNF(); A0, A1, E0, E1 = {}, {}, {}, {}
    pin_fn = d24.pin_signed_word if is_b31 else g24.pin_signed_word
    for i in range(10, 22):
        if i in (10, 11, 14, 15, 21):
            A0[i] = cnf.vec(); A1[i] = A0[i]
        elif i == 12:
            A0[i] = cnf.vec()
            if is_b31: A1[i] = A0[i][:31] + [-A0[i][31]]
            else: cnf.eq_bit(A0[i][30], cnf.ZERO); A1[i] = A0[i][:30] + [cnf.ONE, A0[i][31]]
        elif i == 13 and pin_A13_only:
            A0[i], A1[i] = pin_fn(cnf, lf["xA"][13], lf["dA"][13])
        elif i in (18, 19, 20):
            A0[i], A1[i] = pin_fn(cnf, rt["xA"][i], rt["dA"][i])
        elif i in (16, 17) and pin_d1617 is not None:
            dval = pin_d1617[0] if i == 16 else pin_d1617[2]
            A0[i] = cnf.vec(); A1[i] = cnf.add2(A0[i], cnf.const32(dval))
        else:
            A0[i] = cnf.vec(); A1[i] = cnf.vec()

    for i in range(11, 22):
        if i == 11 or (is_b31 and i == 18):
            E0[i] = cnf.vec(); E1[i] = E0[i]
        elif i == 12:
            E0[i] = cnf.vec()
            if is_b31: E1[i] = E0[i][:31] + [-E0[i][31]]
            else: cnf.eq_bit(E0[i][30], cnf.ZERO); E1[i] = E0[i][:30] + [cnf.ONE, E0[i][31]]
        elif i in (13, 14, 15) and pin_A13_only:
            E0[i], E1[i] = pin_fn(cnf, lf["xE"][i], lf["dE"][i])
        elif i in (18, 19, 20, 21):
            E0[i], E1[i] = pin_fn(cnf, rt["xE"][i], rt["dE"][i])
        elif i in (16, 17) and pin_d1617 is not None:
            dval = pin_d1617[1] if i == 16 else pin_d1617[3]
            E0[i] = cnf.vec(); E1[i] = cnf.add2(E0[i], cnf.const32(dval))
        else:
            E0[i] = cnf.vec(); E1[i] = cnf.vec()

    # 100% CONCRETE AE_14..21!!
    for idx in range(14, 22):
        s0_0, s0_1 = e22.fold_S0_pair(cnf, A0[idx-1], A1[idx-1], False)
        mj_0, mj_1 = e22.fold_MAJ_pair(cnf, A0[idx-1], A0[idx-2], A0[idx-3], A1[idx-1], A1[idx-2], A1[idx-3], False)
        t2_0 = cnf.add2(s0_0, mj_0)
        cnf.eq32(cnf.add2(E0[idx], t2_0), cnf.add2(A0[idx-4], A0[idx]))
        t2_1 = t2_0 if (s0_0 == s0_1 and mj_0 == mj_1) else cnf.add2(s0_1, mj_1)
        cnf.eq32(cnf.add2(E1[idx], t2_1), cnf.add2(A1[idx-4], A1[idx]))

    c22.diff_eq(cnf, [(E0[13], E1[13]), e22.fold_S0_pair(cnf, A0[12], A1[12], True),
                      e22.fold_MAJ_pair(cnf, A0[12], A0[11], A0[10], A1[12], A1[11], A1[10], True)], [(A0[13], A1[13])], 0)

    dw11 = lf["dw11"] if is_b31 else b13.dW_mod[11]
    dW = ({9:h20.DW9, 10:h20.DW10, 11:dw11, 12:h20.DW12, 13:0, 14:0, 15:0, 16:h20.DW16, 17:h20.DW17}
          if is_b31 else b13.dW_mod)
    c22.diff_eq(cnf, [(E0[13], E1[13])], [e22.fold_S1_pair(cnf, E0[12], E1[12], True)], dW[9])
    c22.diff_eq(cnf, [(E0[14], E1[14])], [e22.fold_S1_pair(cnf, E0[13], E1[13], True),
                e22.fold_CH_pair(cnf, E0[13], E0[12], E0[11], E1[13], E1[12], E1[11], True)], dW[10])

    W0, W1 = {}, {}
    sp16 = h20.compute_lin_spec(h20.DW16, 0x11002000, s1, (-dw11) & M) if is_b31 else None
    sp12 = h20.compute_lin_spec(h20.DW12, 0x00205000, s0, (-dw11) & M) if is_b31 else None
    for r in range(11, 18):
        i = r + 4
        if r in include_W:
            W0[r] = cnf.vec()
            if is_b31:
                if r == 12: W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x00205000, h20.DW12); h20.apply_lin_w(cnf, W0[r], sp12, "s0")
                elif r == 16: W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x11002000, h20.DW16); h20.apply_lin_w(cnf, W0[r], h20.W16_s0, "s0"); h20.apply_lin_w(cnf, W0[r], sp16, "s1")
                elif r == 17: W1[r] = W0[r][:31] + [-W0[r][31]]; h20.apply_lin_w(cnf, W0[r], h20.W17_s0, "s0"); h20.apply_lin_w(cnf, W0[r], h20.W17_s1, "s1")
            else:
                xw, wm, wv, s0m, s0v, s1m, s1v = e13.W_LIN[r]
                W1[r] = e13.make_xor_twin(cnf, W0[r], xw, b13.dW_mod[r])
                for b in range(32):
                    if (s0m >> b) & 1: e13.add_lin_s0_bit(cnf, W0[r], b, (s0v >> b) & 1)
                    if (s1m >> b) & 1: e13.add_lin_s1_bit(cnf, W0[r], b, (s1v >> b) & 1)
            Kr = cnf.const32(K[r])
            s1_0, s1_1 = e22.fold_S1_pair(cnf, E0[i-1], E1[i-1], False)
            ch_0, ch_1 = e22.fold_CH_pair(cnf, E0[i-1], E0[i-2], E0[i-3], E1[i-1], E1[i-2], E1[i-3], False)
            cnf.eq32(E0[i], cnf.add_many([A0[i-4], E0[i-4], s1_0, ch_0, Kr, W0[r]]))
            cnf.eq32(E1[i], cnf.add_many([A1[i-4], E1[i-4], s1_1, ch_1, Kr, W1[r]]))
        else:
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

def run_job(job):
    idx, name, is_b31, lf, rt, inc_w, opts, seed, tout = job
    cnf, A0, A1, E0, E1 = build_direct_concrete(is_b31, lf, rt, inc_w)
    rc, dt, vals = k22.run_cadical_opts(cnf, opts, seed, tout, f"25b_{idx}")
    st = {10: "*** CONCRETE_SAT!! ***", 20: "UNSAT"}.get(rc, "TO")
    if rc != 10:
        return f"  [#{idx:2d}] {name:38s} W={str(inc_w):14s}: {st:22s} in {dt:6.2f}s (cl={len(cnf.cl)})", None
    cA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(10, 22)}
    cA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(10, 22)}
    cE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
    cE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
    for i in (13, 12, 11):
        cA0[i-4] = (cE0[i] - cA0[i] + S0(cA0[i-1]) + MJ(cA0[i-1], cA0[i-2], cA0[i-3])) & M
        cA1[i-4] = cA0[i-4]
    if is_b31:
        ok, msg, ds0_11, _, _, _, _, cW0, cW1 = d24.verify_and_extract(cnf, A0, A1, E0, E1, vals, lf["dw11"])
        extra = f"verify={ok}({msg}) dW11={lf['dw11']:08x} ds0_11={ds0_11:08x} W16={cW0[16]:08x} W17={cW0[17]:08x}"
    else:
        ok, msg = b13.verify_spine(cA0, cA1, cE0, cE1)
        extra = f"verify={ok}({msg})"
    return (f"  [#{idx:2d}] {name:38s} W={str(inc_w):14s}: {st} in {dt:6.2f}s | {extra}",
            (name, is_b31, rt["smc"], lf.get("dw11", b13.dW_mod[11]), ok, msg, cA0, cA1, cE0, cE1))

def main():
    dirp = os.path.dirname(os.path.abspath(__file__))
    v3_fronts = g24.load_v3_fronts(os.path.join(dirp, "v3_19g_frontiers.txt"))
    v3_19l = g24.load_v3_tails(os.path.join(dirp, "v3_19l_de14zero.txt"))
    v3_top = g24.load_v3_tails(os.path.join(dirp, "v3_top_tails.txt"))
    b31_fronts = d24.load_fronts(os.path.join(dirp, "b31_24e_frontiers.txt"))
    b31_tails  = d24.load_tails(os.path.join(dirp, "b31_24e_tails.txt"))

    f_b31_p1 = next(f for f in b31_fronts if f["par"] == 1)
    f_b31_p0 = next(f for f in b31_fronts if f["par"] == 0)
    b31_best = sorted(b31_tails[:-1], key=lambda t: -t["smc"])
    b31_w0   = b31_tails[-1]

    TOUT = 180
    jobs = [
        (0, "b31 P1<->best#0 (+3.91b) concAE",    True,  f_b31_p1,     b31_best[0], (),               ["--sat"], 101, TOUT),
        (1, "b31 P1<->best#0 (+3.91b) W12,17",    True,  f_b31_p1,     b31_best[0], (12, 17),         ["--sat"], 202, TOUT),
        (2, "b31 P1<->best#0 (+3.91b) FULL_W",    True,  f_b31_p1,     b31_best[0], (12, 16, 17),     ["--sat"], 303, TOUT),
        (3, "b31 P1<->[w0] (+0.91b)   concAE",    True,  f_b31_p1,     b31_w0,      (),               ["--sat"], 404, TOUT),
        (4, "b31 P1<->[w0] (+0.91b)   FULL_W",    True,  f_b31_p1,     b31_w0,      (12, 16, 17),     ["--sat"], 505, TOUT),
        (5, "V3  L0<->19l#12 (+4.71b) concAE",    False, v3_fronts[0], v3_19l[12],  (),               ["--sat"], 606, TOUT),
        (6, "V3  L0<->19l#12 (+4.71b) W11,12,17", False, v3_fronts[0], v3_19l[12],  (11, 12, 17),     ["--sat"], 707, TOUT),
        (7, "V3  L0<->19l#12 (+4.71b) FULL_W",    False, v3_fronts[0], v3_19l[12],  (11, 12, 16, 17), ["--sat"], 808, TOUT),
    ]
    print(f"=== [25b] DIRECT 100% CONCRETE AE_14..21 + FULL W KILLSHOT (free A16,E16,A17,E17, tout={TOUT}s) ===", flush=True)
    t0 = time.time()
    sols = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        for msg, sol in ex.map(run_job, jobs):
            print(msg, flush=True)
            if sol is not None: sols.append(sol)
    print(f"\n[25b] DONE in {time.time()-t0:.2f}s | CONCRETE SOLUTIONS = {len(sols)}!!", flush=True)
    if sols:
        outp = os.path.join(dirp, "r39_25b_CONCRETE_SOLS.txt")
        with open(outp, "w") as f:
            for k, (name, is_b31, smc, dw11, ok, msg, cA0, cA1, cE0, cE1) in enumerate(sols):
                f.write(f"# SOL {k}: {name} | b31={is_b31} | smc={smc:.2f} | dw11={dw11:08x} | verify={ok}({msg})\n")
                f.write("A0 " + " ".join(f"{i}:{cA0[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("A1 " + " ".join(f"{i}:{cA1[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("E0 " + " ".join(f"{i}:{cE0[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("E1 " + " ".join(f"{i}:{cE1[i]:08x}" for i in range(11, 22)) + "\n")
        print(f"SAVED {len(sols)} CONCRETE SOLUTIONS to {outp}!")

if __name__ == "__main__":
    main()
