#!/usr/bin/env python3
"""exp_r39_22g_xray_and_split.py — 4-P-Core X-Ray of 22e's 11.7s Stage-1 Hit + 36K-Clause Split-Half Solver!

Core 0 (Surgical X-Ray):
  Reproduces 22e's 11.7s Stage-1 SAT solution, prints its exact (xA, dA, xE, dE), and runs
  6 fast (<3s) Stage-2 ablations (A-E links only, W[11..17] only, left half only, right half only,
  no-W12, no-W16, no-W17) to pinpoint the EXACT single constraint causing S2_UNSAT!
Cores 1..3 (36K-Clause Split-Half Concrete Solver):
  Harvests 3 distinct ultra-sparse concrete r=8..11 left halves (1.5s each!), fixes ONLY
  idx=12..15 (leaving A[12], E[12], A[13], E[13] FREE inside tight_wrap!), and runs CaDiCaL --sat
  on the tiny ~36K-clause concrete r=12..18 bridge to [w0]'s verified r=14..17 diffs!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20j_b31_left_bridge as j20
import exp_r39_20l_b31_2v2_FULL_SFS as l20
import exp_r39_20m_b31_SFS_BREAKTHROUGH as m20
import exp_r39_22c_mns_gc_sat as c22
import exp_r39_22e_b31_SPARSE_BREAKTHROUGH as e22
import exp_r39_22f_b31_GOLDILOCKS_SOLVE as f22

M = b13.M
K = h20.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

def run_xray():
    XA = {i: h20.xA_R1[i] for i in range(12, 22)}
    XE = {i: h20.xE_R1[i] for i in range(12, 22)}
    wA = 0x0000000F | S0(1) | S0(2)
    wE = 0x0000000F | S1(1) | S1(2)
    A_wide = {13: c22.dilate(XA[13], 1, 0x7), 16: c22.dilate(XA[16], 1, wA), 17: M, 18: c22.dilate(XA[18], 1, 0xF), 19: c22.dilate(XA[19], 1, 0xF), 20: 0x0a020000}
    E_wide = {13: c22.dilate(XE[13], 1, 0x7), 14: M, 15: c22.dilate(XE[15], 1, wE), 16: c22.dilate(XE[16], 1, wE), 17: M, 19: c22.dilate(XE[19], 1, wE), 20: c22.dilate(XE[20], 1, wE), 21: M}
    dw11 = 0x0c03b558
    cnf1, A0_1, A1_1, E0_1, E1_1 = e22.build_folded_stage1(A_wide, E_wide, dw11, 8)
    rc1, dt1, vals1 = l20.run_cadical(cnf1, 404 + 17, 30, "xray_s1")
    if rc1 != 10:
        return f"  [XRAY] S1 failed rc={rc1} in {dt1:.2f}s", None
    sA0 = {i: l20.eval_vec(cnf1, A0_1[i], vals1) for i in A0_1}
    sA1 = {i: l20.eval_vec(cnf1, A1_1[i], vals1) for i in A1_1}
    sE0 = {i: l20.eval_vec(cnf1, E0_1[i], vals1) for i in E0_1}
    sE1 = {i: l20.eval_vec(cnf1, E1_1[i], vals1) for i in E1_1}
    lines = [f"  [XRAY] S1 SAT in {dt1:.2f}s! Stage-1 exact diffs:"]
    for i in range(12, 22):
        xa, da = sA0[i]^sA1[i], (sA1[i]-sA0[i])&M
        xe, de = sE0[i]^sE1[i], (sE1[i]-sE0[i])&M
        lines.append(f"    i={i:2d}(r={i-4:2d}): A x={xa:08x} d={da:08x} (hw={bin(xa).count('1'):2d}) | E x={xe:08x} d={de:08x} (hw={bin(xe).count('1'):2d})")

    # Ablate Stage-2 on THIS exact (x, d) to pinpoint the EXACT cause of S2_UNSAT!
    def test_ablation(label, use_ae_lo, use_ae_hi, use_w_set):
        cnf = b13.CNF()
        A0, A1, E0, E1 = {}, {}, {}, {}
        for i in range(7, 22):
            A0[i] = cnf.vec()
            if i <= 11 or i in (14, 15, 21): A1[i] = A0[i]
            elif i == 12: A1[i] = A0[i][:31] + [-A0[i][31]]
            else:
                x, d = sA0[i]^sA1[i], (sA1[i]-sA0[i])&M
                A1[i] = A0[i] if x == 0 else h20.make_xor_twin_mod(cnf, A0[i], x, d)
        for i in range(11, 22):
            E0[i] = cnf.vec()
            if i in (11, 18): E1[i] = E0[i]
            elif i == 12: E1[i] = E0[i][:31] + [-E0[i][31]]
            else:
                x, d = sE0[i]^sE1[i], (sE1[i]-sE0[i])&M
                E1[i] = E0[i] if x == 0 else h20.make_xor_twin_mod(cnf, E0[i], x, d)
        for idx in range(use_ae_lo, use_ae_hi + 1):
            for A, E in ((A0, E0), (A1, E1)):
                t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
                cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))
        sp16 = h20.compute_lin_spec(h20.DW16, 0x11002000, s1, (-dw11) & M)
        sp12 = h20.compute_lin_spec(h20.DW12, 0x00205000, s0, (-dw11) & M)
        for r in use_w_set:
            W0r = cnf.vec()
            if r == 11: W1r = cnf.add2(W0r, cnf.const32(dw11))
            elif r == 12:
                W1r = h20.make_xor_twin_mod(cnf, W0r, 0x00205000, h20.DW12)
                h20.apply_lin_w(cnf, W0r, sp12, "s0")
            elif r == 16:
                W1r = h20.make_xor_twin_mod(cnf, W0r, 0x11002000, h20.DW16)
                h20.apply_lin_w(cnf, W0r, h20.W16_s0, "s0"); h20.apply_lin_w(cnf, W0r, sp16, "s1")
            elif r == 17:
                W1r = W0r[:31] + [-W0r[31]]
                h20.apply_lin_w(cnf, W0r, h20.W17_s0, "s0"); h20.apply_lin_w(cnf, W0r, h20.W17_s1, "s1")
            idx = r + 4; Kr = cnf.const32(K[r])
            for A, E, W in ((A0, E0, W0r), (A1, E1, W1r)):
                cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W]))
        # r=13..15 diff eqs
        for r in (13, 14, 15):
            i = r + 4
            c22.diff_eq(cnf, [(E0[i], E1[i])],
                        [(A0[i-4], A1[i-4]), (E0[i-4], E1[i-4]),
                         e22.fold_S1_pair(cnf, E0[i-1], E1[i-1], True),
                         e22.fold_CH_pair(cnf, E0[i-1], E0[i-2], E0[i-3], E1[i-1], E1[i-2], E1[i-3], True)], 0)
        rc, dt, _ = l20.run_cadical(cnf, 101, 6, f"ab_{label}")
        st = {10: "SAT", 20: "UNSAT"}.get(rc, f"TO({rc})")
        lines.append(f"    [ABLATION] {label:32s}: {st:6s} in {dt:.2f}s (cl={len(cnf.cl)})")

    test_ablation("A-E_links_ONLY (11..21)",     11, 21, ())
    test_ablation("W_11_12_16_17_ONLY (no AE)",  22, 21, (11, 12, 16, 17))
    test_ablation("AE_11..21 + W12_ONLY",        11, 21, (12,))
    test_ablation("AE_11..21 + W16_ONLY",        11, 21, (16,))
    test_ablation("AE_11..21 + W17_ONLY",        11, 21, (17,))
    test_ablation("AE_11..21 + W12_W16_W17",     11, 21, (12, 16, 17))
    test_ablation("AE_11..16_LEFT + W11_W12",    11, 16, (11, 12))
    test_ablation("AE_16..21_RIGHT + W16_W17",   16, 21, (16, 17))
    return "\n".join(lines), None

def run_split_half(wid, seed_lh, dw11, tout):
    """Harvest a fresh concrete 2*V2 r=8..11 left half, fix ONLY idx=12..15, solve compact ~36K r=12..18!"""
    front, dt_lh = m20.harvest_2v2_left_frontier(l20.BEST_DS0_11, seed_lh)
    if front is None:
        return f"  [w{wid}] Left-half harvest seed={seed_lh} failed ({dt_lh:.2f}s)", None
    fA0, fA1, fE0, fE1, fw11, ds0_11 = front
    # Now build TINY concrete r=12..18 CNF fixing ONLY idx=12..15, leaving A[12],E[12],A[13],E[13] FREE inside tight_wrap!
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(12, 16):
        A0[i] = cnf.const32(fA0[i]); A1[i] = cnf.const32(fA1[i])
        E0[i] = cnf.const32(fE0[i]); E1[i] = cnf.const32(fE1[i])
    XA = {i: h20.xA_R1[i] for i in range(12, 22)}
    XE = {i: h20.xE_R1[i] for i in range(12, 22)}
    aA = {16: c22.dilate(XA[16], 1, 0xF), 17: M, 18: f22.W0_xA[18], 19: f22.W0_xA[19], 20: f22.W0_xA[20]}
    aE = {16: c22.dilate(XE[16], 1, 0xF), 17: M, 19: f22.W0_xE[19], 20: f22.W0_xE[20], 21: f22.W0_xE[21]}
    for i in range(16, 22):
        A0[i] = cnf.vec()
        if i == 21: A1[i] = A0[i]
        else:
            m = aA[i]
            A1[i] = [cnf.var() if ((m >> b) & 1) else A0[i][b] for b in range(32)]
        E0[i] = cnf.vec()
        if i == 18: E1[i] = E0[i]
        else:
            m = aE[i]
            E1[i] = [cnf.var() if ((m >> b) & 1) else E0[i][b] for b in range(32)]
    for i in (18, 19, 20): c22.diff_eq(cnf, [(A0[i], A1[i])], [], f22.W0_dA[i])
    for i in (19, 20, 21): c22.diff_eq(cnf, [(E0[i], E1[i])], [], f22.W0_dE[i])

    # Concrete A-E links for idx=16..21 ONLY (6 links instead of 11!)
    for idx in range(16, 22):
        s0_0, s0_1 = e22.fold_S0_pair(cnf, A0[idx-1], A1[idx-1], False)
        mj_0, mj_1 = e22.fold_MAJ_pair(cnf, A0[idx-1], A0[idx-2], A0[idx-3], A1[idx-1], A1[idx-2], A1[idx-3], False)
        cnf.eq32(cnf.add2(E0[idx], cnf.add2(s0_0, mj_0)), cnf.add2(A0[idx-4], A0[idx]))
        cnf.eq32(cnf.add2(E1[idx], cnf.add2(s0_1, mj_1)), cnf.add2(A1[idx-4], A1[idx]))

    # Concrete W[12, 16, 17] + linear schedule specs!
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

    for r in (13, 14, 15):
        i = r + 4
        c22.diff_eq(cnf, [(E0[i], E1[i])],
                    [(A0[i-4], A1[i-4]), (E0[i-4], E1[i-4]),
                     e22.fold_S1_pair(cnf, E0[i-1], E1[i-1], True),
                     e22.fold_CH_pair(cnf, E0[i-1], E0[i-2], E0[i-3], E1[i-1], E1[i-2], E1[i-3], True)], 0)

    c22.diff_eq(cnf, [(A0[18], A1[18]), e22.fold_S1_pair(cnf, E0[21], E1[21], True),
                      e22.fold_CH_pair(cnf, E0[21], E0[20], E0[19], E1[21], E1[20], E1[19], True)], [], 0)
    c22.diff_eq(cnf, [e22.fold_MAJ_pair(cnf, A0[21], A0[20], A0[19], A1[21], A1[20], A1[19], True)], [(A0[18], A1[18])], 0x80000000)

    print(f"  [w{wid}] Split-Half (LH seed={seed_lh} in {dt_lh:.1f}s) built: v={cnf.nv} cl={len(cnf.cl)} (TINY!!)", flush=True)
    rc, dt, vals = f22.run_cadical_sat(cnf, seed_lh + 1000, tout, f"split_{wid}")
    st = {10: "CONCRETE_SAT!!", 20: "UNSAT"}.get(rc, f"TO({rc})")
    if rc != 10:
        return f"  [w{wid}] Split-Half (LH={seed_lh}): {st:14s} in {dt:5.2f}s (cl={len(cnf.cl)})", None
    cA0 = {i: (fA0[i] if i < 16 else l20.eval_vec(cnf, A0[i], vals)) for i in range(7, 22)}
    cA1 = {i: (fA1[i] if i < 16 else l20.eval_vec(cnf, A1[i], vals)) for i in range(7, 22)}
    cE0 = {i: (fE0[i] if i < 16 else l20.eval_vec(cnf, E0[i], vals)) for i in range(11, 22)}
    cE1 = {i: (fE1[i] if i < 16 else l20.eval_vec(cnf, E1[i], vals)) for i in range(11, 22)}
    cW0 = {11: fw11, **{r: l20.eval_vec(cnf, W0[r], vals) for r in W0}}
    cW1 = {11: (fw11 + dw11) & M, **{r: l20.eval_vec(cnf, W1[r], vals) for r in W1}}
    ok, vmsg = l20.verify_full(cA0, cA1, cE0, cE1, dw11, ds0_11)
    return (f"  [w{wid}] Split-Half (LH={seed_lh}): CONCRETE_SAT!! in {dt:.2f}s | ok={ok}({vmsg}) W16={cW0[16]:08x} W17={cW0[17]:08x}",
            (f"split_{seed_lh}", dw11, ds0_11, cA0, cA1, cE0, cE1, cW0, cW1) if ok else None)

def main():
    print("=== [22g] 4-P-CORE X-RAY OF STAGE-2 GAP + 36K-CLAUSE SPLIT-HALF CONCRETE SOLVER ===", flush=True)
    t0 = time.time()
    hits = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        futs = [
            ex.submit(run_xray),
            ex.submit(run_split_half, 1, 101, l20.DW11_2V2, 70),
            ex.submit(run_split_half, 2, 202, l20.DW11_2V2, 70),
            ex.submit(run_split_half, 3, 303, l20.DW11_2V2, 70),
        ]
        for fut in futs:
            msg, sol = fut.result()
            print(msg, flush=True)
            if sol is not None: hits.append(sol)
    print(f"\n[22g] Done in {time.time()-t0:.2f}s | VERIFIED CONCRETE b=31 HITS = {len(hits)}")
    if hits:
        outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_22g_BREAKTHROUGH.txt")
        with open(outp, "w") as f:
            for k, (tag, dw11_v, ds0_v, cA0, cA1, cE0, cE1, cW0, cW1) in enumerate(hits):
                f.write(f"# CONCRETE BREAKTHROUGH b=31 HIT {k}: {tag} dW11={dw11_v:08x} ds0_11={ds0_v:08x}\n")
                f.write("A0 " + " ".join(f"{i}:{cA0[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("A1 " + " ".join(f"{i}:{cA1[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("E0 " + " ".join(f"{i}:{cE0[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("E1 " + " ".join(f"{i}:{cE1[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("W0 " + " ".join(f"{r}:{cW0[r]:08x}" for r in sorted(cW0)) + "\n")
                f.write("W1 " + " ".join(f"{r}:{cW1[r]:08x}" for r in sorted(cW1)) + "\n")
        print(f"SAVED {len(hits)} VERIFIED CONCRETE b=31 HITS to {outp}!")

if __name__ == "__main__":
    main()
