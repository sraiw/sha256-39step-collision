#!/usr/bin/env python3
"""exp_r39_22o_EXACT_E13_A13_KILLSHOT.py — Fixed V2 Calibration + Exact Zero-Wrap rotl1(V2) Killshot!

Huge Structural Discovery:
  Inspecting V2's middle words A[13..17], E[13..17]:
    - E[13], A[13], E[15], A[16], E[16], A[17], E[17] ALL have bit31 == 0 (ZERO wraparound)!
    - ONLY E[14] (r=10, the EXACT round where 22n's S3 stalled!) and E[21] (r=17) had bit31 == 1!
    - Furthermore, dE[13] = DW9 + dS1(2^31) has ONLY 8 possible values, and exact 2*V2
      (xE13=0x11702040, dE13=0xf0f01fc0, hw=7) is ONE of those 8 exact values!

4-P-Core Launch (tout=75s):
  - w0: Fixed V2 (b=30, r18=0xc0000000, A0[12][30]=E0[12][30]=0) calibration on BOTH free-mid
        AND exact-(E13,A13)-pinned 22k!
  - w1: FULL r=8..18 b=31 with EXACT zero-wrap rotl1(V2) on (E13, A13, E15, A16, E16) +
        FREE (E14, A17, E17) + [w0] right boundary, dW11=0x0c03b9a8 (2*V2)!
  - w2: FULL r=8..18 b=31 with EXACT zero-wrap rotl1(V2) on (E13, A13) ONLY +
        FREE (E14..17, A16..17) + [w0] right boundary, dW11=0x0c03b558!
  - w3: FULL r=8..18 b=31 with EXACT zero-wrap rotl1(V2) on (E13, A13) ONLY +
        FREE (E14..17, A16..17) + [w0] right boundary, dW11=0x0c03b9a8 (2*V2)!
"""
import sys, os, time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20l_b31_2v2_FULL_SFS as l20
import exp_r39_22c_mns_gc_sat as c22
import exp_r39_22e_b31_SPARSE_BREAKTHROUGH as e22
import exp_r39_22f_b31_GOLDILOCKS_SOLVE as f22
import exp_r39_22k_b31_EXACT_58K_BREAKTHROUGH as k22

M = b13.M
K = h20.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

# Exact zero-wrap rotl1(V2) (x, d) pairs (ALL have bit31==0 in V2!)
R1_A = {i: (h20.rotl1(b13.Av0[i]^b13.Av1[i]), ((b13.Av1[i]-b13.Av0[i])<<1)&M) for i in (13, 16, 17)}
R1_E = {i: (h20.rotl1(b13.Ev0[i]^b13.Ev1[i]), ((b13.Ev1[i]-b13.Ev0[i])<<1)&M) for i in (13, 15, 16, 17)}

# ==================== WORKER 0: FIXED V2 (b=30) CALIBRATION ====================
def run_v2_fixed_cal():
    Av0, Av1, Ev0, Ev1 = b13.Av0, b13.Av1, b13.Ev0, b13.Ev1
    W0_v2, W1_v2 = {}, {}
    for r in range(8, 18):
        i = r + 4
        W0_v2[r] = (Ev0[i] - Av0[i-4] - Ev0[i-4] - S1(Ev0[i-1]) - CH(Ev0[i-1], Ev0[i-2], Ev0[i-3]) - K[r]) & M
        W1_v2[r] = (Ev1[i] - Av1[i-4] - Ev1[i-4] - S1(Ev1[i-1]) - CH(Ev1[i-1], Ev1[i-2], Ev1[i-3]) - K[r]) & M
    dW_v2 = {r: (W1_v2[r] - W0_v2[r]) & M for r in range(8, 18)}
    xW_v2 = {r: W0_v2[r] ^ W1_v2[r] for r in range(8, 18)}
    ds0_16_v2 = (s0(W1_v2[16]) - s0(W0_v2[16])) & M
    ds0_17_v2 = (s0(W1_v2[17]) - s0(W0_v2[17])) & M
    ds1_17_v2 = (s1(W1_v2[17]) - s1(W0_v2[17])) & M

    def build_v2(pin_A_set, pin_E_set):
        cnf = b13.CNF()
        A0, A1, E0, E1 = {}, {}, {}, {}
        for i in range(10, 22):
            A0[i] = cnf.vec()
            if i in (10, 11, 14, 15, 21): A1[i] = A0[i]
            elif i == 12:
                cnf.eq_bit(A0[12][30], cnf.ZERO)
                A1[i] = A0[i][:30] + [cnf.ONE, A0[i][31]]
            elif i in pin_A_set:
                m = Av0[i] ^ Av1[i]
                A1[i] = [cnf.var() if ((m >> b) & 1) else A0[i][b] for b in range(32)]
                c22.diff_eq(cnf, [(A0[i], A1[i])], [], (Av1[i] - Av0[i]) & M)
            else: A1[i] = cnf.vec()
        for i in range(11, 22):
            E0[i] = cnf.vec()
            if i in (11, 18): E1[i] = E0[i]
            elif i == 12:
                cnf.eq_bit(E0[12][30], cnf.ZERO)
                E1[i] = E0[i][:30] + [cnf.ONE, E0[i][31]]
            elif i in pin_E_set:
                m = Ev0[i] ^ Ev1[i]
                E1[i] = [cnf.var() if ((m >> b) & 1) else E0[i][b] for b in range(32)]
                c22.diff_eq(cnf, [(E0[i], E1[i])], [], (Ev1[i] - Ev0[i]) & M)
            else: E1[i] = cnf.vec()
        for idx in range(14, 22):
            s0_0, s0_1 = e22.fold_S0_pair(cnf, A0[idx-1], A1[idx-1], False)
            mj_0, mj_1 = e22.fold_MAJ_pair(cnf, A0[idx-1], A0[idx-2], A0[idx-3], A1[idx-1], A1[idx-2], A1[idx-3], False)
            t2_0 = cnf.add2(s0_0, mj_0)
            cnf.eq32(cnf.add2(E0[idx], t2_0), cnf.add2(A0[idx-4], A0[idx]))
            t2_1 = t2_0 if (s0_0 == s0_1 and mj_0 == mj_1) else cnf.add2(s0_1, mj_1)
            cnf.eq32(cnf.add2(E1[idx], t2_1), cnf.add2(A1[idx-4], A1[idx]))
        c22.diff_eq(cnf, [(E0[13], E1[13]), e22.fold_S0_pair(cnf, A0[12], A1[12], True),
                          e22.fold_MAJ_pair(cnf, A0[12], A0[11], A0[10], A1[12], A1[11], A1[10], True)],
                    [(A0[13], A1[13])], 0)
        c22.diff_eq(cnf, [(E0[13], E1[13])], [e22.fold_S1_pair(cnf, E0[12], E1[12], True)], dW_v2[9])
        c22.diff_eq(cnf, [(E0[14], E1[14])],
                    [e22.fold_S1_pair(cnf, E0[13], E1[13], True),
                     e22.fold_CH_pair(cnf, E0[13], E0[12], E0[11], E1[13], E1[12], E1[11], True)], dW_v2[10])
        c22.diff_eq(cnf, [(E0[15], E1[15])],
                    [e22.fold_S1_pair(cnf, E0[14], E1[14], True),
                     e22.fold_CH_pair(cnf, E0[14], E0[13], E0[12], E1[14], E1[13], E1[12], True)], dW_v2[11])
        sp12 = h20.compute_lin_spec(dW_v2[12], xW_v2[12], s0, (-dW_v2[11]) & M)
        sp16_s0 = h20.compute_lin_spec(dW_v2[16], xW_v2[16], s0, ds0_16_v2)
        sp16_s1 = h20.compute_lin_spec(dW_v2[16], xW_v2[16], s1, (-dW_v2[11]) & M)
        sp17_s0 = h20.compute_lin_spec(dW_v2[17], xW_v2[17], s0, ds0_17_v2)
        sp17_s1 = h20.compute_lin_spec(dW_v2[17], xW_v2[17], s1, ds1_17_v2)
        for r in (12, 16, 17):
            W0r = cnf.vec()
            if r == 12: W1r = h20.make_xor_twin_mod(cnf, W0r, xW_v2[12], dW_v2[12]); h20.apply_lin_w(cnf, W0r, sp12, "s0")
            elif r == 16: W1r = h20.make_xor_twin_mod(cnf, W0r, xW_v2[16], dW_v2[16]); h20.apply_lin_w(cnf, W0r, sp16_s0, "s0"); h20.apply_lin_w(cnf, W0r, sp16_s1, "s1")
            elif r == 17:
                cnf.eq_bit(W0r[30], cnf.ONE); W1r = W0r[:30] + [cnf.ZERO, W0r[31]]
                h20.apply_lin_w(cnf, W0r, sp17_s0, "s0"); h20.apply_lin_w(cnf, W0r, sp17_s1, "s1")
            idx = r + 4; Kr = cnf.const32(K[r])
            s1_0, s1_1 = e22.fold_S1_pair(cnf, E0[idx-1], E1[idx-1], False)
            ch_0, ch_1 = e22.fold_CH_pair(cnf, E0[idx-1], E0[idx-2], E0[idx-3], E1[idx-1], E1[idx-2], E1[idx-3], False)
            cnf.eq32(E0[idx], cnf.add_many([A0[idx-4], E0[idx-4], s1_0, ch_0, Kr, W0r]))
            cnf.eq32(E1[idx], cnf.add_many([A1[idx-4], E1[idx-4], s1_1, ch_1, Kr, W1r]))
        for r in (13, 14, 15):
            i = r + 4
            c22.diff_eq(cnf, [(E0[i], E1[i])],
                        [(A0[i-4], A1[i-4]), (E0[i-4], E1[i-4]),
                         e22.fold_S1_pair(cnf, E0[i-1], E1[i-1], True),
                         e22.fold_CH_pair(cnf, E0[i-1], E0[i-2], E0[i-3], E1[i-1], E1[i-2], E1[i-3], True)], 0)
        c22.diff_eq(cnf, [(A0[18], A1[18]), e22.fold_S1_pair(cnf, E0[21], E1[21], True),
                          e22.fold_CH_pair(cnf, E0[21], E0[20], E0[19], E1[21], E1[20], E1[19], True)], [], 0)
        c22.diff_eq(cnf, [e22.fold_MAJ_pair(cnf, A0[21], A0[20], A0[19], A1[21], A1[20], A1[19], True)], [(A0[18], A1[18])], 0xc0000000)
        return cnf

    lines = ["  [w0 FIXED V2 CALIBRATION (b=30, KNOWN SAT!)]:"]
    for lbl, pA, pE, t_lim in [
        ("V2 pin ALL(E13..17,A13,16..17)", {13,16,17,18,19,20}, {13,14,15,16,17,19,20,21}, 10),
        ("V2 pin (E13,A13,E15,A16,E16)",   {13,16,18,19,20},    {13,15,16,19,20,21},       20),
        ("V2 pin (E13,A13) ONLY",          {13,18,19,20},       {13,19,20,21},             20),
        ("V2 FREE-MID (exact 22k twin)",   {18,19,20},          {19,20,21},                25),
    ]:
        cnf = build_v2(pA, pE)
        rc, dt, _ = k22.run_cadical_opts(cnf, ["--sat"], 101, t_lim, f"v2f_{len(pE)}")
        st = {10: "SAT!!", 20: "UNSAT"}.get(rc, f"TO({rc})")
        s = f"    {lbl:34s}: {st:6s} in {dt:5.2f}s (cl={len(cnf.cl)})"
        lines.append(s); print(s, flush=True)
    return "\n".join(lines), None

# ==================== WORKERS 1..3: b=31 ZERO-WRAP PINNED ====================
def run_b31_pinned(wid, tag, dw11, pin_A_set, pin_E_set, seed, tout):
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
        elif i in pin_A_set:
            m, d = R1_A[i]
            A1[i] = [cnf.var() if ((m >> b) & 1) else A0[i][b] for b in range(32)]
            c22.diff_eq(cnf, [(A0[i], A1[i])], [], d)
        else: A1[i] = cnf.vec()
    for i in range(11, 22):
        E0[i] = cnf.vec()
        if i in (11, 18): E1[i] = E0[i]
        elif i == 12: E1[i] = E0[i][:31] + [-E0[i][31]]
        elif i in (19, 20, 21):
            m = f22.W0_xE[i]
            E1[i] = [cnf.var() if ((m >> b) & 1) else E0[i][b] for b in range(32)]
            c22.diff_eq(cnf, [(E0[i], E1[i])], [], f22.W0_dE[i])
        elif i in pin_E_set:
            m, d = R1_E[i]
            E1[i] = [cnf.var() if ((m >> b) & 1) else E0[i][b] for b in range(32)]
            c22.diff_eq(cnf, [(E0[i], E1[i])], [], d)
        else: E1[i] = cnf.vec()

    for idx in range(14, 22):
        s0_0, s0_1 = e22.fold_S0_pair(cnf, A0[idx-1], A1[idx-1], False)
        mj_0, mj_1 = e22.fold_MAJ_pair(cnf, A0[idx-1], A0[idx-2], A0[idx-3], A1[idx-1], A1[idx-2], A1[idx-3], False)
        t2_0 = cnf.add2(s0_0, mj_0)
        cnf.eq32(cnf.add2(E0[idx], t2_0), cnf.add2(A0[idx-4], A0[idx]))
        t2_1 = t2_0 if (s0_0 == s0_1 and mj_0 == mj_1) else cnf.add2(s0_1, mj_1)
        cnf.eq32(cnf.add2(E1[idx], t2_1), cnf.add2(A1[idx-4], A1[idx]))

    c22.diff_eq(cnf, [(E0[13], E1[13]), e22.fold_S0_pair(cnf, A0[12], A1[12], True),
                      e22.fold_MAJ_pair(cnf, A0[12], A0[11], A0[10], A1[12], A1[11], A1[10], True)],
                [(A0[13], A1[13])], 0)
    c22.diff_eq(cnf, [(E0[13], E1[13])], [e22.fold_S1_pair(cnf, E0[12], E1[12], True)], h20.DW9)
    c22.diff_eq(cnf, [(E0[14], E1[14])],
                [e22.fold_S1_pair(cnf, E0[13], E1[13], True),
                 e22.fold_CH_pair(cnf, E0[13], E0[12], E0[11], E1[13], E1[12], E1[11], True)], h20.DW10)
    c22.diff_eq(cnf, [(E0[15], E1[15])],
                [e22.fold_S1_pair(cnf, E0[14], E1[14], True),
                 e22.fold_CH_pair(cnf, E0[14], E0[13], E0[12], E1[14], E1[13], E1[12], True)], dw11)

    W0, W1 = {}, {}
    sp16 = h20.compute_lin_spec(h20.DW16, 0x11002000, s1, (-dw11) & M)
    sp12 = h20.compute_lin_spec(h20.DW12, 0x00205000, s0, (-dw11) & M)
    for r in (12, 16, 17):
        W0[r] = cnf.vec()
        if r == 12: W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x00205000, h20.DW12); h20.apply_lin_w(cnf, W0[r], sp12, "s0")
        elif r == 16: W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x11002000, h20.DW16); h20.apply_lin_w(cnf, W0[r], h20.W16_s0, "s0"); h20.apply_lin_w(cnf, W0[r], sp16, "s1")
        elif r == 17: W1[r] = W0[r][:31] + [-W0[r][31]]; h20.apply_lin_w(cnf, W0[r], h20.W17_s0, "s0"); h20.apply_lin_w(cnf, W0[r], h20.W17_s1, "s1")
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

    print(f"  [w{wid}] {tag:38s} built: v={cnf.nv} cl={len(cnf.cl)}", flush=True)
    rc, dt, vals = k22.run_cadical_opts(cnf, ["--sat"], seed, tout, f"22o_w{wid}")
    st = {10: "CONCRETE_SAT!!", 20: "UNSAT"}.get(rc, f"TO({rc})")
    if rc != 10:
        return f"  [w{wid}] {tag:38s}: {st:14s} in {dt:5.2f}s (cl={len(cnf.cl)})", None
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
    return (f"  [w{wid}] {tag:38s}: *** CONCRETE_SAT!! *** in {dt:5.2f}s | ok={ok}({vmsg}) hw17={hw17} W16={cW0[16]:08x} W17={cW0[17]:08x} ds0={obs_ds0:08x}",
            (tag, dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1) if ok else None)

def main():
    print("=== [22o] FIXED V2 CALIBRATION + EXACT ZERO-WRAP rotl1(V2) KILLSHOT (tout=75s) ===", flush=True)
    t0 = time.time()
    hits = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        futs = [
            ex.submit(run_v2_fixed_cal),
            ex.submit(run_b31_pinned, 1, "b31 pin(E13,A13,E15,A16,E16) 2*V2", l20.DW11_2V2, {13,16}, {13,15,16}, 101, 75),
            ex.submit(run_b31_pinned, 2, "b31 pin(E13,A13) ONLY    0c03b558", 0x0c03b558,   {13},    {13},       202, 75),
            ex.submit(run_b31_pinned, 3, "b31 pin(E13,A13) ONLY    2*V2",     l20.DW11_2V2, {13},    {13},       303, 75),
        ]
        for fut in futs:
            msg, sol = fut.result()
            print(msg, flush=True)
            if sol is not None: hits.append(sol)
    print(f"\n[22o] Done in {time.time()-t0:.2f}s | CONCRETE FULL-FORWARD VERIFIED b=31 HITS = {len(hits)}")
    if hits:
        outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_22o_CONCRETE_BREAKTHROUGH.txt")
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
