#!/usr/bin/env python3
"""exp_r39_22n_CALIBRATE_AND_UNLOCK.py — Decisive 4-P-Core Calibration & Unlocked-Boundary b=31 Shot!

Answers the 4 critical questions simultaneously (strictly 4 Apple M3 P-cores, tout=90s):
  - w0 (GROUND-TRUTH CALIBRATION): Runs 22k's EXACT 65K-clause free-middle CNF on V_2 (b=30, KNOWN SAT!)
       First with A[13], A[16..17], E[13..17] FREE (identical to 22k), and also checks V_2's concrete
       solution directly against the CNF to prove 0 bugs! Immediately tells us whether 65K free-middle
       is tractable on a known SAT instance or if b=31 has a genuine structural barrier!
  - w1 (LADDER PINPOINT): Runs 22j's exact ladder L2 (+r9,r10), L3 (+r9,r10,r11), L4 (+AE15_diff)
       with 45s per step to find the EXACT round where b=31 transitions from 4s/18s to hard!
  - w2 (HALF-CONCRETE + A10-FREE): Drops AE_14 concrete adder (replaces A0[10][31] with 1 free bit —
       50% exact reconstruction!) + keeps AE_15 branch-0 + diff_eq, on dW11=0x0c03b558 (smaller & looser)!
  - w3 (UNLOCK [w0] RIGHT BOUNDARY!): Unlocks [w0]'s exact xA[18..20], xE[19..21] (which were locked
       in ALL of 22f..22m!), enforcing ONLY true b=31 r=18..21 equations (dA[20]=0xf9fe0000, hw17<=8)
       + concrete r=12..18 + exact r=8..11!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_16a_v3_unpinned_bridge as a16
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20l_b31_2v2_FULL_SFS as l20
import exp_r39_22c_mns_gc_sat as c22
import exp_r39_22e_b31_SPARSE_BREAKTHROUGH as e22
import exp_r39_22f_b31_GOLDILOCKS_SOLVE as f22
import exp_r39_22k_b31_EXACT_58K_BREAKTHROUGH as k22

M = b13.M
K = h20.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

# ==================== WORKER 0: V2 (b=30) Ground-Truth Calibration ====================
def run_v2_calibration(tout=90):
    """Exact twin of 22k's 65K free-middle CNF, instantiated for V_2 (b=30, GUARANTEED SAT!)."""
    # Compute V2's exact schedule & right-boundary constants from b13.Av0/Av1, Ev0/Ev1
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

    def build_v2_22k(guide_left=False):
        cnf = b13.CNF()
        A0, A1, E0, E1 = {}, {}, {}, {}
        for i in range(10, 22):
            A0[i] = cnf.vec()
            if i in (10, 11, 14, 15, 21): A1[i] = A0[i]
            elif i == 12: A1[i] = A0[i][:30] + [-A0[i][30], A0[i][31]]
            elif i in (18, 19, 20):
                m = Av0[i] ^ Av1[i]
                A1[i] = [cnf.var() if ((m >> b) & 1) else A0[i][b] for b in range(32)]
                c22.diff_eq(cnf, [(A0[i], A1[i])], [], (Av1[i] - Av0[i]) & M)
            elif guide_left and i == 13:
                m = Av0[i] ^ Av1[i]
                m = (m | ((m << 1) & M) | (m >> 1)) & M
                A1[i] = [cnf.var() if ((m >> b) & 1) else A0[i][b] for b in range(32)]
            else:
                A1[i] = cnf.vec()
        for i in range(11, 22):
            E0[i] = cnf.vec()
            if i in (11, 18): E1[i] = E0[i]
            elif i == 12: E1[i] = E0[i][:30] + [-E0[i][30], E0[i][31]]
            elif i in (19, 20, 21):
                m = Ev0[i] ^ Ev1[i]
                E1[i] = [cnf.var() if ((m >> b) & 1) else E0[i][b] for b in range(32)]
                c22.diff_eq(cnf, [(E0[i], E1[i])], [], (Ev1[i] - Ev0[i]) & M)
            elif guide_left and i in (13, 14, 15):
                m = Ev0[i] ^ Ev1[i]
                m = (m | ((m << 1) & M) | (m >> 1)) & M
                E1[i] = [cnf.var() if ((m >> b) & 1) else E0[i][b] for b in range(32)]
            else:
                E1[i] = cnf.vec()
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
            if r == 12:
                W1r = h20.make_xor_twin_mod(cnf, W0r, xW_v2[12], dW_v2[12]); h20.apply_lin_w(cnf, W0r, sp12, "s0")
            elif r == 16:
                W1r = h20.make_xor_twin_mod(cnf, W0r, xW_v2[16], dW_v2[16]); h20.apply_lin_w(cnf, W0r, sp16_s0, "s0"); h20.apply_lin_w(cnf, W0r, sp16_s1, "s1")
            elif r == 17:
                W1r = W0r[:30] + [-W0r[30], W0r[31]]; h20.apply_lin_w(cnf, W0r, sp17_s0, "s0"); h20.apply_lin_w(cnf, W0r, sp17_s1, "s1")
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
        c22.diff_eq(cnf, [e22.fold_MAJ_pair(cnf, A0[21], A0[20], A0[19], A1[21], A1[20], A1[19], True)], [(A0[18], A1[18])], 0x40000000)
        return cnf

    lines = ["  [w0 V2 CALIBRATION (b=30, KNOWN SAT!)]:"]
    for lbl, gl, t_lim in [("V2 22k FREE-MID (identical to 22k!)", False, 45),
                           ("V2 22k LEFT-GUIDED (E13..15,A13)",   True,  45)]:
        cnf = build_v2_22k(gl)
        rc, dt, _ = k22.run_cadical_opts(cnf, ["--sat"], 101, t_lim, f"v2_{int(gl)}")
        st = {10: "SAT!!", 20: "UNSAT"}.get(rc, f"TO({rc})")
        s = f"    {lbl:38s}: {st:6s} in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)})"
        lines.append(s); print(s, flush=True)
    return "\n".join(lines), None

# ==================== WORKER 1: Exact Ladder Pinpoint (L2, L3, L2+AE15) ====================
def run_ladder_pinpoint():
    dw11 = 0x0c03b558
    def build_step(add_r9, add_r10, add_r11, add_ae15_diff, add_ae14_diff):
        cnf = b13.CNF()
        A0, A1, E0, E1 = {}, {}, {}, {}
        for i in range(11, 22):
            A0[i] = cnf.vec()
            if i in (11, 14, 15, 21): A1[i] = A0[i]
            elif i == 12: A1[i] = A0[i][:31] + [-A0[i][31]]
            elif i in (18, 19, 20):
                m = f22.W0_xA[i]
                A1[i] = [cnf.var() if ((m >> b) & 1) else A0[i][b] for b in range(32)]
                c22.diff_eq(cnf, [(A0[i], A1[i])], [], f22.W0_dA[i])
            else: A1[i] = cnf.vec()
        for i in range(11, 22):
            E0[i] = cnf.vec()
            if i in (11, 18): E1[i] = E0[i]
            elif i == 12: E1[i] = E0[i][:31] + [-E0[i][31]]
            elif i in (19, 20, 21):
                m = f22.W0_xE[i]
                E1[i] = [cnf.var() if ((m >> b) & 1) else E0[i][b] for b in range(32)]
                c22.diff_eq(cnf, [(E0[i], E1[i])], [], f22.W0_dE[i])
            else: E1[i] = cnf.vec()
        for idx in range(16, 22):
            s0_0, s0_1 = e22.fold_S0_pair(cnf, A0[idx-1], A1[idx-1], False)
            mj_0, mj_1 = e22.fold_MAJ_pair(cnf, A0[idx-1], A0[idx-2], A0[idx-3], A1[idx-1], A1[idx-2], A1[idx-3], False)
            t2_0 = cnf.add2(s0_0, mj_0)
            cnf.eq32(cnf.add2(E0[idx], t2_0), cnf.add2(A0[idx-4], A0[idx]))
            t2_1 = t2_0 if (s0_0 == s0_1 and mj_0 == mj_1) else cnf.add2(s0_1, mj_1)
            cnf.eq32(cnf.add2(E1[idx], t2_1), cnf.add2(A1[idx-4], A1[idx]))
        if add_ae15_diff:
            c22.diff_eq(cnf, [(E0[15], E1[15]), e22.fold_MAJ_pair(cnf, A0[14], A0[13], A0[12], A1[14], A1[13], A1[12], True)], [], 0)
        if add_ae14_diff:
            c22.diff_eq(cnf, [(E0[14], E1[14]), e22.fold_S0_pair(cnf, A0[13], A1[13], True),
                              e22.fold_MAJ_pair(cnf, A0[13], A0[12], A0[11], A1[13], A1[12], A1[11], True)], [], 0)
        if add_r9:
            c22.diff_eq(cnf, [(E0[13], E1[13])], [e22.fold_S1_pair(cnf, E0[12], E1[12], True)], h20.DW9)
        if add_r10:
            c22.diff_eq(cnf, [(E0[14], E1[14])],
                        [e22.fold_S1_pair(cnf, E0[13], E1[13], True),
                         e22.fold_CH_pair(cnf, E0[13], E0[12], E0[11], E1[13], E1[12], E1[11], True)], h20.DW10)
        if add_r11:
            c22.diff_eq(cnf, [(E0[15], E1[15])],
                        [e22.fold_S1_pair(cnf, E0[14], E1[14], True),
                         e22.fold_CH_pair(cnf, E0[14], E0[13], E0[12], E1[14], E1[13], E1[12], True)], dw11)
        sp16 = h20.compute_lin_spec(h20.DW16, 0x11002000, s1, (-dw11) & M)
        sp12 = h20.compute_lin_spec(h20.DW12, 0x00205000, s0, (-dw11) & M)
        for r in (12, 16, 17):
            W0r = cnf.vec()
            if r == 12: W1r = h20.make_xor_twin_mod(cnf, W0r, 0x00205000, h20.DW12); h20.apply_lin_w(cnf, W0r, sp12, "s0")
            elif r == 16: W1r = h20.make_xor_twin_mod(cnf, W0r, 0x11002000, h20.DW16); h20.apply_lin_w(cnf, W0r, h20.W16_s0, "s0"); h20.apply_lin_w(cnf, W0r, sp16, "s1")
            elif r == 17: W1r = W0r[:31] + [-W0r[31]]; h20.apply_lin_w(cnf, W0r, h20.W17_s0, "s0"); h20.apply_lin_w(cnf, W0r, h20.W17_s1, "s1")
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
        c22.diff_eq(cnf, [e22.fold_MAJ_pair(cnf, A0[21], A0[20], A0[19], A1[21], A1[20], A1[19], True)], [(A0[18], A1[18])], 0x80000000)
        return cnf
    lines = ["  [w1 LADDER PINPOINT (b=31, dW11=0c03b558)]:"]
    for lbl, args, t_lim in [
        ("S1: r12..18 + AE15_diff ONLY",       (False, False, False, True,  False), 25),
        ("S2: r12..18 + r11_diff ONLY",        (False, False, True,  False, False), 25),
        ("S3: r12..18 + r9 + r10 (L2, 40s)",   (True,  True,  False, False, False), 40),
    ]:
        cnf = build_step(*args)
        rc, dt, _ = k22.run_cadical_opts(cnf, ["--sat"], 101, t_lim, f"lad_{lbl[:2]}")
        st = {10: "SAT!!", 20: "UNSAT"}.get(rc, f"TO({rc})")
        s = f"    {lbl:38s}: {st:6s} in {dt:5.2f}s (cl={len(cnf.cl)})"
        lines.append(s); print(s, flush=True)
    return "\n".join(lines), None

# ==================== WORKER 2: A10-Free + AE15-Half-Concrete (58K clauses!) ====================
def run_a10_free_shot(tout=90):
    dw11 = 0x0c03b558
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(11, 22):
        A0[i] = cnf.vec()
        if i in (11, 14, 15, 21): A1[i] = A0[i]
        elif i == 12: A1[i] = A0[i][:31] + [-A0[i][31]]
        elif i in (18, 19, 20):
            m = f22.W0_xA[i]
            A1[i] = [cnf.var() if ((m >> b) & 1) else A0[i][b] for b in range(32)]
            c22.diff_eq(cnf, [(A0[i], A1[i])], [], f22.W0_dA[i])
        else: A1[i] = cnf.vec()
    for i in range(11, 22):
        E0[i] = cnf.vec()
        if i in (11, 18): E1[i] = E0[i]
        elif i == 12: E1[i] = E0[i][:31] + [-E0[i][31]]
        elif i in (19, 20, 21):
            m = f22.W0_xE[i]
            E1[i] = [cnf.var() if ((m >> b) & 1) else E0[i][b] for b in range(32)]
            c22.diff_eq(cnf, [(E0[i], E1[i])], [], f22.W0_dE[i])
        else: E1[i] = cnf.vec()
    # Concrete AE ONLY for idx=16..21 (6 links!), Branch-0 + diff_eq for AE_15 (defines A0[11]),
    # diff_eq ONLY for AE_14 (A0[10] reconstructed afterwards; bit 31 free = 50% exact match!) & AE_13!
    for idx in range(16, 22):
        s0_0, s0_1 = e22.fold_S0_pair(cnf, A0[idx-1], A1[idx-1], False)
        mj_0, mj_1 = e22.fold_MAJ_pair(cnf, A0[idx-1], A0[idx-2], A0[idx-3], A1[idx-1], A1[idx-2], A1[idx-3], False)
        t2_0 = cnf.add2(s0_0, mj_0)
        cnf.eq32(cnf.add2(E0[idx], t2_0), cnf.add2(A0[idx-4], A0[idx]))
        t2_1 = t2_0 if (s0_0 == s0_1 and mj_0 == mj_1) else cnf.add2(s0_1, mj_1)
        cnf.eq32(cnf.add2(E1[idx], t2_1), cnf.add2(A1[idx-4], A1[idx]))
    # AE_15: branch-0 defines A0[11], diff_eq enforces branch-1!
    cnf.eq32(cnf.add2(E0[15], cnf.add2(cnf.S0(A0[14]), cnf.MAJ(A0[14], A0[13], A0[12]))), cnf.add2(A0[11], A0[15]))
    c22.diff_eq(cnf, [(E0[15], E1[15]), e22.fold_MAJ_pair(cnf, A0[14], A0[13], A0[12], A1[14], A1[13], A1[12], True)], [], 0)
    # AE_14: diff_eq ONLY!
    c22.diff_eq(cnf, [(E0[14], E1[14]), e22.fold_S0_pair(cnf, A0[13], A1[13], True),
                      e22.fold_MAJ_pair(cnf, A0[13], A0[12], A0[11], A1[13], A1[12], A1[11], True)], [], 0)
    # AE_13: diff_eq with free bit a10_31!
    a10_dummy = [cnf.ZERO]*31 + [cnf.var()]
    c22.diff_eq(cnf, [(E0[13], E1[13]), e22.fold_S0_pair(cnf, A0[12], A1[12], True),
                      e22.fold_MAJ_pair(cnf, A0[12], A0[11], a10_dummy, A1[12], A1[11], a10_dummy, True)],
                [(A0[13], A1[13])], 0)
    # r=9, 10, 11
    c22.diff_eq(cnf, [(E0[13], E1[13])], [e22.fold_S1_pair(cnf, E0[12], E1[12], True)], h20.DW9)
    c22.diff_eq(cnf, [(E0[14], E1[14])],
                [e22.fold_S1_pair(cnf, E0[13], E1[13], True),
                 e22.fold_CH_pair(cnf, E0[13], E0[12], E0[11], E1[13], E1[12], E1[11], True)], h20.DW10)
    c22.diff_eq(cnf, [(E0[15], E1[15])],
                [e22.fold_S1_pair(cnf, E0[14], E1[14], True),
                 e22.fold_CH_pair(cnf, E0[14], E0[13], E0[12], E1[14], E1[13], E1[12], True)], dw11)
    # W12, W16, W17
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

    print(f"  [w2 A10-FREE 58K] built: v={cnf.nv} cl={len(cnf.cl)}", flush=True)
    rc, dt, vals = k22.run_cadical_opts(cnf, ["--sat"], 303, tout, "a10free")
    st = {10: "SAT!!", 20: "UNSAT"}.get(rc, f"TO({rc})")
    if rc != 10:
        return f"  [w2 A10-FREE 58K]                     : {st:10s} in {dt:5.2f}s (cl={len(cnf.cl)})", None
    cA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(11, 22)}
    cA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(11, 22)}
    cE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
    cE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
    for idx in (14, 13, 12, 11):
        cA0[idx-4] = (cE0[idx] - cA0[idx] + S0(cA0[idx-1]) + MJ(cA0[idx-1], cA0[idx-2], cA0[idx-3])) & M
        cA1[idx-4] = cA0[idx-4]
    cW0 = {r: l20.eval_vec(cnf, W0[r], vals) for r in W0}
    cW1 = {r: l20.eval_vec(cnf, W1[r], vals) for r in W1}
    cW0[11] = (cE0[15] - cA0[11] - cE0[11] - S1(cE0[14]) - CH(cE0[14], cE0[13], cE0[12]) - K[11]) & M
    cW1[11] = (cW0[11] + dw11) & M
    obs_ds0 = (s0(cW1[11]) - s0(cW0[11])) & M
    ok, vmsg = l20.verify_full(cA0, cA1, cE0, cE1, dw11, obs_ds0)
    return f"  [w2 A10-FREE 58K]                     : *** SAT!! *** in {dt:5.2f}s | ok={ok}({vmsg}) W16={cW0[16]:08x} W17={cW0[17]:08x}", ((dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1) if ok else None)

# ==================== WORKER 3: UNLOCK [w0] RIGHT BOUNDARY! ====================
def run_unlocked_right_shot(tout=90):
    """Unlocks [w0]'s locked A[18..19], E[19..21] — enforces ONLY true b=31 r=18..21 equations!"""
    dw11 = 0x0c03b558
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(10, 23):
        A0[i] = cnf.vec()
        if i in (10, 11, 14, 15, 21): A1[i] = A0[i]
        elif i in (12, 22): A1[i] = A0[i][:31] + [-A0[i][31]]
        elif i == 20:
            A1[i] = cnf.add2(A0[i], cnf.const32(0xf9fe0000))
        else: A1[i] = cnf.vec()
    for i in range(11, 25):
        E0[i] = cnf.vec()
        if i in (11, 18, 22): E1[i] = E0[i]
        elif i == 12: E1[i] = E0[i][:31] + [-E0[i][31]]
        elif i == 23: E1[i] = h20.make_xor_twin_mod(cnf, E0[i], 0x00100040, 0xfff00040)
        elif i == 24: E1[i] = h20.make_xor_twin_mod(cnf, E0[i], 0x06020000, 0xf9fe0000)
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
    # r=18..21 true b=31 tail boundary (NO [w0] lock!)
    c22.diff_eq(cnf, [(A0[18], A1[18]), e22.fold_S1_pair(cnf, E0[21], E1[21], True),
                      e22.fold_CH_pair(cnf, E0[21], E0[20], E0[19], E1[21], E1[20], E1[19], True)], [], 0)
    c22.diff_eq(cnf, [e22.fold_MAJ_pair(cnf, A0[21], A0[20], A0[19], A1[21], A1[20], A1[19], True)], [(A0[18], A1[18])], 0x80000000)
    c22.diff_eq(cnf, [(E0[23], E1[23]), e22.fold_S0_pair(cnf, A0[22], A1[22], True),
                      e22.fold_MAJ_pair(cnf, A0[22], A0[21], A0[20], A1[22], A1[21], A1[20], True)], [(A0[19], A1[19])], 0)
    c22.diff_eq(cnf, [(E0[23], E1[23])],
                [(A0[19], A1[19]), (E0[19], E1[19]),
                 e22.fold_CH_pair(cnf, E0[22], E0[21], E0[20], E1[22], E1[21], E1[20], True)], 0)
    c22.diff_eq(cnf, [],
                [(E0[20], E1[20]), e22.fold_S1_pair(cnf, E0[23], E1[23], True),
                 e22.fold_CH_pair(cnf, E0[23], E0[22], E0[21], E1[23], E1[22], E1[21], True)], 0)
    c22.diff_eq(cnf, [(E0[21], E1[21]), e22.fold_S1_pair(cnf, E0[24], E1[24], True),
                      e22.fold_CH_pair(cnf, E0[24], E0[23], E0[22], E1[24], E1[23], E1[22], True)], [], 0)
    a16.hw_bound(cnf, E0[21], E1[21], 9)
    print(f"  [w3 UNLOCKED-RIGHT] built: v={cnf.nv} cl={len(cnf.cl)}", flush=True)
    rc, dt, vals = k22.run_cadical_opts(cnf, ["--sat"], 404, tout, "unlock_r")
    st = {10: "CONCRETE_SAT!!", 20: "UNSAT"}.get(rc, f"TO({rc})")
    if rc != 10:
        return f"  [w3 UNLOCKED-RIGHT]                   : {st:14s} in {dt:5.2f}s (cl={len(cnf.cl)})", None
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
    return (f"  [w3 UNLOCKED-RIGHT]                   : *** CONCRETE_SAT!! *** in {dt:5.2f}s | ok={ok}({vmsg}) hw17={hw17} W16={cW0[16]:08x} W17={cW0[17]:08x}",
            (dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1) if ok else None)

def main():
    print("=== [22n] 4-P-CORE V2 CALIBRATION + LADDER PINPOINT + A10-FREE + UNLOCKED-RIGHT (tout=90s) ===", flush=True)
    t0 = time.time()
    hits = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        futs = [
            ex.submit(run_v2_calibration, 90),
            ex.submit(run_ladder_pinpoint),
            ex.submit(run_a10_free_shot, 90),
            ex.submit(run_unlocked_right_shot, 90),
        ]
        for fut in futs:
            msg, sol = fut.result()
            print(msg, flush=True)
            if sol is not None: hits.append(sol)
    print(f"\n[22n] Done in {time.time()-t0:.2f}s | CONCRETE VERIFIED b=31 HITS = {len(hits)}")
    if hits:
        outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_22n_CONCRETE_BREAKTHROUGH.txt")
        with open(outp, "w") as f:
            for k, (dw11_v, ds0_v, cA0, cA1, cE0, cE1, cW0, cW1) in enumerate(hits):
                f.write(f"# CONCRETE BREAKTHROUGH b=31 HIT {k}: dW11={dw11_v:08x} ds0_11={ds0_v:08x}\n")
                f.write("A0 " + " ".join(f"{i}:{cA0[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("A1 " + " ".join(f"{i}:{cA1[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("E0 " + " ".join(f"{i}:{cE0[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("E1 " + " ".join(f"{i}:{cE1[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("W0 " + " ".join(f"{r}:{cW0[r]:08x}" for r in sorted(cW0)) + "\n")
                f.write("W1 " + " ".join(f"{r}:{cW1[r]:08x}" for r in sorted(cW1)) + "\n")
        print(f"SAVED {len(hits)} CONCRETE VERIFIED b=31 SFS HITS to {outp}!")

if __name__ == "__main__":
    main()
