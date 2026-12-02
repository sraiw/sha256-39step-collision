#!/usr/bin/env python3
"""exp_r39_22i_pinpoint_ae_and_sh.py — 15-Second Surgical Pinpoint!
  1. Checks which single link idx in {16,17,18,19,20,21} caused 22g's 0.15s UNSAT on Stage-1's 10.5s hit!
  2. Checks why free_A16E16_keep_w0 hit UNSAT in 0.08s (dW11=0x0c03b9a8 vs 0x0c03b558 vs LH15 vs W12/W16/W17)!
"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20l_b31_2v2_FULL_SFS as l20
import exp_r39_20m_b31_SFS_BREAKTHROUGH as m20
import exp_r39_22c_mns_gc_sat as c22
import exp_r39_22e_b31_SPARSE_BREAKTHROUGH as e22
import exp_r39_22f_b31_GOLDILOCKS_SOLVE as f22

M = b13.M
K = h20.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

print("=== PART 1: WHY DID free_A16E16_keep_w0 HIT UNSAT IN 0.08s? ===", flush=True)
front, dt_lh = m20.harvest_2v2_left_frontier(l20.BEST_DS0_11, 101)
fA0, fA1, fE0, fE1, fw11, ds0_11 = front
print(f"  LH seed=101 in {dt_lh:.2f}s | fA0[12..15]={[hex(fA0[i]) for i in range(12,16)]} fE0[12..15]={[hex(fE0[i]) for i in range(12,16)]}", flush=True)

def test_sh_diag(label, dw11_val, fix_lh, use_w12, use_w16, use_w17, use_ae_lo, use_r18):
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(12, 22):
        if fix_lh and i <= 15:
            A0[i] = cnf.const32(fA0[i]); A1[i] = cnf.const32(fA1[i])
            E0[i] = cnf.const32(fE0[i]); E1[i] = cnf.const32(fE1[i])
        else:
            A0[i] = cnf.vec(); E0[i] = cnf.vec()
            if i in (14, 15, 21): A1[i] = A0[i]
            elif i == 12: A1[i] = A0[i][:31] + [-A0[i][31]]
            elif i in (18, 19, 20):
                m = f22.W0_xA[i]
                A1[i] = [cnf.var() if ((m>>b)&1) else A0[i][b] for b in range(32)]
                c22.diff_eq(cnf, [(A0[i], A1[i])], [], f22.W0_dA[i])
            else: A1[i] = cnf.vec()
            if i == 18: E1[i] = E0[i]
            elif i == 12: E1[i] = E0[i][:31] + [-E0[i][31]]
            elif i in (19, 20, 21):
                m = f22.W0_xE[i]
                E1[i] = [cnf.var() if ((m>>b)&1) else E0[i][b] for b in range(32)]
                c22.diff_eq(cnf, [(E0[i], E1[i])], [], f22.W0_dE[i])
            else: E1[i] = cnf.vec()
    for idx in range(use_ae_lo, 22):
        s0_0, s0_1 = e22.fold_S0_pair(cnf, A0[idx-1], A1[idx-1], False)
        mj_0, mj_1 = e22.fold_MAJ_pair(cnf, A0[idx-1], A0[idx-2], A0[idx-3], A1[idx-1], A1[idx-2], A1[idx-3], False)
        cnf.eq32(cnf.add2(E0[idx], cnf.add2(s0_0, mj_0)), cnf.add2(A0[idx-4], A0[idx]))
        cnf.eq32(cnf.add2(E1[idx], cnf.add2(s0_1, mj_1)), cnf.add2(A1[idx-4], A1[idx]))
    sp16 = h20.compute_lin_spec(h20.DW16, 0x11002000, s1, (-dw11_val) & M)
    sp12 = h20.compute_lin_spec(h20.DW12, 0x00205000, s0, (-dw11_val) & M)
    for r, en in ((12, use_w12), (16, use_w16), (17, use_w17)):
        if not en: continue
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
    if use_r18:
        c22.diff_eq(cnf, [(A0[18], A1[18]), e22.fold_S1_pair(cnf, E0[21], E1[21], True),
                          e22.fold_CH_pair(cnf, E0[21], E0[20], E0[19], E1[21], E1[20], E1[19], True)], [], 0)
        c22.diff_eq(cnf, [e22.fold_MAJ_pair(cnf, A0[21], A0[20], A0[19], A1[21], A1[20], A1[19], True)], [(A0[18], A1[18])], 0x80000000)
    rc, dt, _ = f22.run_cadical_sat(cnf, 101, 5, label)
    st = {10: "SAT!!", 20: "UNSAT"}.get(rc, f"TO({rc})")
    print(f"  {label:38s}: {st:6s} in {dt:.2f}s (cl={len(cnf.cl)})", flush=True)

test_sh_diag("baseline (2V2, LH=T, all)",      l20.DW11_2V2, True,  True, True, True, 16, True)
test_sh_diag("switch dW11=0c03b558 (LH=T)",    0x0c03b558,   True,  True, True, True, 16, True)
test_sh_diag("drop LH (LH=F, dW11=2V2)",       l20.DW11_2V2, False, True, True, True, 16, True)
test_sh_diag("drop LH (LH=F, dW11=0c03b558)",  0x0c03b558,   False, True, True, True, 16, True)
test_sh_diag("LH=T, drop W12",                 l20.DW11_2V2, True,  False,True, True, 16, True)
test_sh_diag("LH=T, drop W16",                 l20.DW11_2V2, True,  True, False,True, 16, True)
test_sh_diag("LH=T, drop W17",                 l20.DW11_2V2, True,  True, True, False,16, True)
test_sh_diag("LH=T, drop r18",                 l20.DW11_2V2, True,  True, True, True, 16, False)
test_sh_diag("LH=T, drop AE16 (ae_lo=17)",     l20.DW11_2V2, True,  True, True, True, 17, True)
test_sh_diag("LH=T, drop W12..17 (AE only)",   l20.DW11_2V2, True,  False,False,False,16, True)
