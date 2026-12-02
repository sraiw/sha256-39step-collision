#!/usr/bin/env python3
"""exp_r39_25e_pinL_freeR_killshot.py — PIN(ultra-sparse L_front) + FREE(R_tail r=18..21 + hw17<=K)!

Key Breakthrough Idea:
  - Pinning BOTH L_front AND R_tail over-constrains r=13..17 (~2^{-15} survival).
  - Unpinning L_front opens 10 rounds -> SAT timeout on concrete AE.
  - PINNING ultra-sparse L_front (V2 or 2*V2 or sparse 24e Parity-1) and UNPINNING R_tail
    (encoding r=18..21 directly + hw(xE[21]) <= K!) simultaneously searches ALL ~2^20 valid
    r=18..21 tails that are 100% CONCRETE-AE COMPATIBLE with L_front!!
"""
import sys, os, time
from concurrent.futures import ThreadPoolExecutor, as_completed

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13e_v3_linearW_connect_m1max as e13
import exp_r39_16a_v3_unpinned_bridge as a16
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20l_b31_2v2_FULL_SFS as l20
import exp_r39_24g_v3_concrete_killshot as g24
import exp_r39_24d_b31_concrete_killshot as d24
import exp_r39_22c_mns_gc_sat as c22
import exp_r39_22e_b31_SPARSE_BREAKTHROUGH as e22
import exp_r39_22k_b31_EXACT_58K_BREAKTHROUGH as k22

M = b13.M; K = b13.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

def build_pinL_freeR(is_b31, lf, hw17_max=8, dE18_zero=True, pin_E19_20_hw=None, inc_w=(), dE23_alt=False):
    cnf = b13.CNF(); A0, A1, E0, E1 = {}, {}, {}, {}
    pin_fn = d24.pin_signed_word if is_b31 else g24.pin_signed_word
    # Known r=18..21 constants for b=31 vs b=30 (V2/V3)
    dA20_val = 0xf9fe0000 if is_b31 else 0xfcff0000
    xA20_val = 0x0a020000 if is_b31 else 0x05010000
    dA22_val = 0x80000000 if is_b31 else 0xc0000000
    dE23_val = (0x00100040 if dE23_alt else 0xfff00040) if is_b31 else (0x00080020 if dE23_alt else 0xfff80020)
    xE23_val = 0x00100040 if is_b31 else 0x00080020
    dE24_val = 0xf9fe0000 if is_b31 else 0xfcff0000
    xE24_val = 0x06020000 if is_b31 else 0x03010000

    for i in range(10, 23):
        if i in (10, 11, 14, 15, 21):
            A0[i] = cnf.vec(); A1[i] = A0[i]
        elif i == 12:
            A0[i] = cnf.vec()
            if is_b31: A1[i] = A0[i][:31] + [-A0[i][31]]
            else: cnf.eq_bit(A0[i][30], cnf.ZERO); A1[i] = A0[i][:30] + [cnf.ONE, A0[i][31]]
        elif i in (13, 16):
            A0[i], A1[i] = pin_fn(cnf, lf["xA"][i], lf["dA"][i])
        elif i == 20:
            # Pin modular dA20 (allow either 0x0a020000 or 0x06020000 / any signed rep!)
            A0[i] = cnf.vec(); A1[i] = cnf.add2(A0[i], cnf.const32(dA20_val))
        elif i == 22:
            A0[i] = cnf.vec()
            if is_b31: A1[i] = A0[i][:31] + [-A0[i][31]]
            else: cnf.eq_bit(A0[i][30], cnf.ONE); A1[i] = A0[i][:30] + [cnf.ZERO, A0[i][31]]
        else:
            # A[17], A[18], A[19] COMPLETELY FREE!
            A0[i] = cnf.vec(); A1[i] = cnf.vec()

    for i in range(11, 25):
        if i in (11, 22) or (i == 18 and dE18_zero):
            E0[i] = cnf.vec(); E1[i] = E0[i]
        elif i == 12:
            E0[i] = cnf.vec()
            if is_b31: E1[i] = E0[i][:31] + [-E0[i][31]]
            else: cnf.eq_bit(E0[i][30], cnf.ZERO); E1[i] = E0[i][:30] + [cnf.ONE, E0[i][31]]
        elif i in (13, 14, 15, 16):
            E0[i], E1[i] = pin_fn(cnf, lf["xE"][i], lf["dE"][i])
        elif i == 23:
            E0[i], E1[i] = pin_fn(cnf, xE23_val, dE23_val)
        elif i == 24:
            E0[i], E1[i] = pin_fn(cnf, xE24_val, dE24_val)
        else:
            # E[17], (E[18] if not zero), E[19], E[20], E[21] COMPLETELY FREE!!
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
    sp16 = h20.compute_lin_spec(h20.DW16, 0x11002000, s1, (-dw11)&M) if is_b31 else None
    sp12 = h20.compute_lin_spec(h20.DW12, 0x00205000, s0, (-dw11)&M) if is_b31 else None
    for r in range(11, 18):
        i = r + 4
        if r in inc_w:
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
            if r == 11: c22.diff_eq(cnf, [(E0[i],E1[i])], [e22.fold_S1_pair(cnf,E0[i-1],E1[i-1],True), e22.fold_CH_pair(cnf,E0[i-1],E0[i-2],E0[i-3],E1[i-1],E1[i-2],E1[i-3],True)], dW[11])
            else: c22.diff_eq(cnf, [(E0[i],E1[i])], [(A0[i-4],A1[i-4]),(E0[i-4],E1[i-4]), e22.fold_S1_pair(cnf,E0[i-1],E1[i-1],True), e22.fold_CH_pair(cnf,E0[i-1],E0[i-2],E0[i-3],E1[i-1],E1[i-2],E1[i-3],True)], dW[r])

    # Exact r=18, 19, 20, 21 tail equations (ALL dW[18..21] == 0!!):
    # r=18: dE[22]=0, dA[22]=dA22_val (A[21] has dA[21]=0 so dS0(A[21])=0!)
    c22.diff_eq(cnf, [(A0[18], A1[18]), (E0[18], E1[18]),
                      e22.fold_S1_pair(cnf, E0[21], E1[21], True),
                      e22.fold_CH_pair(cnf, E0[21], E0[20], E0[19], E1[21], E1[20], E1[19], True)], [], 0)
    c22.diff_eq(cnf, [e22.fold_MAJ_pair(cnf, A0[21], A0[20], A0[19], A1[21], A1[20], A1[19], True)], [(A0[18], A1[18])], dA22_val)
    # r=19: dE[23]=dE23_val, dA[23]=0 (dT1[23] = dE[23] - dA[19], dT2[23] = dS0(A[22]) + dMAJ(A[22], A[21], A[20]) = -dT1[23] = dA[19] - dE[23])
    c22.diff_eq(cnf, [(A0[19], A1[19]), (E0[19], E1[19]),
                      e22.fold_CH_pair(cnf, E0[22], E0[21], E0[20], E1[22], E1[21], E1[20], True)], [], dE23_val)
    c22.diff_eq(cnf, [e22.fold_S0_pair(cnf, A0[22], A1[22], True),
                      e22.fold_MAJ_pair(cnf, A0[22], A0[21], A0[20], A1[22], A1[21], A1[20], True),
                      (E0[23], E1[23])], [(A0[19], A1[19])], 0)
    # r=20: dE[24]=dE24_val, dA[24]=0 (and dA[20]=dE24_val so dT1[24] = dE[24]-dA[20] = 0 -> E[20]+S1(E23)+CH(E23,E22,E21)=0!)
    c22.diff_eq(cnf, [(E0[20], E1[20]),
                      e22.fold_S1_pair(cnf, E0[23], E1[23], True),
                      e22.fold_CH_pair(cnf, E0[23], E0[22], E0[21], E1[23], E1[22], E1[21], True)], [], 0)
    # r=21: dE[25]=0, dA[25]=0, dA[21]=0 -> dE[21] + dS1(E24) + dCH(E24, E23, E22) == 0!!
    c22.diff_eq(cnf, [(E0[21], E1[21]),
                      e22.fold_S1_pair(cnf, E0[24], E1[24], True),
                      e22.fold_CH_pair(cnf, E0[24], E0[23], E0[22], E1[24], E1[23], E1[22], True)], [], 0)

    # Sparsity bounds on E[21] (and optional E[19], E[20])!
    if hw17_max is not None:
        a16.hw_bound(cnf, E0[21], E1[21], hw17_max)
    if pin_E19_20_hw is not None:
        a16.hw_bound(cnf, E0[19], E1[19], pin_E19_20_hw[0])
        a16.hw_bound(cnf, E0[20], E1[20], pin_E19_20_hw[1])
    return cnf, A0, A1, E0, E1

def main():
    dirp = os.path.dirname(os.path.abspath(__file__))
    v3_f = g24.load_v3_fronts(os.path.join(dirp, "v3_19g_frontiers.txt"))
    b_f = d24.load_fronts(os.path.join(dirp, "b31_24e_frontiers.txt"))
    # Exact 2*V2 Left Frontier (all words shifted left by 1 bit from V2!):
    lf_2v2 = dict(
        par=0, dw11=0x0c03b9a8,
        dA={13: (2*v3_f[0]["dA"][13])&M, 16: (2*v3_f[0]["dA"][16])&M},
        xA={13: (2*v3_f[0]["xA"][13])&M, 16: (2*v3_f[0]["xA"][16])&M},
        dE={i: (2*v3_f[0]["dE"][i])&M for i in (13,14,15,16)},
        xE={i: (2*v3_f[0]["xE"][i])&M for i in (13,14,15,16)},
    )
    # Pick sparsest Parity-1 b31 front (lowest hw(xA16)+hw(xE16))!
    p1_fronts = sorted([f for f in b_f if f["par"] == 1],
                       key=lambda f: bin(f["xA"][16]).count("1") + bin(f["xE"][16]).count("1"))
    f_p1_sparse = p1_fronts[0]
    print(f"Sparsest b31 P1 front: dw11={f_p1_sparse['dw11']:08x} hw(A16)={bin(f_p1_sparse['xA'][16]).count('1')} hw(E16)={bin(f_p1_sparse['xE'][16]).count('1')}", flush=True)

    TOUT = 90
    jobs = [
        (0, "V2 SELF-TEST (L=V2, dE18=0, hw17<=8)",     False, v3_f[0],     8, True,  (2,2), (),  False, 101),
        (1, "V3 KILLSHOT (L=V2, dE18=0, hw17<=7)",      False, v3_f[0],     7, True,  (2,2), (),  False, 102),
        (2, "V3 KILLSHOT (L=V2, dE18=free, hw17<=7)",   False, v3_f[0],     7, False, (2,2), (),  False, 103),
        (3, "V3 KILLSHOT (L=V2, dE18=free, hw17<=6)",   False, v3_f[0],     6, False, (2,2), (),  False, 104),
        (4, "b31 2*V2 (L=2V2, dE18=0, hw17<=8)",        True,  lf_2v2,      8, True,  (2,2), (),  False, 201),
        (5, "b31 2*V2 (L=2V2, dE18=0, hw17<=8 alt23)",  True,  lf_2v2,      8, True,  (2,2), (),  True,  202),
        (6, "b31 P1-sparse (dE18=0, hw17<=8)",          True,  f_p1_sparse, 8, True,  (2,2), (),  False, 203),
        (7, "b31 P1-sparse (dE18=0, hw17<=8 alt23)",    True,  f_p1_sparse, 8, True,  (2,2), (),  True,  204),
    ]
    ST = {10: "*** CONCRETE_AE_SAT!! ***", 20: "UNSAT"}
    print(f"=== [25e] PIN(L_front) + FREE(R_tail r=18..21) CONCRETE KILLSHOT (tout={TOUT}s) ===", flush=True)
    def run_j(j):
        wid, name, is_b31, lf, hw17, z18, h1920, inc_w, alt23, seed = j
        cnf, A0, A1, E0, E1 = build_pinL_freeR(is_b31, lf, hw17, z18, h1920, inc_w, alt23)
        rc, dt, vals = k22.run_cadical_opts(cnf, [], seed, TOUT, f"25e_{wid}")
        extra = ""
        if rc == 10:
            cA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(10, 22)}
            cA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(10, 22)}
            cE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
            cE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
            h17 = bin(cE0[21]^cE1[21]).count("1")
            h16 = bin(cE0[20]^cE1[20]).count("1")
            h15 = bin(cE0[19]^cE1[19]).count("1")
            h14 = bin(cE0[18]^cE1[18]).count("1")
            extra = f" | hw(E21..18)=({h17},{h16},{h15},{h14}) xE21={cE0[21]^cE1[21]:08x} xE20={cE0[20]^cE1[20]:08x} xE19={cE0[19]^cE1[19]:08x}"
            with open(os.path.join(dirp, f"r39_25e_SAT_{wid}.txt"), "w") as fp:
                fp.write(f"# {name}{extra}\n")
                fp.write("A0 " + " ".join(f"{i}:{cA0[i]:08x}" for i in range(10,22)) + "\n")
                fp.write("A1 " + " ".join(f"{i}:{cA1[i]:08x}" for i in range(10,22)) + "\n")
                fp.write("E0 " + " ".join(f"{i}:{cE0[i]:08x}" for i in range(11,22)) + "\n")
                fp.write("E1 " + " ".join(f"{i}:{cE1[i]:08x}" for i in range(11,22)) + "\n")
        return f"  [w{wid}] {name:44s}: {ST.get(rc,'TO'):25s} in {dt:5.2f}s (cl={len(cnf.cl)}){extra}"

    with ThreadPoolExecutor(max_workers=8) as ex:
        for f in as_completed([ex.submit(run_j, j) for j in jobs]):
            print(f.result(), flush=True)

if __name__ == "__main__":
    main()
