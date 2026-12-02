#!/usr/bin/env python3
"""exp_r39_22h_b31_S1_PLUS_AE_AND_SPLIT.py — Surgical Follow-Up to 22g's X-Ray Breakthrough!

22g's 13.7s X-ray proved:
  - Stage 1 solves full 14-round r=8..21 b=31 in 10.49s!
  - On that Stage-1 trail: W_11_12_16_17_ONLY is SAT in 0.26s, AE_11..16_LEFT+W11..12 is SAT in 0.53s!
  - ONLY the 6 right-half concrete A-E links (idx=16..21) caused S2_UNSAT in 0.15s!

Here on 4 Apple M3 Performance cores:
  - Cores 0, 1, 2: Inject ONLY the 6 right-half concrete A-E links (idx=16..21) into bit-folded
    Stage 1 (~72K clauses, ZERO W[11,12,16,17] carry bloat!) -> on SAT, hand directly to Stage 2
    (where W[11,12,16,17] + AE_11..15 already solved in 0.26-0.53s!!)!
  - Core 3: Fast X-ray of why Split-Half (LH -> [w0]) hit 0.06s UNSAT (free A16/E16 vs free [w0]
    right diffs -> compact ~45K-clause Left-First r=12..21 concrete solver!).
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_16a_v3_unpinned_bridge as a16
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20l_b31_2v2_FULL_SFS as l20
import exp_r39_20m_b31_SFS_BREAKTHROUGH as m20
import exp_r39_22c_mns_gc_sat as c22
import exp_r39_22e_b31_SPARSE_BREAKTHROUGH as e22
import exp_r39_22f_b31_GOLDILOCKS_SOLVE as f22

M = b13.M
K = h20.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

def build_s1_plus_ae_right(allow_A, allow_E, dw11, hw17_max=8, ae_lo=16):
    """Bit-folded Stage 1 + ONLY concrete A-E links for idx=ae_lo..21!"""
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    a_lo = 10 if ae_lo >= 14 else 7
    for i in range(a_lo, 23):
        A0[i] = cnf.vec()
        if i <= 11 or i in (14, 15, 21): A1[i] = A0[i]
        elif i in (12, 22): A1[i] = A0[i][:31] + [-A0[i][31]]
        elif i == 20:
            m20 = allow_A.get(20, 0x0a020000)
            A1[i] = [cnf.var() if ((m20 >> b) & 1) else A0[i][b] for b in range(32)]
            c22.diff_eq(cnf, [(A0[i], A1[i])], [], 0xf9fe0000)
        else:
            m = allow_A.get(i, M)
            A1[i] = [cnf.var() if ((m >> b) & 1) else A0[i][b] for b in range(32)]
    for i in range(11, 25):
        E0[i] = cnf.vec()
        if i in (11, 18, 22): E1[i] = E0[i]
        elif i == 12: E1[i] = E0[i][:31] + [-E0[i][31]]
        elif i == 23: E1[i] = h20.make_xor_twin_mod(cnf, E0[i], 0x00100040, 0xfff00040)
        elif i == 24: E1[i] = h20.make_xor_twin_mod(cnf, E0[i], 0x06020000, 0xf9fe0000)
        else:
            m = allow_E.get(i, M)
            E1[i] = [cnf.var() if ((m >> b) & 1) else E0[i][b] for b in range(32)]

    dW = {9: h20.DW9, 10: h20.DW10, 11: dw11, 12: h20.DW12, 13: 0, 14: 0, 15: 0, 16: h20.DW16, 17: h20.DW17}

    # A-E links: concrete for idx in ae_lo..21, pure-diff for idx < ae_lo and idx == 22..23!
    for r in range(9, 20):
        i = r + 4
        if ae_lo <= i <= 21:
            s0_0, s0_1 = e22.fold_S0_pair(cnf, A0[i-1], A1[i-1], False)
            mj_0, mj_1 = e22.fold_MAJ_pair(cnf, A0[i-1], A0[i-2], A0[i-3], A1[i-1], A1[i-2], A1[i-3], False)
            t2_0 = cnf.add2(s0_0, mj_0)
            t2_1 = t2_0 if (s0_0 == s0_1 and mj_0 == mj_1) else cnf.add2(s0_1, mj_1)
            cnf.eq32(cnf.add2(E0[i], t2_0), cnf.add2(A0[i-4], A0[i]))
            cnf.eq32(cnf.add2(E1[i], t2_1), cnf.add2(A1[i-4], A1[i]))
        elif i <= 22:
            s0p = e22.fold_S0_pair(cnf, A0[i-1], A1[i-1], True)
            mjp = e22.fold_MAJ_pair(cnf, A0[i-1], A0[i-2], A0[i-3], A1[i-1], A1[i-2], A1[i-3], True)
            pos = [(E0[i], E1[i]), s0p, mjp]
            neg = [(A0[i], A1[i])] + ([(A0[i-4], A1[i-4])] if i - 4 >= 12 else [])
            c22.diff_eq(cnf, pos, neg, 0)
        elif i == 23:
            s0p = e22.fold_S0_pair(cnf, A0[22], A1[22], True)
            mjp = e22.fold_MAJ_pair(cnf, A0[22], A0[21], A0[20], A1[22], A1[21], A1[20], True)
            c22.diff_eq(cnf, [(E0[23], E1[23]), s0p, mjp], [(A0[19], A1[19])], 0)

    # Pure-diff E-updates for ALL rounds r=9..21 (ZERO concrete W[11,12,16,17] carry bloat!)
    for r in range(9, 22):
        i = r + 4
        if r == 9:
            c22.diff_eq(cnf, [(E0[13], E1[13])], [e22.fold_S1_pair(cnf, E0[12], E1[12], True)], dW[9])
        elif r == 10:
            c22.diff_eq(cnf, [(E0[14], E1[14])],
                        [e22.fold_S1_pair(cnf, E0[13], E1[13], True),
                         e22.fold_CH_pair(cnf, E0[13], E0[12], E0[11], E1[13], E1[12], E1[11], True)], dW[10])
        elif r <= 18:
            neg = [e22.fold_S1_pair(cnf, E0[i-1], E1[i-1], True),
                   e22.fold_CH_pair(cnf, E0[i-1], E0[i-2], E0[i-3], E1[i-1], E1[i-2], E1[i-3], True)]
            if i - 4 >= 12: neg.extend([(A0[i-4], A1[i-4]), (E0[i-4], E1[i-4])])
            c22.diff_eq(cnf, [(E0[i], E1[i])], neg, dW.get(r, 0))
        elif r == 19:
            c22.diff_eq(cnf, [(E0[23], E1[23])],
                        [(A0[19], A1[19]), (E0[19], E1[19]),
                         e22.fold_CH_pair(cnf, E0[22], E0[21], E0[20], E1[22], E1[21], E1[20], True)], 0)
        elif r == 20:
            c22.diff_eq(cnf, [],
                        [(E0[20], E1[20]), e22.fold_S1_pair(cnf, E0[23], E1[23], True),
                         e22.fold_CH_pair(cnf, E0[23], E0[22], E0[21], E1[23], E1[22], E1[21], True)], 0)
        elif r == 21:
            c22.diff_eq(cnf, [(E0[21], E1[21]), e22.fold_S1_pair(cnf, E0[24], E1[24], True),
                              e22.fold_CH_pair(cnf, E0[24], E0[23], E0[22], E1[24], E1[23], E1[22], True)], [], 0)

    if hw17_max is not None:
        a16.hw_bound(cnf, E0[21], E1[21], hw17_max)
    return cnf, A0, A1, E0, E1

def run_s1_ae_worker(wid, tag, allow_A, allow_E, dw11, ds0_11, ae_lo, seed, tout):
    cnf1, A0_1, A1_1, E0_1, E1_1 = build_s1_plus_ae_right(allow_A, allow_E, dw11, 8, ae_lo)
    print(f"  [w{wid}] {tag} S1+AE({ae_lo}..21) built: v={cnf1.nv} cl={len(cnf1.cl)}", flush=True)
    t_start = time.time()
    it = 0
    while time.time() - t_start < tout - 5:
        it += 1
        rem = max(5, int(tout - (time.time() - t_start)))
        rc1, dt1, vals1 = f22.run_cadical_sat(cnf1, seed + it * 29, min(rem, 65), f"22h_s1_{wid}_{it}")
        if rc1 != 10:
            st1 = {20: "UNSAT"}.get(rc1, f"TO({rc1})")
            return f"  [w{wid}] {tag:34s}: it={it} S1+AE {st1} after {time.time()-t_start:.1f}s (cl={len(cnf1.cl)})", None
        sA0 = {i: l20.eval_vec(cnf1, A0_1[i], vals1) for i in A0_1}
        sA1 = {i: l20.eval_vec(cnf1, A1_1[i], vals1) for i in A1_1}
        sE0 = {i: l20.eval_vec(cnf1, E0_1[i], vals1) for i in E0_1}
        sE1 = {i: l20.eval_vec(cnf1, E1_1[i], vals1) for i in E1_1}
        hw15 = bin(sE0[19]^sE1[19]).count("1"); hw16 = bin(sE0[20]^sE1[20]).count("1"); hw17 = bin(sE0[21]^sE1[21]).count("1")
        print(f"    [w{wid} it={it}] S1+AE SAT!! in {dt1:.2f}s! hw15..17=({hw15},{hw16},{hw17}) xE17={sE0[21]^sE1[21]:08x} -> Stage 2 concrete!", flush=True)
        # Stage 2: exact concrete instantiation using Stage-1's EXACT (x, d)! (Already satisfies AE_16..21!)
        rc2, dt2, sol2 = c22.stage2_instantiate_concrete(sA0, sA1, sE0, sE1, dw11, ds0_11, tout=20, seed=seed+500+it, tag=f"22h_s2a_{wid}_{it}")
        st2 = {10: "CONCRETE_SAT!!", 20: "S2_UNSAT"}.get(rc2, f"S2_TO({rc2})")
        print(f"    [w{wid} it={it}]   S2-exact (all x,d): {st2} in {dt2:.2f}s", flush=True)
        if rc2 == 10 and sol2 is not None:
            cA0, cA1, cE0, cE1, cW0, cW1, obs_ds0, vmsg = sol2
            return (f"  [w{wid}] {tag:34s}: CONCRETE_SAT!! ({dt1:.1f}+{dt2:.1f}s) | {vmsg} hw17={hw17} W16={cW0[16]:08x} W17={cW0[17]:08x} ds0={obs_ds0:08x}",
                    (tag, dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1))
        # If S2-exact failed (say on W16/W17 carries), immediately try S2-exact with ds0_11=None AND S2 locking only right half A16..20, E16..21!
        if ds0_11 is not None:
            rc2b, dt2b, sol2b = c22.stage2_instantiate_concrete(sA0, sA1, sE0, sE1, dw11, None, tout=12, seed=seed+600+it, tag=f"22h_s2b_{wid}_{it}")
            print(f"    [w{wid} it={it}]   S2-exact (ds0=FREE): { {10:'CONCRETE_SAT!!',20:'S2_UNSAT'}.get(rc2b,f'TO({rc2b})') } in {dt2b:.2f}s", flush=True)
            if rc2b == 10 and sol2b is not None:
                cA0, cA1, cE0, cE1, cW0, cW1, obs_ds0, vmsg = sol2b
                return (f"  [w{wid}] {tag:34s}: CONCRETE_SAT(ds0free)!! ({dt1:.1f}+{dt2b:.1f}s) | {vmsg} hw17={hw17} W16={cW0[16]:08x} W17={cW0[17]:08x}",
                        (tag, dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1))
        # Block this Stage-1 solution on E[16..21] so next iteration finds a NEW AE-valid trail!
        blk = []
        for i in (16, 17, 19, 20, 21):
            for b in range(32):
                if E0_1[i][b] != E1_1[i][b]:
                    v0, v1 = (sE0[i] >> b) & 1, (sE1[i] >> b) & 1
                    blk.append(-E0_1[i][b] if v0 else E0_1[i][b])
                    blk.append(-E1_1[i][b] if v1 else E1_1[i][b])
        if blk: cnf1.cl.append(blk)
    return f"  [w{wid}] {tag:34s}: {it} iters in {time.time()-t_start:.1f}s (no concrete hit yet)", None

def run_split_xray():
    """Core 3: Fast X-ray of Split-Half 0.06s UNSAT + Left-First free-right r=12..21 solver!"""
    front, dt_lh = m20.harvest_2v2_left_frontier(l20.BEST_DS0_11, 101)
    fA0, fA1, fE0, fE1, fw11, ds0_11 = front
    lines = [f"  [w3 SPLIT-XRAY] Harvested LH seed=101 in {dt_lh:.2f}s"]
    XA = {i: h20.xA_R1[i] for i in range(12, 22)}
    XE = {i: h20.xE_R1[i] for i in range(12, 22)}

    def test_sh(label, free_16, free_right, fix_lh_upto, tout=25):
        cnf = b13.CNF()
        A0, A1, E0, E1 = {}, {}, {}, {}
        for i in range(12, 22):
            if i <= fix_lh_upto:
                A0[i] = cnf.const32(fA0[i]); A1[i] = cnf.const32(fA1[i])
                E0[i] = cnf.const32(fE0[i]); E1[i] = cnf.const32(fE1[i])
            else:
                A0[i] = cnf.vec(); E0[i] = cnf.vec()
                if i in (14, 15, 21): A1[i] = A0[i]
                elif i == 20:
                    m20_ = 0x0a020000
                    A1[i] = [cnf.var() if ((m20_>>b)&1) else A0[i][b] for b in range(32)]
                    c22.diff_eq(cnf, [(A0[i], A1[i])], [], 0xf9fe0000)
                elif not free_right and i in (18, 19):
                    m = f22.W0_xA[i]
                    A1[i] = [cnf.var() if ((m>>b)&1) else A0[i][b] for b in range(32)]
                    c22.diff_eq(cnf, [(A0[i], A1[i])], [], f22.W0_dA[i])
                elif i == 16 and not free_16:
                    m = c22.dilate(XA[16], 1, 0xF)
                    A1[i] = [cnf.var() if ((m>>b)&1) else A0[i][b] for b in range(32)]
                else:
                    m = c22.dilate(XA[i], 1, 0xF) if i in (18, 19) else M
                    A1[i] = [cnf.var() if ((m>>b)&1) else A0[i][b] for b in range(32)]

                if i == 18: E1[i] = E0[i]
                elif not free_right and i in (19, 20, 21):
                    m = f22.W0_xE[i]
                    E1[i] = [cnf.var() if ((m>>b)&1) else E0[i][b] for b in range(32)]
                    c22.diff_eq(cnf, [(E0[i], E1[i])], [], f22.W0_dE[i])
                elif i == 16 and not free_16:
                    m = c22.dilate(XE[16], 1, 0xF)
                    E1[i] = [cnf.var() if ((m>>b)&1) else E0[i][b] for b in range(32)]
                else:
                    m = c22.dilate(XE[i], 1, 0xF) if i in (19, 20) else M
                    E1[i] = [cnf.var() if ((m>>b)&1) else E0[i][b] for b in range(32)]

        for idx in range(16, 22):
            s0_0, s0_1 = e22.fold_S0_pair(cnf, A0[idx-1], A1[idx-1], False)
            mj_0, mj_1 = e22.fold_MAJ_pair(cnf, A0[idx-1], A0[idx-2], A0[idx-3], A1[idx-1], A1[idx-2], A1[idx-3], False)
            cnf.eq32(cnf.add2(E0[idx], cnf.add2(s0_0, mj_0)), cnf.add2(A0[idx-4], A0[idx]))
            cnf.eq32(cnf.add2(E1[idx], cnf.add2(s0_1, mj_1)), cnf.add2(A1[idx-4], A1[idx]))

        dw11 = l20.DW11_2V2
        sp16 = h20.compute_lin_spec(h20.DW16, 0x11002000, s1, (-dw11) & M)
        sp12 = h20.compute_lin_spec(h20.DW12, 0x00205000, s0, (-dw11) & M)
        W0, W1 = {}, {}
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
        if free_right:
            A0_22 = cnf.vec(); A1_22 = A0_22[:31] + [-A0_22[31]]
            E0_22 = cnf.vec(); E1_22 = E0_22
            E0_23 = cnf.vec(); E1_23 = h20.make_xor_twin_mod(cnf, E0_23, 0x00100040, 0xfff00040)
            E0_24 = cnf.vec(); E1_24 = h20.make_xor_twin_mod(cnf, E0_24, 0x06020000, 0xf9fe0000)
            c22.diff_eq(cnf, [(E0_23, E1_23), e22.fold_S0_pair(cnf, A0_22, A1_22, True),
                              e22.fold_MAJ_pair(cnf, A0_22, A0[21], A0[20], A1_22, A1[21], A1[20], True)], [(A0[19], A1[19])], 0)
            c22.diff_eq(cnf, [(E0_23, E1_23)], [(A0[19], A1[19]), (E0[19], E1[19]), e22.fold_CH_pair(cnf, E0_22, E0[21], E0[20], E1_22, E1[21], E1[20], True)], 0)
            c22.diff_eq(cnf, [], [(E0[20], E1[20]), e22.fold_S1_pair(cnf, E0_23, E1_23, True), e22.fold_CH_pair(cnf, E0_23, E0_22, E0[21], E1_23, E1_22, E1[21], True)], 0)
            c22.diff_eq(cnf, [(E0[21], E1[21]), e22.fold_S1_pair(cnf, E0_24, E1_24, True), e22.fold_CH_pair(cnf, E0_24, E0_23, E0_22, E1_24, E1_23, E1_22, True)], [], 0)
            a16.hw_bound(cnf, E0[21], E1[21], 8)
        rc, dt, vals = f22.run_cadical_sat(cnf, 777, tout, f"sh_{label}")
        st = {10: "CONCRETE_SAT!!", 20: "UNSAT"}.get(rc, f"TO({rc})")
        lines.append(f"    [SH] {label:32s}: {st:14s} in {dt:5.2f}s (cl={len(cnf.cl)})")
        if rc == 10 and fix_lh_upto == 15:
            cA0 = {i: (fA0[i] if i < 16 else l20.eval_vec(cnf, A0[i], vals)) for i in range(7, 22)}
            cA1 = {i: (fA1[i] if i < 16 else l20.eval_vec(cnf, A1[i], vals)) for i in range(7, 22)}
            cE0 = {i: (fE0[i] if i < 16 else l20.eval_vec(cnf, E0[i], vals)) for i in range(11, 22)}
            cE1 = {i: (fE1[i] if i < 16 else l20.eval_vec(cnf, E1[i], vals)) for i in range(11, 22)}
            cW0 = {11: fw11, **{r: l20.eval_vec(cnf, W0[r], vals) for r in W0}}
            cW1 = {11: (fw11 + dw11) & M, **{r: l20.eval_vec(cnf, W1[r], vals) for r in W1}}
            ok, vmsg = l20.verify_full(cA0, cA1, cE0, cE1, dw11, ds0_11)
            lines.append(f"         >>> VERIFY={ok}({vmsg}) W16={cW0[16]:08x} W17={cW0[17]:08x} hw17={bin(cE0[21]^cE1[21]).count('1')}")
            if ok: return (label, dw11, ds0_11, cA0, cA1, cE0, cE1, cW0, cW1)
        return None

    sol = test_sh("free_A16E16_keep_w0",    True,  False, 15, 20)
    if sol is None: sol = test_sh("free_right_keep_LH15",   True,  True,  15, 45)
    return "\n".join(lines), sol

def main():
    XA = {i: h20.xA_R1[i] for i in range(12, 22)}
    XE = {i: h20.xE_R1[i] for i in range(12, 22)}
    wA = 0x0000000F | S0(1) | S0(2)
    wE = 0x0000000F | S1(1) | S1(2)
    A_tight = {13: c22.dilate(XA[13], 1, 0x7), 16: c22.dilate(XA[16], 1, 0xF), 17: M, 18: c22.dilate(XA[18], 1, 0x3), 19: c22.dilate(XA[19], 1, 0x3), 20: 0x0a020000}
    E_tight = {13: c22.dilate(XE[13], 1, 0x7), 14: M, 15: c22.dilate(XE[15], 1, 0xF), 16: c22.dilate(XE[16], 1, 0xF), 17: M, 19: c22.dilate(XE[19], 1, 0x7), 20: c22.dilate(XE[20], 1, 0x7), 21: M}
    A_wide = {13: c22.dilate(XA[13], 1, 0x7), 16: c22.dilate(XA[16], 1, wA), 17: M, 18: c22.dilate(XA[18], 1, 0xF), 19: c22.dilate(XA[19], 1, 0xF), 20: 0x0a020000}
    E_wide = {13: c22.dilate(XE[13], 1, 0x7), 14: M, 15: c22.dilate(XE[15], 1, wE), 16: c22.dilate(XE[16], 1, wE), 17: M, 19: c22.dilate(XE[19], 1, wE), 20: c22.dilate(XE[20], 1, wE), 21: M}

    print("=== [22h] 4-P-CORE S1+AE_RIGHT(16..21) -> S2 + SPLIT-HALF XRAY (90s) ===", flush=True)
    t0 = time.time()
    hits = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        futs = [
            ex.submit(run_s1_ae_worker, 0, "wide  2*V2    AE(16..21)", A_wide,  E_wide,  l20.DW11_2V2, l20.BEST_DS0_11, 16, 101, 90),
            ex.submit(run_s1_ae_worker, 1, "tight 2*V2    AE(16..21)", A_tight, E_tight, l20.DW11_2V2, l20.BEST_DS0_11, 16, 202, 90),
            ex.submit(run_s1_ae_worker, 2, "wide 0c03b558 AE(16..21)", A_wide,  E_wide,  0x0c03b558,   0xbffe7cc1,      16, 303, 90),
            ex.submit(run_split_xray),
        ]
        for fut in futs:
            msg, sol = fut.result()
            print(msg, flush=True)
            if sol is not None: hits.append(sol)
    print(f"\n[22h] Done in {time.time()-t0:.2f}s | CONCRETE FULL-FORWARD VERIFIED b=31 HITS = {len(hits)}")
    if hits:
        outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_22h_CONCRETE_BREAKTHROUGH.txt")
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
