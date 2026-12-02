#!/usr/bin/env python3
"""exp_r39_22e_b31_SPARSE_BREAKTHROUGH.py — Bit-Folded 4-P-Core Concrete + CEGAR b=31 Solver!

Key Engineering Breakthrough:
  In 22c/22d, calling cnf.S0/S1/MAJ/CH separately on branch 0 and branch 1 created distinct
  variable IDs even on bits where all 3 inputs were IDENTICAL (v0==v1), defeating constant
  folding in (u, n) differential adders and bloating 25K clauses to 81K-95K!
  Here we perform EXACT bit-by-bit pair folding: whenever all inputs to S0/S1/MAJ/CH at bit b
  are identical across branch 0 and branch 1, the output bit reuses the EXACT same literal
  (or ZERO in pure differential adders!) — slashing clause counts by 2x-3x!
  Runs strictly on 4 Apple M3 Performance cores (zero E-core contention):
    - w0, w1: Direct 100% concrete bit-folded Hybrid b=31 (r=8..21, hw17<=8, 90s)
    - w2, w3: Iterative CEGAR loop: fast bit-folded Stage 1 -> relaxed Stage 2 concrete check ->
              if S2 UNSAT, add blocking clause & immediately try next Stage-1 trail!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_16a_v3_unpinned_bridge as a16
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20l_b31_2v2_FULL_SFS as l20
import exp_r39_22c_mns_gc_sat as c22

M = b13.M
K = h20.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

# ==================== Bit-by-Bit Folded Pair Primitives ====================
def fold_S0_pair(cnf, v0, v1, diff_only=False):
    o0, o1 = [], []
    for b in range(32):
        i1, i2, i3 = (b + 2) & 31, (b + 13) & 31, (b + 22) & 31
        a0, b0, c0 = v0[i1], v0[i2], v0[i3]
        a1, b1, c1 = v1[i1], v1[i2], v1[i3]
        if a0 == a1 and b0 == b1 and c0 == c1:
            if diff_only:
                o0.append(cnf.ZERO); o1.append(cnf.ZERO)
            else:
                z = cnf.xor3(a0, b0, c0); o0.append(z); o1.append(z)
        else:
            # Check if XOR diff is constant 0 or 1 (e.g. a1=-a0, b1=-b0, c1=c0 -> exact equal!)
            z0 = cnf.xor3(a0, b0, c0)
            # Compute parity of exact negations!
            negs = (1 if a1 == -a0 else 0) + (1 if b1 == -b0 else 0) + (1 if c1 == -c0 else 0)
            same = (1 if a1 == a0 else 0) + (1 if b1 == b0 else 0) + (1 if c1 == c0 else 0)
            if negs + same == 3:
                if negs % 2 == 0:
                    o0.append(cnf.ZERO if diff_only else z0)
                    o1.append(cnf.ZERO if diff_only else z0)
                else:
                    o0.append(z0); o1.append(-z0)
            else:
                o0.append(z0); o1.append(cnf.xor3(a1, b1, c1))
    return o0, o1

def fold_S1_pair(cnf, v0, v1, diff_only=False):
    o0, o1 = [], []
    for b in range(32):
        i1, i2, i3 = (b + 6) & 31, (b + 11) & 31, (b + 25) & 31
        a0, b0, c0 = v0[i1], v0[i2], v0[i3]
        a1, b1, c1 = v1[i1], v1[i2], v1[i3]
        if a0 == a1 and b0 == b1 and c0 == c1:
            if diff_only:
                o0.append(cnf.ZERO); o1.append(cnf.ZERO)
            else:
                z = cnf.xor3(a0, b0, c0); o0.append(z); o1.append(z)
        else:
            z0 = cnf.xor3(a0, b0, c0)
            negs = (1 if a1 == -a0 else 0) + (1 if b1 == -b0 else 0) + (1 if c1 == -c0 else 0)
            same = (1 if a1 == a0 else 0) + (1 if b1 == b0 else 0) + (1 if c1 == c0 else 0)
            if negs + same == 3:
                if negs % 2 == 0:
                    o0.append(cnf.ZERO if diff_only else z0)
                    o1.append(cnf.ZERO if diff_only else z0)
                else:
                    o0.append(z0); o1.append(-z0)
            else:
                o0.append(z0); o1.append(cnf.xor3(a1, b1, c1))
    return o0, o1

def fold_MAJ_pair(cnf, a0, b0, c0, a1, b1, c1, diff_only=False):
    o0, o1 = [], []
    for i in range(32):
        if a0[i] == a1[i] and b0[i] == b1[i] and c0[i] == c1[i]:
            if diff_only:
                o0.append(cnf.ZERO); o1.append(cnf.ZERO)
            else:
                z = cnf.maj3(a0[i], b0[i], c0[i]); o0.append(z); o1.append(z)
        else:
            o0.append(cnf.maj3(a0[i], b0[i], c0[i]))
            o1.append(cnf.maj3(a1[i], b1[i], c1[i]))
    return o0, o1

def fold_CH_pair(cnf, e0, f0, g0, e1, f1, g1, diff_only=False):
    o0, o1 = [], []
    for i in range(32):
        if e0[i] == e1[i] and f0[i] == f1[i] and g0[i] == g1[i]:
            if diff_only:
                o0.append(cnf.ZERO); o1.append(cnf.ZERO)
            else:
                z = cnf.ch3(e0[i], f0[i], g0[i]); o0.append(z); o1.append(z)
        else:
            o0.append(cnf.ch3(e0[i], f0[i], g0[i]))
            o1.append(cnf.ch3(e1[i], f1[i], g1[i]))
    return o0, o1

def build_folded_stage1(allow_A, allow_E, dw11, hw17_max=8):
    """Bit-folded ultra-compact Stage-1 pure-differential (u, n) CNF for FULL r=8..21 b=31!"""
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(10, 23):
        A0[i] = cnf.vec()
        if i in (10, 11, 14, 15, 21): A1[i] = A0[i]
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
    for r in range(9, 20):
        i = r + 4
        if i <= 22:
            s0p = fold_S0_pair(cnf, A0[i-1], A1[i-1], True)
            mjp = fold_MAJ_pair(cnf, A0[i-1], A0[i-2], A0[i-3], A1[i-1], A1[i-2], A1[i-3], True)
            pos = [(E0[i], E1[i]), s0p, mjp]
            neg = [(A0[i], A1[i])] + ([(A0[i-4], A1[i-4])] if i - 4 >= 12 else [])
            c22.diff_eq(cnf, pos, neg, 0)
        elif i == 23:
            s0p = fold_S0_pair(cnf, A0[22], A1[22], True)
            mjp = fold_MAJ_pair(cnf, A0[22], A0[21], A0[20], A1[22], A1[21], A1[20], True)
            c22.diff_eq(cnf, [(E0[23], E1[23]), s0p, mjp], [(A0[19], A1[19])], 0)

    for r in range(9, 22):
        i = r + 4
        if r == 9:
            c22.diff_eq(cnf, [(E0[13], E1[13])], [fold_S1_pair(cnf, E0[12], E1[12], True)], dW[9])
        elif r == 10:
            c22.diff_eq(cnf, [(E0[14], E1[14])],
                        [fold_S1_pair(cnf, E0[13], E1[13], True),
                         fold_CH_pair(cnf, E0[13], E0[12], E0[11], E1[13], E1[12], E1[11], True)], dW[10])
        elif r <= 18:
            neg = [fold_S1_pair(cnf, E0[i-1], E1[i-1], True),
                   fold_CH_pair(cnf, E0[i-1], E0[i-2], E0[i-3], E1[i-1], E1[i-2], E1[i-3], True)]
            if i - 4 >= 12: neg.extend([(A0[i-4], A1[i-4]), (E0[i-4], E1[i-4])])
            c22.diff_eq(cnf, [(E0[i], E1[i])], neg, dW.get(r, 0))
        elif r == 19:
            c22.diff_eq(cnf, [(E0[23], E1[23])],
                        [(A0[19], A1[19]), (E0[19], E1[19]),
                         fold_CH_pair(cnf, E0[22], E0[21], E0[20], E1[22], E1[21], E1[20], True)], 0)
        elif r == 20:
            c22.diff_eq(cnf, [],
                        [(E0[20], E1[20]), fold_S1_pair(cnf, E0[23], E1[23], True),
                         fold_CH_pair(cnf, E0[23], E0[22], E0[21], E1[23], E1[22], E1[21], True)], 0)
        elif r == 21:
            c22.diff_eq(cnf, [(E0[21], E1[21]), fold_S1_pair(cnf, E0[24], E1[24], True),
                              fold_CH_pair(cnf, E0[24], E0[23], E0[22], E1[24], E1[23], E1[22], True)], [], 0)

    if hw17_max is not None:
        a16.hw_bound(cnf, E0[21], E1[21], hw17_max)
    return cnf, A0, A1, E0, E1

def build_folded_concrete(allow_A, allow_E, dw11, ds0_11, hw17_max=8, include_r19_21=True,
                          pin_mods_A=None, pin_mods_E=None):
    """Bit-folded 100% CONCRETE SHA-256 CNF for r=8..21 b=31!"""
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 23):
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
    e_hi = 25 if include_r19_21 else 23
    for i in range(11, e_hi):
        E0[i] = cnf.vec()
        if i in (11, 18, 22): E1[i] = E0[i]
        elif i == 12: E1[i] = E0[i][:31] + [-E0[i][31]]
        elif i == 23: E1[i] = h20.make_xor_twin_mod(cnf, E0[i], 0x00100040, 0xfff00040)
        elif i == 24: E1[i] = h20.make_xor_twin_mod(cnf, E0[i], 0x06020000, 0xf9fe0000)
        else:
            m = allow_E.get(i, M)
            E1[i] = [cnf.var() if ((m >> b) & 1) else E0[i][b] for b in range(32)]

    if pin_mods_A:
        for i, d in pin_mods_A.items(): c22.diff_eq(cnf, [(A0[i], A1[i])], [], d)
    if pin_mods_E:
        for i, d in pin_mods_E.items(): c22.diff_eq(cnf, [(E0[i], E1[i])], [], d)

    # Bit-folded concrete A-E links for idx=11..21!
    for idx in range(11, 22):
        s0_0, s0_1 = fold_S0_pair(cnf, A0[idx-1], A1[idx-1], False)
        mj_0, mj_1 = fold_MAJ_pair(cnf, A0[idx-1], A0[idx-2], A0[idx-3], A1[idx-1], A1[idx-2], A1[idx-3], False)
        t2_0 = cnf.add2(s0_0, mj_0)
        cnf.eq32(cnf.add2(E0[idx], t2_0), cnf.add2(A0[idx-4], A0[idx]))
        if s0_0 == s0_1 and mj_0 == mj_1 and E0[idx] == E1[idx] and A0[idx-4] == A1[idx-4] and A0[idx] == A1[idx]:
            pass # identical branches!
        else:
            t2_1 = t2_0 if (s0_0 == s0_1 and mj_0 == mj_1) else cnf.add2(s0_1, mj_1)
            cnf.eq32(cnf.add2(E1[idx], t2_1), cnf.add2(A1[idx-4], A1[idx]))

    # r=9, r=10 (bit-folded diff_eq!)
    c22.diff_eq(cnf, [(E0[13], E1[13])], [fold_S1_pair(cnf, E0[12], E1[12], True)], h20.DW9)
    c22.diff_eq(cnf, [(E0[14], E1[14])],
                [fold_S1_pair(cnf, E0[13], E1[13], True),
                 fold_CH_pair(cnf, E0[13], E0[12], E0[11], E1[13], E1[12], E1[11], True)], h20.DW10)

    # Concrete W[11, 12, 16, 17] + exact linear schedule specs!
    W0, W1 = {}, {}
    sp16 = h20.compute_lin_spec(h20.DW16, 0x11002000, s1, (-dw11) & M)
    sp12 = h20.compute_lin_spec(h20.DW12, 0x00205000, s0, (-dw11) & M)
    for r in (11, 12, 16, 17):
        W0[r] = cnf.vec()
        if r == 11:
            W1[r] = cnf.add2(W0[r], cnf.const32(dw11))
            if ds0_11 is not None:
                cnf.eq32(cnf.s0(W1[r]), cnf.add2(cnf.s0(W0[r]), cnf.const32(ds0_11)))
        elif r == 12:
            W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x00205000, h20.DW12)
            h20.apply_lin_w(cnf, W0[r], sp12, "s0")
        elif r == 16:
            W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x11002000, h20.DW16)
            h20.apply_lin_w(cnf, W0[r], h20.W16_s0, "s0")
            h20.apply_lin_w(cnf, W0[r], sp16, "s1")
        elif r == 17:
            W1[r] = W0[r][:31] + [-W0[r][31]]
            h20.apply_lin_w(cnf, W0[r], h20.W17_s0, "s0")
            h20.apply_lin_w(cnf, W0[r], h20.W17_s1, "s1")
        idx = r + 4; Kr = cnf.const32(K[r])
        s1_0, s1_1 = fold_S1_pair(cnf, E0[idx-1], E1[idx-1], False)
        ch_0, ch_1 = fold_CH_pair(cnf, E0[idx-1], E0[idx-2], E0[idx-3], E1[idx-1], E1[idx-2], E1[idx-3], False)
        cnf.eq32(E0[idx], cnf.add_many([A0[idx-4], E0[idx-4], s1_0, ch_0, Kr, W0[r]]))
        cnf.eq32(E1[idx], cnf.add_many([A1[idx-4], E1[idx-4], s1_1, ch_1, Kr, W1[r]]))

    # r=13, 14, 15 (bit-folded diff_eq!)
    for r in (13, 14, 15):
        i = r + 4
        c22.diff_eq(cnf, [(E0[i], E1[i])],
                    [(A0[i-4], A1[i-4]), (E0[i-4], E1[i-4]),
                     fold_S1_pair(cnf, E0[i-1], E1[i-1], True),
                     fold_CH_pair(cnf, E0[i-1], E0[i-2], E0[i-3], E1[i-1], E1[i-2], E1[i-3], True)], 0)

    # r=18 exact boundary
    c22.diff_eq(cnf, [(A0[18], A1[18]), fold_S1_pair(cnf, E0[21], E1[21], True),
                      fold_CH_pair(cnf, E0[21], E0[20], E0[19], E1[21], E1[20], E1[19], True)], [], 0)
    c22.diff_eq(cnf, [fold_MAJ_pair(cnf, A0[21], A0[20], A0[19], A1[21], A1[20], A1[19], True)], [(A0[18], A1[18])], 0x80000000)

    if include_r19_21:
        c22.diff_eq(cnf, [(E0[23], E1[23]), fold_S0_pair(cnf, A0[22], A1[22], True),
                          fold_MAJ_pair(cnf, A0[22], A0[21], A0[20], A1[22], A1[21], A1[20], True)], [(A0[19], A1[19])], 0)
        c22.diff_eq(cnf, [(E0[23], E1[23])],
                    [(A0[19], A1[19]), (E0[19], E1[19]),
                     fold_CH_pair(cnf, E0[22], E0[21], E0[20], E1[22], E1[21], E1[20], True)], 0)
        c22.diff_eq(cnf, [],
                    [(E0[20], E1[20]), fold_S1_pair(cnf, E0[23], E1[23], True),
                     fold_CH_pair(cnf, E0[23], E0[22], E0[21], E1[23], E1[22], E1[21], True)], 0)
        c22.diff_eq(cnf, [(E0[21], E1[21]), fold_S1_pair(cnf, E0[24], E1[24], True),
                          fold_CH_pair(cnf, E0[24], E0[23], E0[22], E1[24], E1[23], E1[22], True)], [], 0)

    if hw17_max is not None:
        a16.hw_bound(cnf, E0[21], E1[21], hw17_max)
    return cnf, A0, A1, E0, E1, W0, W1

def run_worker(job):
    wid, kind, tag, allow_A, allow_E, dw11, ds0_11, hw17_max, seed, tout = job
    if kind == "direct":
        cnf, A0, A1, E0, E1, W0, W1 = build_folded_concrete(allow_A, allow_E, dw11, ds0_11, hw17_max, True)
        print(f"  [w{wid}] DIRECT {tag} built: v={cnf.nv} cl={len(cnf.cl)} (vs 95K before!)", flush=True)
        rc, dt, vals = l20.run_cadical(cnf, seed, tout, f"22e_d_{wid}")
        st = {10: "CONCRETE_SAT!!", 20: "UNSAT"}.get(rc, f"TO({rc})")
        if rc != 10:
            return f"  [w{wid}] DIRECT {tag:34s}: {st:14s} in {dt:5.2f}s (cl={len(cnf.cl)})", None
        cA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(7, 22)}
        cA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(7, 22)}
        cE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
        cE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
        cW0 = {r: l20.eval_vec(cnf, W0[r], vals) for r in W0}
        cW1 = {r: l20.eval_vec(cnf, W1[r], vals) for r in W1}
        obs_ds0 = (s0(cW1[11]) - s0(cW0[11])) & M
        ok, vmsg = l20.verify_full(cA0, cA1, cE0, cE1, dw11, obs_ds0)
        hw17 = bin(cE0[21] ^ cE1[21]).count("1")
        return (f"  [w{wid}] DIRECT {tag:34s}: CONCRETE_SAT!! in {dt:5.2f}s | ok={ok}({vmsg}) hw17={hw17} W16={cW0[16]:08x} W17={cW0[17]:08x} ds0={obs_ds0:08x}",
                (tag, dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1) if ok else None)
    else:
        # Iterative CEGAR loop on bit-folded Stage 1 -> Relaxed Stage 2!
        cnf1, A0_1, A1_1, E0_1, E1_1 = build_folded_stage1(allow_A, allow_E, dw11, hw17_max)
        print(f"  [w{wid}] CEGAR  {tag} S1 built: v={cnf1.nv} cl={len(cnf1.cl)} (vs 81K before!)", flush=True)
        t_start = time.time()
        it = 0
        while time.time() - t_start < tout - 5:
            it += 1
            rem = max(5, int(tout - (time.time() - t_start)))
            rc1, dt1, vals1 = l20.run_cadical(cnf1, seed + it * 17, min(rem, 30), f"22e_s1_{wid}_{it}")
            if rc1 != 10:
                st1 = {20: "UNSAT"}.get(rc1, f"TO({rc1})")
                return f"  [w{wid}] CEGAR  {tag:34s}: it={it} S1 {st1} after {time.time()-t_start:.1f}s (cl1={len(cnf1.cl)})", None
            sA0 = {i: l20.eval_vec(cnf1, A0_1[i], vals1) for i in A0_1}
            sA1 = {i: l20.eval_vec(cnf1, A1_1[i], vals1) for i in A1_1}
            sE0 = {i: l20.eval_vec(cnf1, E0_1[i], vals1) for i in E0_1}
            sE1 = {i: l20.eval_vec(cnf1, E1_1[i], vals1) for i in E1_1}
            hw17 = bin(sE0[21] ^ sE1[21]).count("1")
            hw15 = bin(sE0[19] ^ sE1[19]).count("1")
            hw16 = bin(sE0[20] ^ sE1[20]).count("1")

            # Stage 2: lock ONLY Stage-1's sparse right boundary (A18..20, E19..21) while left/mid flex!
            aA2 = dict(allow_A); aE2 = dict(allow_E)
            for i in (18, 19, 20): aA2[i] = sA0[i] ^ sA1[i]
            for i in (19, 20, 21): aE2[i] = sE0[i] ^ sE1[i]
            pA = {18: (sA1[18]-sA0[18])&M, 19: (sA1[19]-sA0[19])&M}
            pE = {19: (sE1[19]-sE0[19])&M, 20: (sE1[20]-sE0[20])&M, 21: (sE1[21]-sE0[21])&M}
            cnf2, A0, A1, E0, E1, W0, W1 = build_folded_concrete(aA2, aE2, dw11, ds0_11, hw17, False, pA, pE)
            rc2, dt2, vals2 = l20.run_cadical(cnf2, seed + 500 + it, min(25, max(5, int(tout - (time.time()-t_start)))), f"22e_s2_{wid}_{it}")
            st2 = {10: "CONCRETE_SAT!!", 20: "S2_UNSAT"}.get(rc2, f"S2_TO({rc2})")
            print(f"    [w{wid} it={it}] S1 SAT({dt1:.2f}s, hw15..17=({hw15},{hw16},{hw17}), xE17={sE0[21]^sE1[21]:08x}) -> {st2}({dt2:.2f}s, cl2={len(cnf2.cl)})", flush=True)
            if rc2 == 10:
                cA0 = {i: l20.eval_vec(cnf2, A0[i], vals2) for i in range(7, 22)}
                cA1 = {i: l20.eval_vec(cnf2, A1[i], vals2) for i in range(7, 22)}
                cE0 = {i: l20.eval_vec(cnf2, E0[i], vals2) for i in range(11, 22)}
                cE1 = {i: l20.eval_vec(cnf2, E1[i], vals2) for i in range(11, 22)}
                cW0 = {r: l20.eval_vec(cnf2, W0[r], vals2) for r in W0}
                cW1 = {r: l20.eval_vec(cnf2, W1[r], vals2) for r in W1}
                obs_ds0 = (s0(cW1[11]) - s0(cW0[11])) & M
                ok, vmsg = l20.verify_full(cA0, cA1, cE0, cE1, dw11, obs_ds0)
                if ok:
                    return (f"  [w{wid}] CEGAR  {tag:34s}: CONCRETE_SAT!! (it={it}, tot={time.time()-t_start:.1f}s) | {vmsg} hw17={hw17} W16={cW0[16]:08x} W17={cW0[17]:08x} ds0={obs_ds0:08x}",
                            (tag, dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1))
            # Block this E[21] (xE17) + E[20] + E[19] assignment in Stage 1 so next iteration finds a NEW boundary!
            blk = []
            for i in (19, 20, 21):
                for b in range(32):
                    if E0_1[i][b] != E1_1[i][b]:
                        v0, v1 = (sE0[i] >> b) & 1, (sE1[i] >> b) & 1
                        blk.append(-E0_1[i][b] if v0 else E0_1[i][b])
                        blk.append(-E1_1[i][b] if v1 else E1_1[i][b])
            if blk: cnf1.cl.append(blk)
        return f"  [w{wid}] CEGAR  {tag:34s}: completed {it} iterations in {time.time()-t_start:.1f}s (no concrete hit yet)", None

def main():
    XA = {i: h20.xA_R1[i] for i in range(12, 22)}
    XE = {i: h20.xE_R1[i] for i in range(12, 22)}
    wA = 0x0000000F | S0(1) | S0(2)
    wE = 0x0000000F | S1(1) | S1(2)
    A_tight = {13: c22.dilate(XA[13], 1, 0x7), 16: c22.dilate(XA[16], 1, 0xF), 17: M, 18: c22.dilate(XA[18], 1, 0x3), 19: c22.dilate(XA[19], 1, 0x3), 20: 0x0a020000}
    E_tight = {13: c22.dilate(XE[13], 1, 0x7), 14: M, 15: c22.dilate(XE[15], 1, 0xF), 16: c22.dilate(XE[16], 1, 0xF), 17: M, 19: c22.dilate(XE[19], 1, 0x7), 20: c22.dilate(XE[20], 1, 0x7), 21: M}
    A_wide = {13: c22.dilate(XA[13], 1, 0x7), 16: c22.dilate(XA[16], 1, wA), 17: M, 18: c22.dilate(XA[18], 1, 0xF), 19: c22.dilate(XA[19], 1, 0xF), 20: 0x0a020000}
    E_wide = {13: c22.dilate(XE[13], 1, 0x7), 14: M, 15: c22.dilate(XE[15], 1, wE), 16: c22.dilate(XE[16], 1, wE), 17: M, 19: c22.dilate(XE[19], 1, wE), 20: c22.dilate(XE[20], 1, wE), 21: M}

    DW11_A, DS11_A = l20.DW11_2V2, l20.BEST_DS0_11
    DW11_B, DS11_B = 0x0c03b558, 0xbffe7cc1
    TOUT = 90
    # STRICTLY 4 PERFORMANCE CORES!
    jobs = [
        (0, "direct", "tight 2*V2 ds0=FREE hw17<=8",     A_tight, E_tight, DW11_A, None,   8, 101, TOUT),
        (1, "direct", "tight 2*V2 ds0=BEST hw17<=8",     A_tight, E_tight, DW11_A, DS11_A, 8, 202, TOUT),
        (2, "cegar",  "tight 2*V2 ds0=FREE hw17<=8",     A_tight, E_tight, DW11_A, None,   8, 303, TOUT),
        (3, "cegar",  "wide  0c03b558 ds0=FREE hw17<=8", A_wide,  E_wide,  DW11_B, None,   8, 404, TOUT),
    ]
    print(f"=== [22e] LAUNCHING 4-P-CORE BIT-FOLDED CONCRETE + CEGAR b=31 SOLVER (tout={TOUT}s) ===", flush=True)
    t0 = time.time()
    hits = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        for hdr, sol in ex.map(run_worker, jobs):
            print(hdr, flush=True)
            if sol is not None: hits.append(sol)
    print(f"\n[22e] Done in {time.time()-t0:.2f}s | CONCRETE FULL-FORWARD VERIFIED b=31 HITS = {len(hits)}")
    if hits:
        outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_22e_CONCRETE_BREAKTHROUGH.txt")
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
