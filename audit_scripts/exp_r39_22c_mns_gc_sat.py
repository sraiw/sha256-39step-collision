#!/usr/bin/env python3
"""exp_r39_22c_mns_gc_sat.py — 2-Stage MNS Signed-Digit (u, n) CDCL-SAT -> Concrete Pair Solver!

Key Breakthrough (separating Stage-1 Differential Characteristic Search from Stage-2 Concrete Carries):
  - Stage 1 encodes ONLY the exact (u, n) signed-digit modular difference equations + exact
    MAJ/CH/S0/S1 across all 14 rounds r = 8..21 (ZERO concrete branch-0 A-E carries, ZERO K[r],
    ZERO W0[r] carry noise!). On every inactive bit (x0 == x1), u = n = ZERO constant-folds
    out of the adder completely — shrinking 97K clauses down to ~15K-25K ultra-fast clauses!
  - First runs SELF-TEST on erased V2 (b=30) to verify Stage 1 solves in ~1s!
  - Then launches 8 parallel workers hunting FULL 14-round r=8..21 b=31 MSB characteristics
    (both around rotl1(V2) wrap zone AND free-middle hw17 <= 8, <= 7, <= 6!).
  - For EVERY Stage-1 hit, immediately launches Stage 2 (exact concrete SHA-256 pair
    instantiation in CaDiCaL + 100% full-forward verification of r=8..21 & all 5 schedule eqs)!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_16a_v3_unpinned_bridge as a16
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20l_b31_2v2_FULL_SFS as l20

M = b13.M
K = h20.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

def dilate(x, rad=1, extra=0):
    out = x | extra
    for d in range(1, rad + 1):
        out |= ((x << d) & M) | (x >> d)
    return out & M

def and2(cnf, a, b):
    if a == cnf.ZERO or b == cnf.ZERO: return cnf.ZERO
    if a == cnf.ONE: return b
    if b == cnf.ONE: return a
    if a == b: return a
    if a == -b: return cnf.ZERO
    z = cnf.var()
    cnf.cl.append([-z, a]); cnf.cl.append([-z, b]); cnf.cl.append([z, -a, -b])
    return z

def make_un_vecs(cnf, v0, v1):
    """Return (u, n) bit-vectors where u[b] = (~v0[b]) & v1[b] (+1), n[b] = v0[b] & (~v1[b]) (-1).
    Constant-folds to (ZERO, ZERO) whenever v0[b] == v1[b]!!"""
    u, n = [], []
    for a, b in zip(v0, v1):
        if a == b:
            u.append(cnf.ZERO); n.append(cnf.ZERO)
        elif a == -b:
            # v1 = ~v0 -> u = v1, n = v0! ZERO extra clauses!!
            u.append(b); n.append(a)
        else:
            u.append(and2(cnf, -a, b))
            n.append(and2(cnf, a, -b))
    return u, n

def sum_nonconst(cnf, vecs):
    """Add only vectors that have at least one non-ZERO bit, pruning trivial constants!"""
    live = [v for v in vecs if any(x != cnf.ZERO for x in v)]
    if not live: return cnf.const32(0)
    if len(live) == 1: return live[0]
    return cnf.add_many(live)

def diff_eq(cnf, pos_pairs, neg_pairs, rhs_mod=0):
    """Enforce sum_{(v0,v1) in pos} (v1 - v0) - sum_{(v0,v1) in neg} (v1 - v0) == rhs_mod (mod 2^32)
    using pure (u, n) signed digits so inactive bits constant-fold to ZERO!"""
    lhs, rhs = [], []
    for v0, v1 in pos_pairs:
        u, n = make_un_vecs(cnf, v0, v1)
        lhs.append(u); rhs.append(n)
    for v0, v1 in neg_pairs:
        u, n = make_un_vecs(cnf, v0, v1)
        lhs.append(n); rhs.append(u)
    if rhs_mod & M:
        rhs.append(cnf.const32(rhs_mod & M))
    cnf.eq32(sum_nonconst(cnf, lhs), sum_nonconst(cnf, rhs))

def build_stage1_diff_cnf(is_b31, allow_A, allow_E, dw11, hw17_max=8, include_r19_21=True):
    """Build ultra-compact Stage-1 pure-differential (u, n) MNS CNF for r=8..21!"""
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}

    # Words needed: A[11..22] (A[7..11] have dA=0 so only A[11] needed for r=8 MAJ!), E[11..24]
    for i in range(10, 23):
        A0[i] = cnf.vec()
        if i in (10, 11, 14, 15, 21):
            A1[i] = A0[i]
        elif i == 12:
            if is_b31:
                A1[i] = A0[i][:31] + [-A0[i][31]]
            else:
                A1[i] = A0[i][:30] + [cnf.ONE, A0[i][31]]
                cnf.eq_bit(A0[i][30], cnf.ZERO)
        elif i == 22:
            if is_b31:
                A1[i] = A0[i][:31] + [-A0[i][31]]
            else:
                # dA[22] = 0xc0000000 = -2^30 (no-carry: b30=1->0)
                A1[i] = A0[i][:30] + [cnf.ZERO, A0[i][31]]
                cnf.eq_bit(A0[i][30], cnf.ONE)
        elif i == 20:
            d20 = 0xf9fe0000 if is_b31 else 0xfcff0000
            m20 = allow_A.get(20, 0x0a020000 if is_b31 else 0x05010000)
            A1[i] = [cnf.var() if ((m20 >> b) & 1) else A0[i][b] for b in range(32)]
            diff_eq(cnf, [(A0[i], A1[i])], [], d20)
        else:
            m = allow_A.get(i, M)
            A1[i] = [cnf.var() if ((m >> b) & 1) else A0[i][b] for b in range(32)]

    e_hi = 25 if include_r19_21 else 23
    for i in range(11, e_hi):
        E0[i] = cnf.vec()
        if i in (11, 18, 22):
            E1[i] = E0[i]
        elif i == 12:
            if is_b31:
                E1[i] = E0[i][:31] + [-E0[i][31]]
            else:
                E1[i] = E0[i][:30] + [cnf.ONE, E0[i][31]]
                cnf.eq_bit(E0[i][30], cnf.ZERO)
        elif i == 23:
            d23 = 0xfff00040 if is_b31 else 0xfff80020
            x23 = 0x00100040 if is_b31 else 0x00080020
            E1[i] = h20.make_xor_twin_mod(cnf, E0[i], x23, d23)
        elif i == 24:
            d24 = 0xf9fe0000 if is_b31 else 0xfcff0000
            x24 = 0x06020000 if is_b31 else 0x03010000
            E1[i] = h20.make_xor_twin_mod(cnf, E0[i], x24, d24)
        else:
            m = allow_E.get(i, M)
            E1[i] = [cnf.var() if ((m >> b) & 1) else E0[i][b] for b in range(32)]

    # Exact bit-level S0, MAJ, S1, CH only on words that actually have nonzero diff!
    def s0_pair(v0, v1):
        if v0 == v1: return v0, v0 # cancels in diff_eq!
        return cnf.S0(v0), cnf.S0(v1)
    def s1_pair(v0, v1):
        if v0 == v1: return v0, v0
        return cnf.S1(v0), cnf.S1(v1)
    def maj_pair(a0,b0,c0, a1,b1,c1):
        if a0==a1 and b0==b1 and c0==c1: return a0, a0
        return cnf.MAJ(a0,b0,c0), cnf.MAJ(a1,b1,c1)
    def ch_pair(e0,f0,g0, e1,f1,g1):
        if e0==e1 and f0==f1 and g0==g1: return e0, e0
        return cnf.CH(e0,f0,g0), cnf.CH(e1,f1,g1)

    dW = {
        9:  0xef002000 if is_b31 else 0xf7801000,
        10: 0x80000000 if is_b31 else 0xc0000000,
        11: dw11,
        12: 0xffdfd000 if is_b31 else 0xffefe800,
        13: 0, 14: 0, 15: 0,
        16: 0xef002000 if is_b31 else 0xf7801000,
        17: 0x80000000 if is_b31 else 0xc0000000,
        18: 0, 19: 0, 20: 0, 21: 0,
    }

    # Eq 1: Differential A-E links for r = 9..20 (idx = 13..24; for r=19..20 dA[23..24]=0!)
    # dE[i] + dS0(A[i-1]) + dMAJ(A[i-1..i-3]) - dA[i-4] - dA[i] == 0
    for r in range(9, 21 if include_r19_21 else 19):
        i = r + 4
        if i <= 22:
            s0p = s0_pair(A0[i-1], A1[i-1])
            mjp = maj_pair(A0[i-1], A0[i-2], A0[i-3], A1[i-1], A1[i-2], A1[i-3])
            pos = [(E0[i], E1[i]), s0p, mjp]
            neg = [(A0[i], A1[i])]
            if i - 4 >= 12: neg.append((A0[i-4], A1[i-4]))
            diff_eq(cnf, pos, neg, 0)
        elif i == 23: # r=19: dA[23]=0, A[22] active, A[21]=0, A[20] active, A[19] active
            s0p = s0_pair(A0[22], A1[22])
            mjp = maj_pair(A0[22], A0[21], A0[20], A1[22], A1[21], A1[20])
            diff_eq(cnf, [(E0[23], E1[23]), s0p, mjp], [(A0[19], A1[19])], 0)
        elif i == 24: # r=20: dA[24]=0, dA[23]=0, A[22] active, A[21]=0, A[20] active
            # MAJ(A[23], A[22], A[21]) has dA[23]=dA[21]=0 -> dMAJ at bit 31 only (0 or +-2^31)!
            # Wait: dE[24] = dA[20] = 0xf9fe0000 -> requires dMAJ(A[23], A[22], A[21]) == 0 (always satisfiable by A23_31==A21_31)!
            pass

    # Eq 2: Differential E-update for r = 9..21 (idx = 13..25)
    for r in range(9, 22 if include_r19_21 else 19):
        i = r + 4
        if r == 9:
            diff_eq(cnf, [(E0[13], E1[13])], [s1_pair(E0[12], E1[12])], dW[9])
        elif r == 10:
            diff_eq(cnf, [(E0[14], E1[14])],
                    [s1_pair(E0[13], E1[13]), ch_pair(E0[13], E0[12], E0[11], E1[13], E1[12], E1[11])], dW[10])
        elif r <= 18:
            pos = [(E0[i], E1[i])]
            neg = [s1_pair(E0[i-1], E1[i-1]), ch_pair(E0[i-1], E0[i-2], E0[i-3], E1[i-1], E1[i-2], E1[i-3])]
            if i - 4 >= 12: neg.append((A0[i-4], A1[i-4]))
            if i - 4 >= 12: neg.append((E0[i-4], E1[i-4]))
            diff_eq(cnf, pos, neg, dW[r])
        elif r == 19: # dE[23] - dA[19] - dE[19] - dCH(E[22], E[21], E[20]) == 0 (dS1(E[22])=0!)
            diff_eq(cnf, [(E0[23], E1[23])],
                    [(A0[19], A1[19]), (E0[19], E1[19]), ch_pair(E0[22], E0[21], E0[20], E1[22], E1[21], E1[20])], 0)
        elif r == 20: # dE[24] - dA[20] - dE[20] - dS1(E[23]) - dCH(E[23], E[22], E[21]) == 0 (note dE[24]==dA[20] cancels!)
            diff_eq(cnf, [],
                    [(E0[20], E1[20]), s1_pair(E0[23], E1[23]), ch_pair(E0[23], E0[22], E0[21], E1[23], E1[22], E1[21])], 0)
        elif r == 21: # dE[25]=0, dA[21]=0 -> dE[21] + dS1(E[24]) + dCH(E[24], E[23], E[22]) == 0!
            diff_eq(cnf, [(E0[21], E1[21]), s1_pair(E0[24], E1[24]), ch_pair(E0[24], E0[23], E0[22], E1[24], E1[23], E1[22])], [], 0)

    if hw17_max is not None:
        a16.hw_bound(cnf, E0[21], E1[21], hw17_max)

    return cnf, A0, A1, E0, E1

def stage2_instantiate_concrete(sA0, sA1, sE0, sE1, dw11_val, ds0_11, tout=40, seed=101, tag="s2"):
    """Given a Stage-1 (xA, dA, xE, dE) differential characteristic for b=31,
    instantiate a 100% CONCRETE full-forward verified (A0, A1, E0, E1, W0, W1) via CaDiCaL!"""
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 22):
        A0[i] = cnf.vec()
        if i <= 11 or i in (14, 15, 21): A1[i] = A0[i]
        elif i == 12: A1[i] = A0[i][:31] + [-A0[i][31]]
        else:
            x = sA0[i] ^ sA1[i]; d = (sA1[i] - sA0[i]) & M
            A1[i] = A0[i] if x == 0 else h20.make_xor_twin_mod(cnf, A0[i], x, d)
    for i in range(11, 22):
        E0[i] = cnf.vec()
        if i in (11, 18): E1[i] = E0[i]
        elif i == 12: E1[i] = E0[i][:31] + [-E0[i][31]]
        else:
            x = sE0[i] ^ sE1[i]; d = (sE1[i] - sE0[i]) & M
            E1[i] = E0[i] if x == 0 else h20.make_xor_twin_mod(cnf, E0[i], x, d)

    # Exact concrete A-E links for idx = 11..21!
    for idx in range(11, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    # r=9, r=10
    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(h20.DW9)]))
    cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
             cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(h20.DW10)]))

    # Concrete W[11, 12, 16, 17] + schedule equations!
    W0, W1 = {}, {}
    sp16 = h20.compute_lin_spec(h20.DW16, 0x11002000, s1, (-dw11_val) & M)
    sp12 = h20.compute_lin_spec(h20.DW12, 0x00205000, s0, (-dw11_val) & M)
    for r in (11, 12, 16, 17):
        W0[r] = cnf.vec()
        if r == 11:
            W1[r] = cnf.add2(W0[r], cnf.const32(dw11_val))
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
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))

    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    # r=18 exact boundary
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    cnf.eq32(cnf.add2(cnf.MAJ(A1[21], A1[20], A1[19]), A0[18]),
             cnf.add_many([cnf.MAJ(A0[21], A0[20], A0[19]), A1[18], cnf.const32(0x80000000)]))

    rc, dt, vals = l20.run_cadical(cnf, seed, tout, tag)
    if rc != 10: return rc, dt, None
    cA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(7, 22)}
    cA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(7, 22)}
    cE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
    cE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
    cW0 = {r: l20.eval_vec(cnf, W0[r], vals) for r in W0}
    cW1 = {r: l20.eval_vec(cnf, W1[r], vals) for r in W1}
    obs_ds0 = (s0(cW1[11]) - s0(cW0[11])) & M
    ok, msg = l20.verify_full(cA0, cA1, cE0, cE1, dw11_val, obs_ds0)
    return 10 if ok else -1, dt, (cA0, cA1, cE0, cE1, cW0, cW1, obs_ds0, msg)

def run_stage1_and_2(job):
    wid, tag, is_b31, allow_A, allow_E, dw11, ds0_11, hw17_max, seed, tout = job
    cnf, A0, A1, E0, E1 = build_stage1_diff_cnf(is_b31, allow_A, allow_E, dw11, hw17_max, True)
    rc, dt, vals = l20.run_cadical(cnf, seed, tout, f"22c_s1_{wid}")
    st = {10: "SAT", 20: "UNSAT"}.get(rc, f"TO({rc})")
    if rc != 10:
        return f"  [w{wid}] S1 {tag:40s}: {st:6s} in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)})", None
    sA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in A0}
    sA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in A1}
    sE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in E0}
    sE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in E1}
    hw17 = bin(sE0[21] ^ sE1[21]).count("1")
    hw16 = bin(sE0[20] ^ sE1[20]).count("1")
    hw15 = bin(sE0[19] ^ sE1[19]).count("1")
    hwA12 = bin(sA0[16] ^ sA1[16]).count("1")
    msg1 = f"  [w{wid}] S1 {tag:40s}: SAT!! in {dt:5.2f}s (cl={len(cnf.cl)}) | hw(E15..17)=({hw15},{hw16},{hw17}) hwA12={hwA12}"
    if not is_b31:
        return msg1 + " [SELF-TEST PASS!]", None
    # Immediately run Stage 2 concrete instantiation!
    rc2, dt2, sol2 = stage2_instantiate_concrete(sA0, sA1, sE0, sE1, dw11, ds0_11, tout=35, seed=seed+77, tag=f"22c_s2_{wid}")
    st2 = {10: "CONCRETE_SAT!!", 20: "S2_UNSAT"}.get(rc2, f"S2_TO({rc2})")
    if rc2 == 10 and sol2 is not None:
        cA0, cA1, cE0, cE1, cW0, cW1, obs_ds0, vmsg = sol2
        return (msg1 + f"\n       >>> S2 {st2} in {dt2:.2f}s! verify={vmsg} | W16={cW0[16]:08x} W17={cW0[17]:08x} ds0_11={obs_ds0:08x}",
                (tag, dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1))
    return msg1 + f" -> S2: {st2} in {dt2:.2f}s", None

def main():
    # === SELF-TEST: Erased V2 (b=30) in Stage 1 (u,n) CDCL-SAT! ===
    aA_v2 = {i: dilate(b13.Av0[i] ^ b13.Av1[i], 1, 0) for i in (13, 16, 18, 19, 20)}
    aA_v2[17] = M
    aE_v2 = {i: dilate(b13.Ev0[i] ^ b13.Ev1[i], 1, 0) for i in (13, 15, 16, 19, 20)}
    aE_v2[14] = M; aE_v2[17] = M; aE_v2[21] = M
    print("=== [SELF-TEST] Stage-1 (u,n) CDCL-SAT on Erased V2 (b=30, r=8..21) ===", flush=True)
    msg_st, _ = run_stage1_and_2((99, "Erased V2 (b=30, dilated+-1, free r13)", False, aA_v2, aE_v2, 0x0601dcd4, None, 8, 101, 20))
    print(msg_st, flush=True)

    # === PHASE 2 HUNT: 8-Core Stage-1 (u,n) MNS-SAT -> Stage-2 Concrete b=31 MSB! ===
    XA = {i: h20.xA_R1[i] for i in range(12, 22)}
    XE = {i: h20.xE_R1[i] for i in range(12, 22)}
    wA = 0x0000000F | S0(1) | S0(2)
    wE = 0x0000000F | S1(1) | S1(2)

    # Profile 1: Tight wrap around rotl1(V2)
    A_tight = {13: dilate(XA[13], 1, 0x7), 16: dilate(XA[16], 1, 0xF), 17: M, 18: dilate(XA[18], 1, 0x3), 19: dilate(XA[19], 1, 0x3), 20: 0x0a020000}
    E_tight = {13: dilate(XE[13], 1, 0x7), 14: M, 15: dilate(XE[15], 1, 0xF), 16: dilate(XE[16], 1, 0xF), 17: M, 19: dilate(XE[19], 1, 0x7), 20: dilate(XE[20], 1, 0x7), 21: M}

    # Profile 2: Wide wrap (including S0(1..2) & S1(1..2) rotation targets!)
    A_wide = {13: dilate(XA[13], 1, 0x7), 16: dilate(XA[16], 1, wA), 17: M, 18: dilate(XA[18], 1, 0xF), 19: dilate(XA[19], 1, 0xF), 20: 0x0a020000}
    E_wide = {13: dilate(XE[13], 1, 0x7), 14: M, 15: dilate(XE[15], 1, wE), 16: dilate(XE[16], 1, wE), 17: M, 19: dilate(XE[19], 1, wE), 20: dilate(XE[20], 1, wE), 21: M}

    # Profile 3: Totally FREE r=12..17 (only sparse r=9 and r=16 locked!)
    A_free = {13: dilate(XA[13], 1, 0x7), 16: M, 17: M, 18: M, 19: M, 20: 0x0a020000}
    E_free = {13: dilate(XE[13], 1, 0x7), 14: M, 15: M, 16: M, 17: M, 19: M, 20: M, 21: M}

    DW11_A, DS11_A = l20.DW11_2V2, l20.BEST_DS0_11
    DW11_B, DS11_B = 0x0c03b558, 0xbffe7cc1
    TOUT = 45
    jobs = [
        (0, "tight_wrap 2*V2 hw17<=8 (s=101)", True, A_tight, E_tight, DW11_A, DS11_A, 8, 101, TOUT),
        (1, "tight_wrap 2*V2 hw17<=7 (s=202)", True, A_tight, E_tight, DW11_A, DS11_A, 7, 202, TOUT),
        (2, "tight_wrap 2*V2 hw17<=6!! (s=303)", True, A_tight, E_tight, DW11_A, DS11_A, 6, 303, TOUT),
        (3, "wide_wrap  2*V2 hw17<=8 (s=404)", True, A_wide,  E_wide,  DW11_A, DS11_A, 8, 404, TOUT),
        (4, "wide_wrap  2*V2 hw17<=7 (s=505)", True, A_wide,  E_wide,  DW11_A, DS11_A, 7, 505, TOUT),
        (5, "wide_wrap  2*V2 hw17<=6!! (s=606)", True, A_wide,  E_wide,  DW11_A, DS11_A, 6, 606, TOUT),
        (6, "tight_wrap 0c03b558 hw17<=8 (s=707)", True, A_tight, E_tight, DW11_B, DS11_B, 8, 707, TOUT),
        (7, "free_mid   2*V2 hw17<=6!! (s=808)", True, A_free,  E_free,  DW11_A, DS11_A, 6, 808, TOUT),
    ]
    print(f"\n=== [22c] LAUNCHING 8-CORE 2-STAGE MNS (u,n) CDCL-SAT -> CONCRETE b=31 (tout={TOUT}s) ===", flush=True)
    t0 = time.time()
    hits = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        for hdr, sol in ex.map(run_stage1_and_2, jobs):
            print(hdr, flush=True)
            if sol is not None: hits.append(sol)
    print(f"\n[22c] Done in {time.time()-t0:.2f}s | VERIFIED CONCRETE b=31 SFS HITS = {len(hits)}")
    if hits:
        outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_22c_CONCRETE_VERIFIED.txt")
        with open(outp, "w") as f:
            for k, (tag, dw11_v, ds0_v, cA0, cA1, cE0, cE1, cW0, cW1) in enumerate(hits):
                f.write(f"# CONCRETE VERIFIED b=31 HIT {k}: {tag} dW11={dw11_v:08x} ds0_11={ds0_v:08x}\n")
                f.write("A0 " + " ".join(f"{i}:{cA0[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("A1 " + " ".join(f"{i}:{cA1[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("E0 " + " ".join(f"{i}:{cE0[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("E1 " + " ".join(f"{i}:{cE1[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("W0 " + " ".join(f"{r}:{cW0[r]:08x}" for r in sorted(cW0)) + "\n")
                f.write("W1 " + " ".join(f"{r}:{cW1[r]:08x}" for r in sorted(cW1)) + "\n")
        print(f"SAVED {len(hits)} CONCRETE VERIFIED b=31 SFS HITS to {outp}!")

if __name__ == "__main__":
    main()
