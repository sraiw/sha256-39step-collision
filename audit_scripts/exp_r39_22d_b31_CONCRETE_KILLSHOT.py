#!/usr/bin/env python3
"""exp_r39_22d_b31_CONCRETE_KILLSHOT.py — 8-Core Concrete b=31 MSB 14-Round Killshot!

Builds directly on 22c's huge breakthrough (3/3 Stage-1 SAT hits in 34s on tight_wrap & wide_wrap
for FULL 14-round r=8..21 b=31 MSB with hw(xE17)=8!):
  - Workers 0..3: Compact HYBRID (u, n) + Exact Concrete A-E links + Concrete W[11,12,16,17]
    linear schedule specs (~85K clauses, 90s timeout, 4 diverse seeds & dW11/ds0_11 choices)!
    Uses constant-folded (u,n) adders for r=9,10,13,14,15,18,19,20,21 (eliminating branch-0
    W0 carry noise on ALL free-W rounds!) while enforcing 100% EXACT concrete SHA-256 on
    A-E links & W[11,12,16,17] -> ANY SAT hit is IMMEDIATELY a 100% concrete verified b=31 prefix!
  - Workers 4..7: Stage-1 (u, n) -> RELAXED Stage-2 CEGAR (keeps Stage-1's sparse boundary
    E[19,20,21] + A[18,19,20] + A[13], E[13] while letting the dense middle A[16,17], E[14..17]
    flex inside tight_wrap to absorb concrete A-E & W[12,16,17] carries!).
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

def build_hybrid_concrete_b31(allow_A, allow_E, dw11, ds0_11, hw17_max=8, include_r19_21=True):
    """Exact 100% concrete SHA-256 CNF for r=8..21 b=31 using compact (u,n) adders on free-W rounds!"""
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}

    for i in range(7, 23):
        A0[i] = cnf.vec()
        if i <= 11 or i in (14, 15, 21):
            A1[i] = A0[i]
        elif i in (12, 22):
            A1[i] = A0[i][:31] + [-A0[i][31]]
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
        if i in (11, 18, 22):
            E1[i] = E0[i]
        elif i == 12:
            E1[i] = E0[i][:31] + [-E0[i][31]]
        elif i == 23:
            E1[i] = h20.make_xor_twin_mod(cnf, E0[i], 0x00100040, 0xfff00040)
        elif i == 24:
            E1[i] = h20.make_xor_twin_mod(cnf, E0[i], 0x06020000, 0xf9fe0000)
        else:
            m = allow_E.get(i, M)
            E1[i] = [cnf.var() if ((m >> b) & 1) else E0[i][b] for b in range(32)]

    # 1. EXACT CONCRETE A-E LINKS for idx = 11..21 (r = 7..17)!
    for idx in range(11, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    # 2. Compact (u, n) differential equations for free-W rounds r=9, 10, 13, 14, 15, 18, 19, 20, 21!
    def s0_pair(v0, v1): return (v0, v0) if v0 == v1 else (cnf.S0(v0), cnf.S0(v1))
    def s1_pair(v0, v1): return (v0, v0) if v0 == v1 else (cnf.S1(v0), cnf.S1(v1))
    def maj_pair(a0,b0,c0, a1,b1,c1):
        return (a0, a0) if (a0==a1 and b0==b1 and c0==c1) else (cnf.MAJ(a0,b0,c0), cnf.MAJ(a1,b1,c1))
    def ch_pair(e0,f0,g0, e1,f1,g1):
        return (e0, e0) if (e0==e1 and f0==f1 and g0==g1) else (cnf.CH(e0,f0,g0), cnf.CH(e1,f1,g1))

    # r=9, 10
    c22.diff_eq(cnf, [(E0[13], E1[13])], [s1_pair(E0[12], E1[12])], h20.DW9)
    c22.diff_eq(cnf, [(E0[14], E1[14])],
                [s1_pair(E0[13], E1[13]), ch_pair(E0[13], E0[12], E0[11], E1[13], E1[12], E1[11])], h20.DW10)

    # 3. EXACT CONCRETE W[11, 12, 16, 17] + linear schedule equations!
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
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))

    # r=13, 14, 15 (compact (u, n) exact differential equations!)
    for r in (13, 14, 15):
        i = r + 4
        c22.diff_eq(cnf, [(E0[i], E1[i])],
                    [(A0[i-4], A1[i-4]), (E0[i-4], E1[i-4]),
                     s1_pair(E0[i-1], E1[i-1]), ch_pair(E0[i-1], E0[i-2], E0[i-3], E1[i-1], E1[i-2], E1[i-3])], 0)

    # r=18 exact boundary (A[22]=0x80000000, E[22]=0)
    c22.diff_eq(cnf, [(A0[18], A1[18]), s1_pair(E0[21], E1[21]), ch_pair(E0[21], E0[20], E0[19], E1[21], E1[20], E1[19])], [], 0)
    c22.diff_eq(cnf, [maj_pair(A0[21], A0[20], A0[19], A1[21], A1[20], A1[19])], [(A0[18], A1[18])], 0x80000000)

    # r=19, 20, 21 exact tail equations (in compact (u, n) form!)
    if include_r19_21:
        c22.diff_eq(cnf, [(E0[23], E1[23]), s0_pair(A0[22], A1[22]), maj_pair(A0[22], A0[21], A0[20], A1[22], A1[21], A1[20])],
                    [(A0[19], A1[19])], 0)
        c22.diff_eq(cnf, [(E0[23], E1[23])],
                    [(A0[19], A1[19]), (E0[19], E1[19]), ch_pair(E0[22], E0[21], E0[20], E1[22], E1[21], E1[20])], 0)
        c22.diff_eq(cnf, [],
                    [(E0[20], E1[20]), s1_pair(E0[23], E1[23]), ch_pair(E0[23], E0[22], E0[21], E1[23], E1[22], E1[21])], 0)
        c22.diff_eq(cnf, [(E0[21], E1[21]), s1_pair(E0[24], E1[24]), ch_pair(E0[24], E0[23], E0[22], E1[24], E1[23], E1[22])], [], 0)

    if hw17_max is not None:
        a16.hw_bound(cnf, E0[21], E1[21], hw17_max)
    return cnf, A0, A1, E0, E1, W0, W1

def run_worker(job):
    wid, kind, tag, allow_A, allow_E, dw11, ds0_11, hw17_max, seed, tout = job
    if kind == "hybrid":
        cnf, A0, A1, E0, E1, W0, W1 = build_hybrid_concrete_b31(allow_A, allow_E, dw11, ds0_11, hw17_max, True)
        rc, dt, vals = l20.run_cadical(cnf, seed, tout, f"22d_h_{wid}")
        st = {10: "CONCRETE_SAT!!", 20: "UNSAT"}.get(rc, f"TO({rc})")
        if rc != 10:
            return f"  [w{wid}] HYB {tag:38s}: {st:14s} in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)})", None
        cA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(7, 22)}
        cA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(7, 22)}
        cE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
        cE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
        cW0 = {r: l20.eval_vec(cnf, W0[r], vals) for r in W0}
        cW1 = {r: l20.eval_vec(cnf, W1[r], vals) for r in W1}
        obs_ds0 = (s0(cW1[11]) - s0(cW0[11])) & M
        ok, vmsg = l20.verify_full(cA0, cA1, cE0, cE1, dw11, obs_ds0)
        hw17 = bin(cE0[21] ^ cE1[21]).count("1")
        return (f"  [w{wid}] HYB {tag:38s}: CONCRETE_SAT!! in {dt:5.2f}s (cl={len(cnf.cl)}) | ok={ok}({vmsg}) hw17={hw17} W16={cW0[16]:08x} W17={cW0[17]:08x} ds0_11={obs_ds0:08x}",
                (tag, dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1) if ok else None)
    else:
        # CEGAR: Stage 1 (u, n) -> Stage 2 locking ONLY sparse boundary (A18..20, E19..21) while middle flexes!
        cnf1, A0_1, A1_1, E0_1, E1_1 = c22.build_stage1_diff_cnf(True, allow_A, allow_E, dw11, hw17_max, True)
        rc1, dt1, vals1 = l20.run_cadical(cnf1, seed, 50, f"22d_s1_{wid}")
        if rc1 != 10:
            st1 = {20: "UNSAT"}.get(rc1, f"TO({rc1})")
            return f"  [w{wid}] CEG {tag:38s}: S1 {st1} in {dt1:5.2f}s (cl={len(cnf1.cl)})", None
        sA0 = {i: l20.eval_vec(cnf1, A0_1[i], vals1) for i in A0_1}
        sA1 = {i: l20.eval_vec(cnf1, A1_1[i], vals1) for i in A1_1}
        sE0 = {i: l20.eval_vec(cnf1, E0_1[i], vals1) for i in E0_1}
        sE1 = {i: l20.eval_vec(cnf1, E1_1[i], vals1) for i in E1_1}
        hw17 = bin(sE0[21] ^ sE1[21]).count("1")
        # Relaxed Stage 2: lock ONLY Stage-1's sparse right boundary (A18, A19, A20, E19, E20, E21) + allow_A/E on left/mid!
        aA2 = dict(allow_A); aE2 = dict(allow_E)
        for i in (18, 19, 20): aA2[i] = sA0[i] ^ sA1[i]
        for i in (19, 20, 21): aE2[i] = sE0[i] ^ sE1[i]
        cnf2, A0, A1, E0, E1, W0, W1 = build_hybrid_concrete_b31(aA2, aE2, dw11, ds0_11, hw17, False)
        # Pin exact modular diffs of Stage-1's E19, E20, E21, A18, A19 so r=19..21 stays exact!
        for i in (18, 19):
            c22.diff_eq(cnf2, [(A0[i], A1[i])], [], (sA1[i] - sA0[i]) & M)
        for i in (19, 20, 21):
            c22.diff_eq(cnf2, [(E0[i], E1[i])], [], (sE1[i] - sE0[i]) & M)
        rc2, dt2, vals2 = l20.run_cadical(cnf2, seed + 99, 45, f"22d_s2_{wid}")
        st2 = {10: "CONCRETE_SAT!!", 20: "S2_UNSAT"}.get(rc2, f"S2_TO({rc2})")
        if rc2 != 10:
            return f"  [w{wid}] CEG {tag:38s}: S1 SAT({dt1:.1f}s,hw17={hw17}) -> {st2} in {dt2:.2f}s (cl2={len(cnf2.cl)})", None
        cA0 = {i: l20.eval_vec(cnf2, A0[i], vals2) for i in range(7, 22)}
        cA1 = {i: l20.eval_vec(cnf2, A1[i], vals2) for i in range(7, 22)}
        cE0 = {i: l20.eval_vec(cnf2, E0[i], vals2) for i in range(11, 22)}
        cE1 = {i: l20.eval_vec(cnf2, E1[i], vals2) for i in range(11, 22)}
        cW0 = {r: l20.eval_vec(cnf2, W0[r], vals2) for r in W0}
        cW1 = {r: l20.eval_vec(cnf2, W1[r], vals2) for r in W1}
        obs_ds0 = (s0(cW1[11]) - s0(cW0[11])) & M
        ok, vmsg = l20.verify_full(cA0, cA1, cE0, cE1, dw11, obs_ds0)
        return (f"  [w{wid}] CEG {tag:38s}: S1({dt1:.1f}s)+S2 CONCRETE_SAT!!({dt2:.2f}s) | ok={ok}({vmsg}) hw17={hw17} W16={cW0[16]:08x} W17={cW0[17]:08x} ds0_11={obs_ds0:08x}",
                (tag, dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1) if ok else None)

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
    jobs = [
        (0, "hybrid", "tight 2*V2 ds0=BEST hw17<=8 (s=101)", A_tight, E_tight, DW11_A, DS11_A, 8, 101, TOUT),
        (1, "hybrid", "tight 2*V2 ds0=FREE hw17<=8 (s=202)", A_tight, E_tight, DW11_A, None,   8, 202, TOUT),
        (2, "hybrid", "tight 0c03b558 ds0=bffe hw<=8 (s=303)", A_tight, E_tight, DW11_B, DS11_B, 8, 303, TOUT),
        (3, "hybrid", "wide  2*V2 ds0=FREE hw17<=8 (s=404)", A_wide,  E_wide,  DW11_A, None,   8, 404, TOUT),
        (4, "cegar",  "tight 2*V2 ds0=BEST hw17<=8 (s=101)", A_tight, E_tight, DW11_A, DS11_A, 8, 101, TOUT),
        (5, "cegar",  "tight 2*V2 ds0=FREE hw17<=8 (s=505)", A_tight, E_tight, DW11_A, None,   8, 505, TOUT),
        (6, "cegar",  "tight 0c03b558 ds0=FREE hw<=8 (s=707)", A_tight, E_tight, DW11_B, None,   8, 707, TOUT),
        (7, "cegar",  "wide  2*V2 ds0=FREE hw17<=8 (s=404)", A_wide,  E_wide,  DW11_A, None,   8, 404, TOUT),
    ]
    print(f"=== [22d] LAUNCHING 8-CORE CONCRETE b=31 MSB KILLSHOT (tout={TOUT}s) ===", flush=True)
    t0 = time.time()
    hits = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        for hdr, sol in ex.map(run_worker, jobs):
            print(hdr, flush=True)
            if sol is not None: hits.append(sol)
    print(f"\n[22d] Done in {time.time()-t0:.2f}s | CONCRETE FULL-FORWARD VERIFIED b=31 HITS = {len(hits)}")
    if hits:
        outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_22d_CONCRETE_BREAKTHROUGH.txt")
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
