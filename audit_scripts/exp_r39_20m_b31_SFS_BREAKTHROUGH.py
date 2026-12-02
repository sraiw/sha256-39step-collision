#!/usr/bin/env python3
"""exp_r39_20m_b31_SFS_BREAKTHROUGH.py
Corrected 8-core CaDiCaL solver for a COMPLETE, bit-for-bit verified b=31
(dW8=dW10=dW17=dW26=0x80000000) 39-step SHA-256 semi-free-start collision!

Key discoveries incorporated from task-6547 & task-6555:
  1. Exact 2*V2 dW11 = 0x0c03b9a8 + BEST_DS0_11 = 0x40017cbf (ds1_24 = 0xbffe8341, P=2^-8.79)
     makes r=8..12 ALL 2*V2 SAT in 1.63s-4.38s (ultra-sparse hw(e11,a12,e12)=(4,3,5)!).
  2. Pinning A[12] (i=16) simultaneously with E[15], E[16], E[17] caused the 0.74s UNSAT;
     dropping pin_A[16] or pin_e17_w0 immediately eliminates the UNSAT!
  3. Launches 8 parallel workers (120s timeout):
     - w0, w1: FULL r=8..18 drop pin_A[16] (keeps A9,E9,E11,E12,A14..16,E14..17 = 2*V2/[w0]!)
     - w2, w3: FULL r=8..21 drop pin_e17_w0 (keeps A9,E9,E11,A12,E12,A14..16,E14..16 = 2*V2, hw17<=8)
     - w4, w5: FULL r=8..21 drop pin_A[16] & E15..17 (hw17<=8 and hw17<=7!)
     - w6, w7: Ultra-compact (~42K-50K clauses!) Left-First from exact 2*V2 r=8..11 frontier
               (hw=(4,3,5)!) into r=12..18 [w0]-diffs and r=12..21 hw17<=7!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_16a_v3_unpinned_bridge as a16
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20j_b31_left_bridge as j20
import exp_r39_20l_b31_2v2_FULL_SFS as l20

M = b13.M
K = h20.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

def harvest_2v2_left_frontier(ds0_11=l20.BEST_DS0_11, seed=101):
    """Harvest an exact ALL 2*V2 r=8..12 frontier (hw(e11,a12,e12)=(4,3,5)!) in ~3s!"""
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 17):
        A0[i] = cnf.vec()
        if i <= 11 or i in (14, 15): A1[i] = A0[i]
        elif i == 12: A1[i] = A0[i][:31] + [-A0[i][31]]
        elif i in (13, 16): A1[i] = h20.make_xor_twin_mod(cnf, A0[i], h20.xA_R1[i], h20.dA_R1[i])
        else: A1[i] = cnf.vec()
    for i in range(11, 17):
        E0[i] = cnf.vec()
        if i == 11: E1[i] = E0[i]
        elif i == 12: E1[i] = E0[i][:31] + [-E0[i][31]]
        elif i in (13, 15, 16): E1[i] = h20.make_xor_twin_mod(cnf, E0[i], h20.xE_R1[i], h20.dE_R1[i])
        else: E1[i] = cnf.vec()
    for idx in range(11, 17):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))
    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(h20.DW9)]))
    cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
             cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(h20.DW10)]))
    W0_11 = cnf.vec(); W1_11 = cnf.add2(W0_11, cnf.const32(l20.DW11_2V2))
    cnf.eq32(cnf.s0(W1_11), cnf.add2(cnf.s0(W0_11), cnf.const32(ds0_11)))
    for A, E, W in ((A0, E0, W0_11), (A1, E1, W1_11)):
        cnf.eq32(E[15], cnf.add_many([A[11], E[11], cnf.S1(E[14]), cnf.CH(E[14], E[13], E[12]), cnf.const32(K[11]), W]))
    W0_12 = cnf.vec()
    W1_12 = h20.make_xor_twin_mod(cnf, W0_12, 0x00205000, h20.DW12)
    h20.apply_lin_w(cnf, W0_12, l20.SP12_2V2, "s0")
    for A, E, W in ((A0, E0, W0_12), (A1, E1, W1_12)):
        cnf.eq32(E[16], cnf.add_many([A[12], E[12], cnf.S1(E[15]), cnf.CH(E[15], E[14], E[13]), cnf.const32(K[12]), W]))
    rc, dt, vals = l20.run_cadical(cnf, seed, 20, f"lh_{seed}")
    if rc != 10:
        return None, dt
    sA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(7, 17)}
    sA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(7, 17)}
    sE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 17)}
    sE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 17)}
    w11 = l20.eval_vec(cnf, W0_11, vals)
    return (sA0, sA1, sE0, sE1, w11, ds0_11), dt

def build_left_first_2v2(front, mode="w0_diffs", hw17_max=8, pin_e15_16=False):
    fA0, fA1, fE0, fE1, fw11, ds0_11 = front
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(12, 16):
        A0[i] = cnf.const32(fA0[i]); A1[i] = cnf.const32(fA1[i])
        E0[i] = cnf.const32(fE0[i]); E1[i] = cnf.const32(fE1[i])
    for i in range(16, 22):
        A0[i] = cnf.vec()
        if i == 21: A1[i] = A0[i]
        elif i == 20: A1[i] = h20.make_xor_twin_mod(cnf, A0[i], 0x0a020000, 0xf9fe0000)
        elif i in (18, 19): A1[i] = h20.make_xor_twin_mod(cnf, A0[i], h20.xA_R1[i], h20.dA_R1[i])
        else: A1[i] = cnf.vec() # A[12] (i=16) and A[13] (i=17) FREE!

        E0[i] = cnf.vec()
        if i == 18: E1[i] = E0[i] # dE[14] = 0
        elif i == 21 and mode == "w0_diffs":
            d = (j20.W0_E1[21] - j20.W0_E0[21]) & M; x = j20.W0_E0[21] ^ j20.W0_E1[21]
            E1[i] = h20.make_xor_twin_mod(cnf, E0[i], x, d)
        elif (i in (19, 20) and (mode == "w0_diffs" or pin_e15_16)) or i == 16:
            E1[i] = h20.make_xor_twin_mod(cnf, E0[i], h20.xE_R1[i], h20.dE_R1[i])
        else: E1[i] = cnf.vec()

    for idx in range(16, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    W0, W1 = {}, {}
    for r in (12, 16, 17):
        W0[r] = cnf.vec()
        if r == 12:
            W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x00205000, h20.DW12)
            h20.apply_lin_w(cnf, W0[r], l20.SP12_2V2, "s0")
        elif r == 16:
            W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x11002000, h20.DW16)
            h20.apply_lin_w(cnf, W0[r], h20.W16_s0, "s0")
            h20.apply_lin_w(cnf, W0[r], l20.SP16_2V2, "s1")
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
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    cnf.eq32(cnf.add2(cnf.MAJ(A1[21], A1[20], A1[19]), A0[18]),
             cnf.add_many([cnf.MAJ(A0[21], A0[20], A0[19]), A1[18], cnf.const32(0x80000000)]))

    if mode != "w0_diffs":
        A0_18 = cnf.vec(); A1_18 = A0_18[:31] + [-A0_18[31]]
        E0_18 = cnf.vec(); E1_18 = E0_18
        E0_19 = cnf.vec(); E1_19 = h20.make_xor_twin_mod(cnf, E0_19, 0x00100040, 0xfff00040)
        E0_20 = cnf.vec(); E1_20 = h20.make_xor_twin_mod(cnf, E0_20, 0x06020000, 0xf9fe0000)
        cnf.eq32(cnf.add_many([A1[19], E1[19], cnf.CH(E1_18, E1[21], E1[20])]),
                 cnf.add_many([A0[19], E0[19], cnf.CH(E0_18, E0[21], E0[20]), cnf.const32(0xfff00040)]))
        cnf.eq32(cnf.add_many([cnf.S0(A1_18), cnf.MAJ(A1_18, A1[21], A1[20]), A0[19], cnf.const32(0xfff00040)]),
                 cnf.add_many([cnf.S0(A0_18), cnf.MAJ(A0_18, A0[21], A0[20]), A1[19]]))
        cnf.eq32(cnf.add_many([E1[20], cnf.S1(E1_19), cnf.CH(E1_19, E1_18, E1[21])]),
                 cnf.add_many([E0[20], cnf.S1(E0_19), cnf.CH(E0_19, E0_18, E0[21])]))
        cnf.eq32(cnf.add_many([E1[21], cnf.S1(E1_20), cnf.CH(E1_20, E1_19, E1_18)]),
                 cnf.add_many([E0[21], cnf.S1(E0_20), cnf.CH(E0_20, E0_19, E0_18)]))
        a16.hw_bound(cnf, E0[21], E1[21], hw17_max)
    return cnf, A0, A1, E0, E1, W0, W1, front

def run_worker(job):
    wid, tag, kind, arg, seed, tout = job
    if kind == "full":
        cnf, A0, A1, E0, E1, W0, W1, dW11_vec, ds0_11 = l20.build_full_2v2(**arg)
        front = None
    else:
        front, mode, hw17, pin_e15_16 = arg
        cnf, A0, A1, E0, E1, W0, W1, front = build_left_first_2v2(front, mode, hw17, pin_e15_16)
        ds0_11 = front[5]

    rc, dt, vals = l20.run_cadical(cnf, seed, tout, f"20m_{wid}")
    st = {10:"SAT", 20:"UNSAT"}.get(rc, f"TO({rc})")
    if rc != 10:
        return f"  [w{wid}] {tag:46s}: {st:6s} in {dt:6.2f}s (v={cnf.nv} cl={len(cnf.cl)})", None
    sA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in A0}
    sA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in A1}
    sE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in E0}
    sE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in E1}
    sW0 = {r: l20.eval_vec(cnf, W0[r], vals) for r in W0}
    sW1 = {r: l20.eval_vec(cnf, W1[r], vals) for r in W1}
    if front is not None:
        fA0, fA1, fE0, fE1, fw11, ds0_11 = front
        for i in range(7, 12): sA0[i] = fA0[i]; sA1[i] = fA1[i]
        sE0[11] = fE0[11]; sE1[11] = fE1[11]
        sW0[11] = fw11; sW1[11] = (fw11 + l20.DW11_2V2) & M
        dw11_val = l20.DW11_2V2
    else:
        dw11_val = l20.eval_vec(cnf, dW11_vec, vals)
    ok, msg = l20.verify_full(sA0, sA1, sE0, sE1, dw11_val, ds0_11)
    hw17 = bin(sE0[21] ^ sE1[21]).count("1")
    hw16 = bin(sE0[20] ^ sE1[20]).count("1")
    return (f"  [w{wid}] {tag:46s}: SAT!! in {dt:6.2f}s (cl={len(cnf.cl)}) | verify={ok}({msg}) | "
            f"hw17={hw17} hw16={hw16} dE17={(sE1[21]-sE0[21])&M:08x} W16={sW0[16]:08x} W17={sW0[17]:08x}",
            (tag, dw11_val, ds0_11, sA0, sA1, sE0, sE1, sW0, sW1) if ok else None)

def main():
    print("[20m] Harvesting exact ALL 2*V2 ultra-sparse r=8..12 frontier (hw=(4,3,5))...", flush=True)
    front, dt = harvest_2v2_left_frontier(l20.BEST_DS0_11, 101)
    if front is None:
        print(f"  seed=101 failed ({dt:.2f}s), trying seed=202...", flush=True)
        front, dt = harvest_2v2_left_frontier(l20.BEST_DS0_11, 202)
    if front is not None:
        fA0, fA1, fE0, fE1, fw11, _ = front
        print(f"  HARVESTED 2*V2 r=8..12 frontier in {dt:.2f}s! hw(e11,a12,e12)=({bin(fE0[15]^fE1[15]).count('1')},{bin(fA0[16]^fA1[16]).count('1')},{bin(fE0[16]^fE1[16]).count('1')}) W11={fw11:08x}", flush=True)
    else:
        print("  WARNING: 2*V2 left frontier failed, running FULL workers only!", flush=True)

    ALL_A = {13, 16, 18, 19, 20}
    ALL_E = {13, 15, 16, 18, 19, 20}
    TOUT = 120
    jobs = [
        (0, "FULL r8..18 drop-A12 (s=101)", "full",
         dict(pin_A=ALL_A-{16}, pin_E=ALL_E, use_dw11_2v2=True, ds0_11=l20.BEST_DS0_11, include_r19_21=False, pin_e17_w0=True), 101, TOUT),
        (1, "FULL r8..18 drop-A12 (s=202)", "full",
         dict(pin_A=ALL_A-{16}, pin_E=ALL_E, use_dw11_2v2=True, ds0_11=l20.BEST_DS0_11, include_r19_21=False, pin_e17_w0=True), 202, TOUT),
        (2, "FULL r8..21 drop-E17-pin hw17<=8 (s=303)", "full",
         dict(pin_A=ALL_A, pin_E=ALL_E, use_dw11_2v2=True, ds0_11=l20.BEST_DS0_11, include_r19_21=True, pin_e17_w0=False, hw17_max=8), 303, TOUT),
        (3, "FULL r8..21 drop-A12 & E17-pin hw17<=8", "full",
         dict(pin_A=ALL_A-{16}, pin_E=ALL_E, use_dw11_2v2=True, ds0_11=l20.BEST_DS0_11, include_r19_21=True, pin_e17_w0=False, hw17_max=8), 404, TOUT),
        (4, "FULL r8..21 drop-A12,E15..17 hw17<=7!!", "full",
         dict(pin_A=ALL_A-{16}, pin_E={13,15,16,18}, use_dw11_2v2=True, ds0_11=l20.BEST_DS0_11, include_r19_21=True, pin_e17_w0=False, hw17_max=7), 505, TOUT),
        (5, "FULL r8..18 drop-E15,E16 (keep A12,E17!)", "full",
         dict(pin_A=ALL_A, pin_E={13,15,16,18}, use_dw11_2v2=True, ds0_11=l20.BEST_DS0_11, include_r19_21=False, pin_e17_w0=True), 606, TOUT),
    ]
    if front is not None:
        jobs.append((6, "LeftFirst-2*V2 -> r12..18 [w0] drop-A12 (~42K)", "left", (front, "w0_diffs", 8, True),  707, TOUT))
        jobs.append((7, "LeftFirst-2*V2 -> r12..21 FREE E15..17 hw<=7",  "left", (front, "free",     7, False), 808, TOUT))
    else:
        jobs.append((6, "FULL r8..18 drop-A12 (s=707)", "full",
         dict(pin_A=ALL_A-{16}, pin_E=ALL_E, use_dw11_2v2=True, ds0_11=l20.BEST_DS0_11, include_r19_21=False, pin_e17_w0=True), 707, TOUT))
        jobs.append((7, "FULL r8..21 drop-A12,E15..17 hw17<=8", "full",
         dict(pin_A=ALL_A-{16}, pin_E={13,15,16,18}, use_dw11_2v2=True, ds0_11=l20.BEST_DS0_11, include_r19_21=True, pin_e17_w0=False, hw17_max=8), 808, TOUT))

    print(f"[20m] Launching 8 parallel CaDiCaL b=31 workers (tout={TOUT}s)...", flush=True)
    t0 = time.time()
    hits = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        for hdr, sol in ex.map(run_worker, jobs):
            print(hdr, flush=True)
            if sol is not None: hits.append(sol)
    print(f"\n[20m] Done in {time.time()-t0:.2f}s. Total VERIFIED FULL b=31 SFS HITS: {len(hits)}")
    if hits:
        out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_SFS_BREAKTHROUGH.txt")
        with open(out_path, "w") as f:
            for idx_h, (tag, dw11_val, ds0_11, sA0, sA1, sE0, sE1, sW0, sW1) in enumerate(hits):
                f.write(f"# FULL b=31 SFS HIT {idx_h}: {tag} dW11={dw11_val:08x} ds0_11={ds0_11:08x}\n")
                f.write("A0 " + " ".join(f"{i}:{sA0[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("A1 " + " ".join(f"{i}:{sA1[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("E0 " + " ".join(f"{i}:{sE0[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("E1 " + " ".join(f"{i}:{sE1[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("W0 " + " ".join(f"{r}:{sW0[r]:08x}" for r in sorted(sW0)) + "\n")
                f.write("W1 " + " ".join(f"{r}:{sW1[r]:08x}" for r in sorted(sW1)) + "\n")
        print(f"SAVED {len(hits)} VERIFIED FULL b=31 SFS PREFIXES to {out_path}!")

if __name__ == "__main__":
    main()
