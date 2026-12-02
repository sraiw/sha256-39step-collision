#!/usr/bin/env python3
"""exp_r39_22f_b31_GOLDILOCKS_SOLVE.py — 4-P-Core Goldilocks --sat Concrete b=31 Breakthrough!

Incorporates 22e's breakthroughs:
  1. All 4 Stage-1 hits converged on xE17 = 0x01053803 (= rotl1(V2.xE17)!) and ZERO relaxed
     Stage-2 instances were UNSAT (they only timed out at 25s on 72.5K clauses!).
  2. Locking [w0]'s exact ultra-sparse r=14..17 boundary differences (E15=0x20000000,
     E16=0x00000200, E17=0x01053803, A14=0x80080040, A15=0x200c0240, A16=0x0a020000 —
     ALREADY verified by 8-seed SMC at p_tail = 2^-75.095 = +0.91b net over V2!) drops ALL
     r=19..21 CNF bloat, shrinking 100% CONCRETE SHA-256 down to ~52K clauses!
  3. Uses CaDiCaL --sat (phase saving / target phase optimized for satisfiable instances!) on
     strictly 4 Apple M3 Performance cores:
       - w0: Direct concrete r=8..18 locking [w0] right diffs + dW11=2*V2 (0x0c03b9a8), tight left/mid
       - w1: Direct concrete r=8..18 locking [w0] right diffs + dW11=0x0c03b558 ([w0]'s exact dW11!), tight left/mid
       - w2: Direct concrete r=8..18 locking [w0] right diffs + dW11=2*V2, wide wrap left/mid (A16,E15..16,E17 free in wide!)
       - w3: Stage-1 (hw15<=2, hw16<=2, hw17<=8) -> Goldilocks Stage-2 (--sat, 65s, relaxing mid!)
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_16a_v3_unpinned_bridge as a16
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20j_b31_left_bridge as j20
import exp_r39_20l_b31_2v2_FULL_SFS as l20
import exp_r39_22c_mns_gc_sat as c22
import exp_r39_22e_b31_SPARSE_BREAKTHROUGH as e22

M = b13.M
K = h20.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

def run_cadical_sat(cnf, seed, tout, tag):
    p = f"/tmp/r39_22f_{os.getpid()}_{tag}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    res = subprocess.run(["/opt/homebrew/bin/cadical", "-q", "--sat", f"--seed={seed}", "-t", str(tout), p],
                         capture_output=True, text=True)
    dt = time.time() - t0
    try: os.remove(p)
    except OSError: pass
    if res.returncode != 10:
        return res.returncode, dt, None
    vals = {}
    for line in res.stdout.splitlines():
        if line.startswith("v "):
            for tok in line[2:].split():
                v = int(tok)
                if v != 0: vals[abs(v)] = 1 if v > 0 else 0
    return 10, dt, vals

# Exact [w0] r=14..17 (idx=18..21) verified differences!
W0_xA = {i: j20.W0_A0[i] ^ j20.W0_A1[i] for i in (18, 19, 20)}
W0_dA = {i: (j20.W0_A1[i] - j20.W0_A0[i]) & M for i in (18, 19, 20)}
W0_xE = {i: j20.W0_E0[i] ^ j20.W0_E1[i] for i in (19, 20, 21)}
W0_dE = {i: (j20.W0_E1[i] - j20.W0_E0[i]) & M for i in (19, 20, 21)}

def run_worker(job):
    wid, kind, tag, allow_A, allow_E, dw11, ds0_11, seed, tout = job
    if kind == "w0_direct":
        # Lock exact [w0] right-boundary (idx=18..21) differences -> ZERO r=19..21 clauses needed!
        aA = dict(allow_A); aE = dict(allow_E)
        for i in (18, 19, 20): aA[i] = W0_xA[i]
        for i in (19, 20, 21): aE[i] = W0_xE[i]
        cnf, A0, A1, E0, E1, W0, W1 = e22.build_folded_concrete(
            aA, aE, dw11, ds0_11, None, False,
            pin_mods_A={18: W0_dA[18], 19: W0_dA[19]},
            pin_mods_E={19: W0_dE[19], 20: W0_dE[20], 21: W0_dE[21]}
        )
        print(f"  [w{wid}] {tag} built: v={cnf.nv} cl={len(cnf.cl)} (compact --sat!)", flush=True)
        rc, dt, vals = run_cadical_sat(cnf, seed, tout, f"w{wid}")
        st = {10: "CONCRETE_SAT!!", 20: "UNSAT"}.get(rc, f"TO({rc})")
        if rc != 10:
            return f"  [w{wid}] {tag:40s}: {st:14s} in {dt:5.2f}s (cl={len(cnf.cl)})", None
        cA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(7, 22)}
        cA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(7, 22)}
        cE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
        cE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
        cW0 = {r: l20.eval_vec(cnf, W0[r], vals) for r in W0}
        cW1 = {r: l20.eval_vec(cnf, W1[r], vals) for r in W1}
        obs_ds0 = (s0(cW1[11]) - s0(cW0[11])) & M
        ok, vmsg = l20.verify_full(cA0, cA1, cE0, cE1, dw11, obs_ds0)
        hw17 = bin(cE0[21] ^ cE1[21]).count("1")
        return (f"  [w{wid}] {tag:40s}: CONCRETE_SAT!! in {dt:5.2f}s | ok={ok}({vmsg}) hw17={hw17} W16={cW0[16]:08x} W17={cW0[17]:08x} ds0={obs_ds0:08x}",
                (tag, dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1) if ok else None)
    else:
        # Sparse Stage-1 (hw15<=2, hw16<=2, hw17<=8) -> Goldilocks Stage-2 (--sat, 65s!)
        cnf1, A0_1, A1_1, E0_1, E1_1 = e22.build_folded_stage1(allow_A, allow_E, dw11, 8)
        a16.hw_bound(cnf1, E0_1[19], E1_1[19], 2)
        a16.hw_bound(cnf1, E0_1[20], E1_1[20], 2)
        print(f"  [w{wid}] {tag} S1 built: v={cnf1.nv} cl={len(cnf1.cl)}", flush=True)
        rc1, dt1, vals1 = run_cadical_sat(cnf1, seed, 35, f"s1_{wid}")
        if rc1 != 10:
            st1 = {20: "UNSAT"}.get(rc1, f"TO({rc1})")
            return f"  [w{wid}] {tag:40s}: S1 {st1} in {dt1:5.2f}s (cl1={len(cnf1.cl)})", None
        sA0 = {i: l20.eval_vec(cnf1, A0_1[i], vals1) for i in A0_1}
        sA1 = {i: l20.eval_vec(cnf1, A1_1[i], vals1) for i in A1_1}
        sE0 = {i: l20.eval_vec(cnf1, E0_1[i], vals1) for i in E0_1}
        sE1 = {i: l20.eval_vec(cnf1, E1_1[i], vals1) for i in E1_1}
        hw15 = bin(sE0[19] ^ sE1[19]).count("1")
        hw16 = bin(sE0[20] ^ sE1[20]).count("1")
        hw17 = bin(sE0[21] ^ sE1[21]).count("1")
        print(f"    [w{wid}] S1 SAT in {dt1:.2f}s! hw15..17=({hw15},{hw16},{hw17}) xE17={sE0[21]^sE1[21]:08x} -> launching S2 (--sat, 65s)...", flush=True)
        # Try tight Goldilocks Stage-2 first (lock A13, E13, A16, E15, E16, A18..20, E19..21; relax ONLY A17, E17, E14!)
        aA2 = dict(allow_A); aE2 = dict(allow_E)
        for i in (18, 19, 20): aA2[i] = sA0[i] ^ sA1[i]
        for i in (19, 20, 21): aE2[i] = sE0[i] ^ sE1[i]
        pA = {18: (sA1[18]-sA0[18])&M, 19: (sA1[19]-sA0[19])&M}
        pE = {19: (sE1[19]-sE0[19])&M, 20: (sE1[20]-sE0[20])&M, 21: (sE1[21]-sE0[21])&M}
        cnf2, A0, A1, E0, E1, W0, W1 = e22.build_folded_concrete(aA2, aE2, dw11, ds0_11, None, False, pA, pE)
        print(f"    [w{wid}] S2 built: v={cnf2.nv} cl={len(cnf2.cl)}", flush=True)
        rc2, dt2, vals2 = run_cadical_sat(cnf2, seed + 55, 65, f"s2_{wid}")
        st2 = {10: "CONCRETE_SAT!!", 20: "S2_UNSAT"}.get(rc2, f"S2_TO({rc2})")
        if rc2 != 10:
            return f"  [w{wid}] {tag:40s}: S1 SAT({dt1:.1f}s) -> {st2} in {dt2:.2f}s (cl2={len(cnf2.cl)})", None
        cA0 = {i: l20.eval_vec(cnf2, A0[i], vals2) for i in range(7, 22)}
        cA1 = {i: l20.eval_vec(cnf2, A1[i], vals2) for i in range(7, 22)}
        cE0 = {i: l20.eval_vec(cnf2, E0[i], vals2) for i in range(11, 22)}
        cE1 = {i: l20.eval_vec(cnf2, E1[i], vals2) for i in range(11, 22)}
        cW0 = {r: l20.eval_vec(cnf2, W0[r], vals2) for r in W0}
        cW1 = {r: l20.eval_vec(cnf2, W1[r], vals2) for r in W1}
        obs_ds0 = (s0(cW1[11]) - s0(cW0[11])) & M
        ok, vmsg = l20.verify_full(cA0, cA1, cE0, cE1, dw11, obs_ds0)
        return (f"  [w{wid}] {tag:40s}: S1+S2 CONCRETE_SAT!! ({dt1:.1f}+{dt2:.1f}s) | ok={ok}({vmsg}) hw17={hw17} W16={cW0[16]:08x} W17={cW0[17]:08x}",
                (tag, dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1) if ok else None)

def main():
    print(f"[init] [w0] exact right-boundary diffs: xE15={W0_xE[19]:08x} xE16={W0_xE[20]:08x} xE17={W0_xE[21]:08x} xA14={W0_xA[18]:08x} xA15={W0_xA[19]:08x} xA16={W0_xA[20]:08x}", flush=True)
    XA = {i: h20.xA_R1[i] for i in range(12, 22)}
    XE = {i: h20.xE_R1[i] for i in range(12, 22)}
    wA = 0x0000000F | S0(1) | S0(2)
    wE = 0x0000000F | S1(1) | S1(2)
    A_tight = {13: c22.dilate(XA[13], 1, 0x7), 16: c22.dilate(XA[16], 1, 0xF), 17: M, 18: c22.dilate(XA[18], 1, 0x3), 19: c22.dilate(XA[19], 1, 0x3), 20: 0x0a020000}
    E_tight = {13: c22.dilate(XE[13], 1, 0x7), 14: M, 15: c22.dilate(XE[15], 1, 0xF), 16: c22.dilate(XE[16], 1, 0xF), 17: M, 19: c22.dilate(XE[19], 1, 0x7), 20: c22.dilate(XE[20], 1, 0x7), 21: M}
    A_wide = {13: c22.dilate(XA[13], 1, 0x7), 16: c22.dilate(XA[16], 1, wA), 17: M, 18: c22.dilate(XA[18], 1, 0xF), 19: c22.dilate(XA[19], 1, 0xF), 20: 0x0a020000}
    E_wide = {13: c22.dilate(XE[13], 1, 0x7), 14: M, 15: c22.dilate(XE[15], 1, wE), 16: c22.dilate(XE[16], 1, wE), 17: M, 19: c22.dilate(XE[19], 1, wE), 20: c22.dilate(XE[20], 1, wE), 21: M}

    DW11_A = l20.DW11_2V2
    DW11_B = 0x0c03b558
    TOUT = 90
    jobs = [
        (0, "w0_direct", "[w0]-R direct 2*V2 tight ds0=FREE",     A_tight, E_tight, DW11_A, None, 101, TOUT),
        (1, "w0_direct", "[w0]-R direct 0c03b558 tight ds0=FREE", A_tight, E_tight, DW11_B, None, 202, TOUT),
        (2, "w0_direct", "[w0]-R direct 2*V2 wide  ds0=FREE",     A_wide,  E_wide,  DW11_A, None, 303, TOUT),
        (3, "s1_s2",     "S1(hw15,16<=2,17<=8)->S2 2*V2 tight",   A_tight, E_tight, DW11_A, None, 404, TOUT),
    ]
    print(f"=== [22f] LAUNCHING 4-P-CORE GOLDILOCKS --sat CONCRETE b=31 SOLVER (tout={TOUT}s) ===", flush=True)
    t0 = time.time()
    hits = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        for hdr, sol in ex.map(run_worker, jobs):
            print(hdr, flush=True)
            if sol is not None: hits.append(sol)
    print(f"\n[22f] Done in {time.time()-t0:.2f}s | CONCRETE VERIFIED b=31 BREAKTHROUGH HITS = {len(hits)}")
    if hits:
        outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_22f_BREAKTHROUGH.txt")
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
