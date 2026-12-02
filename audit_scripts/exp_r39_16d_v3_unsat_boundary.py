#!/usr/bin/env python3
"""
exp_r39_16d_v3_unsat_boundary.py — Sharp Free-A[18..21] V3 Boundary Proof (r=13..17, Unconstrained W16/W17)!

In exp_r39_16c, Shortcut-1 (hw17=7, +4.06b, exact V2 dE16=0x100) proved UNSAT in 2.10s even with ALL
concrete bits of A0[18..21] UNPINNED! Here we test:
  - Shortcut-1 with UNCONSTRAINED W16/W17 carries (use_linW=False — exact modular ds0/ds1!)
  - Top V3 hw(xE17)=6 tails (#1..#5, +4.82..+5.16b) with UNPINNED A0[18..21] against V2's r=13..16
    (both linW and nonlinW, and both pin16=True and pin16=False!).
  - Retains any UNSAT CNFs + SHA-256 hashes for reproducible machine-checkable proofs!
"""
import sys, os, time, hashlib, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13
import exp_r39_14a_v3_allout_m1max as a14
import exp_r39_16c_v3_righthalf_proof as c16

M = b13.M

def run_job(job):
    wid, tag, kw, seed, tout, save_name = job
    cnf, A0, A1, E0, E1 = c16.build_right_half(**kw)
    art_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "sat_artifacts")
    os.makedirs(art_dir, exist_ok=True)
    p = f"/tmp/r39_16d_{wid}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    h16 = hashlib.sha256(open(p, "rb").read()).hexdigest()[:16]
    t0 = time.time()
    res = subprocess.run(["/opt/homebrew/bin/cadical", "-q", f"--seed={seed}", "-t", str(tout), p],
                         capture_output=True, text=True)
    dt = time.time() - t0
    st = {10: "SAT", 20: "UNSAT"}.get(res.returncode, f"TO({res.returncode})")
    if st == "UNSAT" and save_name:
        dst = os.path.join(art_dir, save_name)
        os.replace(p, dst)
        return f"  [w{wid}] {tag:48s}: UNSAT  in {dt:6.2f}s (v={cnf.nv} cl={len(cnf.cl)} sha={h16}) [SAVED {save_name}]", st
    try: os.remove(p)
    except OSError: pass
    return f"  [w{wid}] {tag:48s}: {st:6s} in {dt:6.2f}s (v={cnf.nv} cl={len(cnf.cl)} sha={h16})", st

def main():
    tails_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "v3_top_tails.txt")
    recs = c13.load_v3_top(tails_path)
    s1 = a14.make_shortcut1_tuple()
    TOUT = 40
    jobs = [
        (0, "S1-hw7 (+4.06b) freeA pin14..16 (nonlinW!)",
         dict(fix_A18_21_v2=False, pin_left14_16_v2=True, pin_left16_v2=True, specific_v3=s1, enforce_r19_20=False, use_linW=False),
         101, TOUT, "c103_s1_hw7_freeA_nonlinW_unsat.cnf"),
        (1, "V3#1 (+5.16b) freeA pin14..16 (linW)",
         dict(fix_A18_21_v2=False, pin_left14_16_v2=True, pin_left16_v2=True, specific_v3=(recs[0][1],recs[0][2],recs[0][3],recs[0][4]), enforce_r19_20=False, use_linW=True),
         202, TOUT, "c103_v3_1_freeA_pin16_unsat.cnf"),
        (2, "V3#1 (+5.16b) freeA pin14..16 (nonlinW!)",
         dict(fix_A18_21_v2=False, pin_left14_16_v2=True, pin_left16_v2=True, specific_v3=(recs[0][1],recs[0][2],recs[0][3],recs[0][4]), enforce_r19_20=False, use_linW=False),
         303, TOUT, "c103_v3_1_freeA_pin16_nonlinW_unsat.cnf"),
        (3, "V3#2 (+4.92b) freeA pin14..16 (nonlinW!)",
         dict(fix_A18_21_v2=False, pin_left14_16_v2=True, pin_left16_v2=True, specific_v3=(recs[1][1],recs[1][2],recs[1][3],recs[1][4]), enforce_r19_20=False, use_linW=False),
         404, TOUT, "c103_v3_2_freeA_pin16_nonlinW_unsat.cnf"),
        (4, "V3#3 (+4.84b) freeA pin14..16 (nonlinW!)",
         dict(fix_A18_21_v2=False, pin_left14_16_v2=True, pin_left16_v2=True, specific_v3=(recs[2][1],recs[2][2],recs[2][3],recs[2][4]), enforce_r19_20=False, use_linW=False),
         505, TOUT, "c103_v3_3_freeA_pin16_nonlinW_unsat.cnf"),
        (5, "V3#4 (+4.84b) freeA pin14..16 (nonlinW!)",
         dict(fix_A18_21_v2=False, pin_left14_16_v2=True, pin_left16_v2=True, specific_v3=(recs[3][1],recs[3][2],recs[3][3],recs[3][4]), enforce_r19_20=False, use_linW=False),
         606, TOUT, "c103_v3_4_freeA_pin16_nonlinW_unsat.cnf"),
        (6, "V3#5 (+4.82b) freeA pin14..16 (nonlinW!)",
         dict(fix_A18_21_v2=False, pin_left14_16_v2=True, pin_left16_v2=True, specific_v3=(recs[4][1],recs[4][2],recs[4][3],recs[4][4]), enforce_r19_20=False, use_linW=False),
         707, TOUT, "c103_v3_5_freeA_pin16_nonlinW_unsat.cnf"),
        (7, "S1-hw7 (+4.06b) freeA pin14..15 d16FREE",
         dict(fix_A18_21_v2=False, pin_left14_16_v2=True, pin_left16_v2=False, specific_v3=s1, enforce_r19_20=False, use_linW=True),
         808, TOUT, "c103_s1_hw7_freeA_d16free_unsat.cnf"),
    ]
    print(f"[16d] Running 8 sharp free-A[18..21] V3 boundary proofs (nonlinW = unconstrained W16/W17 carries, tout={TOUT}s)...", flush=True)
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=8) as ex:
        for msg, _ in ex.map(run_job, jobs):
            print(msg, flush=True)
    print(f"\n[16d] Done in {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
