#!/usr/bin/env python3
"""
exp_r39_19k_all56_fast_filter.py — Fast 4-Thread Scan of ALL 57 Known V3 Tails on the 0.45s A-Side+r17 Core!
Tests V2's exact (A13..16) against:
  - S1-hw7 (+4.06b)
  - All 32 tails in v3_top_tails.txt (+3.94..+5.16b)
  - All 24 tails in v3_fixedAv2.txt (+4.08..+5.06b, using V2's exact A[18..21] diffs!)
Any tail that returns SAT (or survives 8s without UNSAT) is immediately escalated to full r=13..17!
"""
import sys, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13
import exp_r39_14a_v3_allout_m1max as a14
import exp_r39_19i_core_and_frontiers as i19

M = b13.M

def run_one(job):
    wid, tag, v2_fr, v3_t, tout = job
    cnf, A0, A1, E0, E1 = i19.build_custom_rh(v2_fr, v3_t, rounds_E=(17,), pin_x=True)
    p = f"/tmp/r39_19k_{os.getpid()}_{wid}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    res = subprocess.run(["/opt/homebrew/bin/cadical", "-q", "--seed=101", "-t", str(tout), p],
                         capture_output=True, text=True)
    dt = time.time() - t0
    try: os.remove(p)
    except OSError: pass
    st = {10: "SAT", 20: "UNSAT"}.get(res.returncode, f"TO({res.returncode})")
    return wid, tag, st, dt

def main():
    v2_fr = (
        b13.dE_v2[13], b13.dA_v2[13], b13.dE_v2[14], b13.dE_v2[15], b13.dE_v2[16], b13.dA_v2[16],
        b13.Ev0[13]^b13.Ev1[13], b13.Av0[13]^b13.Av1[13], b13.Ev0[14]^b13.Ev1[14],
        b13.Ev0[15]^b13.Ev1[15], b13.Ev0[16]^b13.Ev1[16], b13.Av0[16]^b13.Av1[16]
    )
    v2_a0 = [b13.Av0[i] for i in range(18, 22)]
    v2_a1 = [b13.Av1[i] for i in range(18, 22)]
    v2_e0 = [b13.Ev0[i] for i in range(18, 22)]
    v2_e1 = [b13.Ev1[i] for i in range(18, 22)]

    dirp = os.path.dirname(os.path.abspath(__file__))
    recs = c13.load_v3_top(os.path.join(dirp, "v3_top_tails.txt"))
    fix_tails = b13.load_tails(os.path.join(dirp, "v3_fixedAv2.txt"))
    s1 = a14.make_shortcut1_tuple()

    jobs = [(0, "CAL V2 (must be SAT!)", v2_fr, (v2_a0, v2_a1, v2_e0, v2_e1), 5)]
    jobs.append((1, "S1-hw7 (+4.06b)", v2_fr, s1, 5))
    wid = 2
    for idx, (hdr, a0, a1, e0, e1) in enumerate(recs):
        jobs.append((wid, f"top#{idx+1:02d} {hdr[:36]}", v2_fr, (a0, a1, e0, e1), 5)); wid += 1
    for idx, (hdr, e0, e1) in enumerate(fix_tails):
        jobs.append((wid, f"fixA#{idx+1:02d} {hdr[:35]}", v2_fr, (v2_a0, v2_a1, e0, e1), 5)); wid += 1

    print(f"[19k] Scanning {len(jobs)} tails on V2 A13..16 + r17+links17..21 (4 threads, tout=5s)...", flush=True)
    t0 = time.time()
    counts = {"SAT": 0, "UNSAT": 0, "TO": 0}
    survivors = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        for wid, tag, st, dt in ex.map(run_one, jobs):
            key = st if st in ("SAT", "UNSAT") else "TO"
            counts[key] += 1
            if st != "UNSAT" or wid < 4:
                print(f"  [{wid:2d}] {tag:48s}: {st:6s} in {dt:5.2f}s", flush=True)
            if st != "UNSAT" and wid > 0:
                survivors.append((wid, tag, st, dt))
    print(f"\n[19k] Done in {time.time()-t0:.2f}s | SAT={counts['SAT']} UNSAT={counts['UNSAT']} TO={counts['TO']} (out of {len(jobs)})")
    print(f"      Non-UNSAT V3 survivors: {len(survivors)}")

if __name__ == "__main__":
    main()
