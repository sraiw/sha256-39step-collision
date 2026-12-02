#!/usr/bin/env python3
"""
exp_r39_19t_save_certs_and_check_survivors.py —
  1. Check top pinE14=False r=12..17 d16-free survivors (fixA#02, fixA#03, S1-807c, S1-807d) at tout=25s!
  2. Save clean, minimal (~27.7k clauses, ZERO r=13..16, ZERO E[13..16]!) r17+links UNSAT certificates
     with default CaDiCaL flags (0.27-0.52s verification time!) for S1-hw7, V3#1, V3#2, V3#5, 19l#06!
"""
import sys, os, time, hashlib, subprocess
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13
import exp_r39_14a_v3_allout_m1max as a14
import exp_r39_19o_push_19l15_and_807 as o19
import exp_r39_19q_s1_807_and_fixA_proof as q19
import exp_r39_19r_final_push as r19

def run_job(job):
    wid, tag, builder, seed, tout, save = job
    cnf, A0, A1, E0, E1 = builder()
    p = f"/tmp/r39_19t_{os.getpid()}_{wid}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    res = subprocess.run(["/opt/homebrew/bin/cadical", "-q", f"--seed={seed}", "-t", str(tout), p],
                         capture_output=True, text=True)
    dt = time.time() - t0
    st = {10: "SAT", 20: "UNSAT"}.get(res.returncode, f"TO({res.returncode})")
    extra = ""
    if st == "UNSAT" and save:
        h16 = hashlib.sha256(open(p, "rb").read()).hexdigest()[:16]
        dst = os.path.join(os.path.dirname(os.path.abspath(__file__)), "sat_artifacts", save)
        os.replace(p, dst)
        extra = f" [SAVED {save} sha={h16}]"
    else:
        try: os.remove(p)
        except OSError: pass
    return f"  [w{wid:2d}] {tag:46s}: {st:6s} in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)}){extra}"

def main():
    dirp = os.path.dirname(os.path.abspath(__file__))
    recs = c13.load_v3_top(os.path.join(dirp, "v3_top_tails.txt"))
    fix_tails = b13.load_tails(os.path.join(dirp, "v3_fixedAv2.txt"))
    l_recs = c13.load_v3_top(os.path.join(dirp, "v3_19l_de14zero.txt"))
    s1 = a14.make_shortcut1_tuple()
    s1_807s = q19.make_s1_807_tails()
    v2_a0 = [b13.Av0[i] for i in range(18, 22)]; v2_a1 = [b13.Av1[i] for i in range(18, 22)]

    fa2 = (v2_a0, v2_a1, fix_tails[1][1], fix_tails[1][2])
    fa3 = (v2_a0, v2_a1, fix_tails[2][1], fix_tails[2][2])
    l6  = (l_recs[5][1], l_recs[5][2], l_recs[5][3], l_recs[5][4])

    jobs = [
        # Minimal 0.3s r17+links UNSAT certificates (default CaDiCaL!)
        (0, "S1-hw7 (+4.06b) freeA r17+links (NO r13..16!)", lambda: o19.build_custom(s1, None, (17,), False, False), 101, 10, "c104_s1_r17_unsat.cnf"),
        (1, "V3#1   (+5.16b) freeA r17+links (NO r13..16!)", lambda: o19.build_custom((recs[0][1],recs[0][2],recs[0][3],recs[0][4]), None, (17,), False, False), 101, 10, "c104_v3_1_r17_unsat.cnf"),
        (2, "V3#2   (+4.92b) freeA r17+links (NO r13..16!)", lambda: o19.build_custom((recs[1][1],recs[1][2],recs[1][3],recs[1][4]), None, (17,), False, False), 101, 10, "c104_v3_2_r17_unsat.cnf"),
        (3, "V3#5   (+4.82b) freeA r17+links (NO r13..16!)", lambda: o19.build_custom((recs[4][1],recs[4][2],recs[4][3],recs[4][4]), None, (17,), False, False), 101, 10, "c104_v3_5_r17_unsat.cnf"),
        (4, "19l#06 (+4.77b 0x807 hw6) freeA r17+links",     lambda: o19.build_custom(l6, None, (17,), False, True), 101, 10, "c104_19l6_807_r17_unsat.cnf"),
        # Also save 0.09s/0.29s r12..17 d16-FREE fixA=V2 UNSAT certs + 25s check on pinE14=F survivors!
        (5, "fixA#02 (+4.98b) r12..17 fixA=V2 d16F pinE14=T", lambda: r19.build_r12_17_fixA_d16free(fa2, True), 102, 10, "c104_fixA2_r12_17_d16free_unsat.cnf"),
        (6, "fixA#02 (+4.98b) r12..17 fixA=V2 d16F pinE14=F", lambda: r19.build_r12_17_fixA_d16free(fa2, False), 102, 25, "c104_fixA2_r12_17_d16free_freeE14_unsat.cnf"),
        (7, "fixA#03 (+4.95b) r12..17 fixA=V2 d16F pinE14=F", lambda: r19.build_r12_17_fixA_d16free(fa3, False), 103, 25, "c104_fixA3_r12_17_d16free_freeE14_unsat.cnf"),
        (8, "S1-807c (+4.06b) r12..17 fixA=V2 d16F pinE14=F", lambda: r19.build_r12_17_fixA_d16free(s1_807s[2][1], False), 104, 25, "c104_s1_807c_r12_17_d16free_unsat.cnf"),
        (9, "S1-807d (+4.06b) r12..17 fixA=V2 d16F pinE14=F", lambda: r19.build_r12_17_fixA_d16free(s1_807s[3][1], False), 105, 25, "c104_s1_807d_r12_17_d16free_unsat.cnf"),
    ]
    print("[19t] Saving minimal UNSAT certificates & checking r12..17 d16-free pinE14=F survivors (4 threads)...", flush=True)
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=4) as ex:
        for msg in ex.map(run_job, jobs):
            print(msg, flush=True)
    print(f"\n[19t] Done in {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
