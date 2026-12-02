#!/usr/bin/env python3
"""
exp_r39_11f_sat_depth_probe.py — Fast 10-Core Depth & dE14=FREE Probe on M1 Max!
Key discovery from 11d: force_de14=True made hw17<=6 UNSAT in 4-7s, while dE14 is
COMPLETELY FREE for r=18..38! Also calibrates exact CaDiCaL solve time for pin=14,15,16!
"""
import sys, os, time, subprocess, argparse
from concurrent.futures import ThreadPoolExecutor

# Reuse exact builder & champion state from exp_r39_11d_v3_guided_sat_m1max
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_11d_v3_guided_sat_m1max as base

def run_probe(job):
    wid, tag, kw, seed, cadical, tout = job
    cnf, A0, A1, E0, E1 = base.build_guided_cnf(**kw)
    p = f"/tmp/r39_v3p_{wid}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    res = subprocess.run([cadical, "-q", f"--seed={seed}", "-t", str(tout), p], capture_output=True, text=True)
    dt = time.time() - t0
    try: os.remove(p)
    except OSError: pass
    st = {10: "SAT", 20: "UNSAT"}.get(res.returncode, f"TO({res.returncode})")
    if res.returncode != 10:
        return f"  [w{wid}] {tag:42s}: {st:6s} in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)})", None
    vals = {}
    for line in res.stdout.splitlines():
        if line.startswith("v "):
            for tok in line[2:].split():
                v = int(tok)
                if v != 0: vals[abs(v)] = 1 if v > 0 else 0
    def g(vec):
        x = 0
        for b, lit in enumerate(vec):
            bit = 0 if lit==cnf.ZERO else (1 if lit==cnf.ONE else (vals[abs(lit)] if lit>0 else 1-vals[abs(lit)]))
            x |= bit << b
        return x
    sA0 = {i: g(A0[i]) for i in range(7, 26)}; sA1 = {i: g(A1[i]) for i in range(7, 26)}
    sE0 = {i: g(E0[i]) for i in range(11, 26)}; sE1 = {i: g(E1[i]) for i in range(11, 26)}
    hw17 = bin(sE0[21]^sE1[21]).count("1"); hw16 = bin(sE0[20]^sE1[20]).count("1")
    hw15 = bin(sE0[19]^sE1[19]).count("1"); hw14 = bin(sE0[18]^sE1[18]).count("1")
    dE17 = (sE1[21]-sE0[21])&base.M
    msg = (f"  [w{wid}] {tag:42s}: SAT!!! in {dt:5.2f}s | hw(e17..14={hw17},{hw16},{hw15},{hw14}) "
           f"dE17={dE17:08x} dE16={(sE1[20]-sE0[20])&base.M:08x}")
    return msg, (tag, kw["dE19"], sA0, sA1, sE0, sE1)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cadical", required=True)
    ap.add_argument("--tout", type=int, default=35)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    jobs = [
        # Calibration: NO ban, must rediscover V2! Shows exact SAT depth wall!
        (0, "CAL pin16(r13..21) dE14=0 hw17<=8",     dict(dE19=0xfff80020, max_hw_e17=8, pin_champ_upto=16), 101, args.cadical, args.tout),
        (1, "CAL pin15(r12..21) dE14=0 hw17<=8",     dict(dE19=0xfff80020, max_hw_e17=8, pin_champ_upto=15), 202, args.cadical, args.tout),
        (2, "CAL pin14(r11..21) dE14=0 hw17<=8",     dict(dE19=0xfff80020, max_hw_e17=8, pin_champ_upto=14), 303, args.cadical, args.tout),
        # Check pin16 (r13..21, locks |T|=1,504,512!) with dE14=FREE & hw17<=7, <=6, <=5!
        (3, "pin16 dE14=FREE hw17<=7 hw16<=2 fff8",  dict(dE19=0xfff80020, max_hw_e17=7, pin_champ_upto=16, force_de14=False, max_hw_e15=4, max_hw_e16=2, max_hw_a16=4), 404, args.cadical, args.tout),
        (4, "pin16 dE14=FREE hw17<=6 hw16<=2 fff8",  dict(dE19=0xfff80020, max_hw_e17=6, pin_champ_upto=16, force_de14=False, max_hw_e15=4, max_hw_e16=2, max_hw_a16=4), 505, args.cadical, args.tout),
        (5, "pin16 dE14=FREE hw17<=6 hw16<=2 0007",  dict(dE19=0x0007ffe0, max_hw_e17=6, pin_champ_upto=16, force_de14=False, max_hw_e15=4, max_hw_e16=2, max_hw_a16=4), 606, args.cadical, args.tout),
        (6, "pin16 dE14=FREE hw17<=6 hw16<=3 0008",  dict(dE19=0x00080020, max_hw_e17=6, pin_champ_upto=16, force_de14=False, max_hw_e15=6, max_hw_e16=3, max_hw_a16=4), 707, args.cadical, args.tout),
        (7, "pin16 dE14=FREE hw17<=6 NO-e15/16-cap", dict(dE19=0x0007ffe0, max_hw_e17=6, pin_champ_upto=16, force_de14=False, max_hw_e15=None, max_hw_e16=None, max_hw_a16=None), 808, args.cadical, args.tout),
        (8, "pin16 dE14=FREE hw17<=7 NO-e15/16-cap", dict(dE19=0xfff80020, max_hw_e17=7, pin_champ_upto=16, force_de14=False, max_hw_e15=None, max_hw_e16=None, max_hw_a16=None), 909, args.cadical, args.tout),
        (9, "pin15 dE14=FREE hw17<=6 NO-e15/16-cap", dict(dE19=0x0007ffe0, max_hw_e17=6, pin_champ_upto=15, force_de14=False, max_hw_e15=None, max_hw_e16=None, max_hw_a16=None), 1010, args.cadical, args.tout),
    ]
    t0 = time.time()
    recs = []
    with ThreadPoolExecutor(max_workers=10) as ex:
        for msg, rec in ex.map(run_probe, jobs):
            print(msg, flush=True)
            if rec is not None: recs.append(rec)
    with open(args.out, "w") as f:
        for tag, de19, sA0, sA1, sE0, sE1 in recs:
            f.write(f"# {tag} dE19={de19:08x}\n")
            f.write("A0 " + " ".join(f"{sA0[i]:08x}" for i in range(7, 26)) + "\n")
            f.write("A1 " + " ".join(f"{sA1[i]:08x}" for i in range(7, 26)) + "\n")
            f.write("E0 " + " ".join(f"{sE0[i]:08x}" for i in range(11, 26)) + "\n")
            f.write("E1 " + " ".join(f"{sE1[i]:08x}" for i in range(11, 26)) + "\n")
    print(f"\nSolved {len(recs)}/10 probe spines in {time.time()-t0:.2f}s -> {args.out}")

if __name__ == "__main__":
    main()
