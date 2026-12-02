#!/usr/bin/env python3
import os, sys, time, subprocess, shutil
from concurrent.futures import ThreadPoolExecutor, as_completed
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_20l_b31_2v2_FULL_SFS as l20
import exp_r39_24d_b31_concrete_killshot as d24
import exp_r39_24g_v3_concrete_killshot as g24
import exp_r39_25e_pinL_freeR_killshot as e25

CADICAL = shutil.which("cadical") or "/opt/homebrew/bin/cadical"
ST = {10: "*** CONCRETE_AE_SAT!! ***", 20: "UNSAT"}

def run_cad(cnf, seed, tout, tag):
    p = f"/tmp/m25e_{os.getpid()}_{tag}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    res = subprocess.run([CADICAL, "-q", f"--seed={seed}", "-t", str(tout), p], capture_output=True, text=True)
    dt = time.time() - t0
    try: os.remove(p)
    except OSError: pass
    if res.returncode != 10: return res.returncode, dt, None
    vals = {}
    for line in res.stdout.splitlines():
        if line.startswith("v "):
            for tok in line[2:].split():
                v = int(tok)
                if v != 0: vals[abs(v)] = 1 if v > 0 else 0
    return 10, dt, vals

def main():
    b_f = d24.load_fronts("b31_24e_frontiers.txt")
    v3_f = g24.load_v3_fronts("v3_19g_frontiers.txt")
    p1 = sorted([f for f in b_f if f["par"] == 1], key=lambda f: bin(f["xA"][16]).count("1") + bin(f["xE"][16]).count("1"))
    p0 = sorted([f for f in b_f if f["par"] == 0], key=lambda f: bin(f["xA"][16]).count("1") + bin(f["xE"][16]).count("1"))

    TOUT = 120
    jobs = [
        (0, "b31 P1#1 (dE18=0, hw17<=8)",        True,  p1[1],   8, True,  (2,2), False, 301),
        (1, "b31 P1#2 (dE18=0, hw17<=8)",        True,  p1[2],   8, True,  (2,2), False, 302),
        (2, "b31 P1#3 (dE18=0, hw17<=8)",        True,  p1[3],   8, True,  (2,2), False, 303),
        (3, "b31 P1#4 (dE18=0, hw17<=8)",        True,  p1[4],   8, True,  (2,2), False, 304),
        (4, "b31 P1#5 (dE18=0, hw17<=9)",        True,  p1[5],   9, True,  (2,2), False, 305),
        (5, "b31 P0#0 (dE18=0, hw17<=8, B2!)",   True,  p0[0],   8, True,  (2,2), False, 306),
        (6, "b31 P0#1 (dE18=0, hw17<=8, B2!)",   True,  p0[1],   8, True,  (2,2), True,  307),
        (7, "b31 P1#0 (dE18=0, hw17<=9, free19)",True,  p1[0],   9, True,  None,  False, 308),
        (8, "V3  L#3  (dE18=free, hw17<=7)",     False, v3_f[3], 7, False, (2,2), False, 309),
        (9, "V3  L#9  (dE18=free, hw17<=7)",     False, v3_f[9], 7, False, (2,2), False, 310),
    ]
    print(f"=== [M1MAX 10-CORE 25e PIN(L)+FREE(R)] tout={TOUT}s ===", flush=True)
    def run_j(j):
        wid, name, is_b31, lf, hw17, z18, h1920, alt23, seed = j
        cnf, A0, A1, E0, E1 = e25.build_pinL_freeR(is_b31, lf, hw17, z18, h1920, (), alt23)
        rc, dt, vals = run_cad(cnf, seed, TOUT, f"m{wid}")
        extra = ""
        if rc == 10:
            cA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(10, 22)}
            cA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(10, 22)}
            cE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
            cE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
            h17 = bin(cE0[21]^cE1[21]).count("1"); h16 = bin(cE0[20]^cE1[20]).count("1")
            h15 = bin(cE0[19]^cE1[19]).count("1"); h14 = bin(cE0[18]^cE1[18]).count("1")
            dw11 = lf.get("dw11", 0)
            extra = f" | hw(21..18)=({h17},{h16},{h15},{h14}) xE21={cE0[21]^cE1[21]:08x}"
            with open(f"m1max_25e_SAT_{wid}.txt", "w") as fp:
                fp.write(f"# {name} dw11={dw11:08x}{extra}\n")
                fp.write("A0 " + " ".join(f"{i}:{cA0[i]:08x}" for i in range(10,22)) + "\n")
                fp.write("A1 " + " ".join(f"{i}:{cA1[i]:08x}" for i in range(10,22)) + "\n")
                fp.write("E0 " + " ".join(f"{i}:{cE0[i]:08x}" for i in range(11,22)) + "\n")
                fp.write("E1 " + " ".join(f"{i}:{cE1[i]:08x}" for i in range(11,22)) + "\n")
        label = ST.get(rc, "TO")
        return f"  [w{wid}] {name:38s}: {label:25s} in {dt:5.2f}s (cl={len(cnf.cl)}){extra}"

    with ThreadPoolExecutor(max_workers=10) as ex:
        for f in as_completed([ex.submit(run_j, j) for j in jobs]):
            print(f.result(), flush=True)

if __name__ == "__main__":
    main()
