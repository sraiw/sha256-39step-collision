#!/usr/bin/env python3
"""
exp_r39_14a_v3_allout_m1max.py — Final 18-Core All-Out Experiment B Push!
Mode 'm1max' (10 cores, 150s):
  - w0..w4: ALIVE hw(xE17)=6 V3 #4 (+4.84b) & V3 #5 (+4.82b) with free_16=True (5 diverse seeds & Stage-A states!)
  - w5..w9: Shortcut-1 hw(xE17)=7 (+4.06b) with EXACT V2 dE16=0x00000100 (Stage-A -> [cal6] free_16=False & True!)
Mode 'm3' (8 cores, 150s):
  - 8-seed CaDiCaL portfolio on V3 #4 & V3 #5 (free_16=True and free_15+16=True)!
"""
import sys, os, time, subprocess, argparse
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13
import exp_r39_13d_stageA_fast_bridge as d13

M = b13.M

# Shortcut-1 #5 (+4.06b vs V2!): hw17=7, dE17=7f7c1c01, xE17=80841c01, dE16=00000100 (EXACT V2!), dE15=10020000, dA15=eff5ff20
# Reconstruct exact A0/A1/E0/E1 diffs for Shortcut-1:
def make_shortcut1_tuple():
    # dA14 = 0x40000000 (1 bit!), dA15 = 0xeff5ff20, dA16 = 0xfcff0000 (x=05010000), dA17 = 0
    # dE15 = 0x10020000 (x=10020000), dE16 = 0x00000100 (x=00000100), dE17 = 0x7f7c1c01 (x=80841c01)
    # Construct valid words matching exact (x, d) via 2*(v0 & x) == (x - d) mod 2^32:
    def pair_from(x, d):
        rhs = (x - d) & M
        assert (rhs & 1) == 0
        v0 = (rhs >> 1) & 0x7FFFFFFF
        v1 = (v0 + d) & M
        assert (v0 ^ v1) == x, f"bad pair x={x:08x} d={d:08x} got {v0^v1:08x}"
        return v0, v1
    # Check dA15 = 0xeff5ff20: -2^28 - 2^19 - 2^17 - 2^8 + 2^5? Let's compute minimal NAF x for eff5ff20:
    def min_pair(d):
        best = 33; bp = (0, d)
        for neg in (0, 1):
            v = (0 - d) & M if neg else d; fv = 0
            for b in range(32):
                if v & 1:
                    if v & 2:
                        if not neg: fv |= 1 << b
                        v += 1
                    else:
                        if neg: fv |= 1 << b
                        v -= 1
                v >>= 1
            w = bin(fv ^ ((fv + d) & M)).count("1")
            if w < best: best = w; bp = (fv, (fv + d) & M)
        return bp
    a14_0, a14_1 = pair_from(0x40000000, 0x40000000)
    a15_0, a15_1 = min_pair(0xeff5ff20)
    a16_0, a16_1 = pair_from(0x05010000, 0xfcff0000)
    a17_0, a17_1 = 0, 0
    e15_0, e15_1 = pair_from(0x10020000, 0x10020000)
    e16_0, e16_1 = pair_from(0x00000100, 0x00000100)
    e17_0, e17_1 = pair_from(0x80841c01, 0x7f7c1c01)
    return ([a14_0, a15_0, a16_0, a17_0], [a14_1, a15_1, a16_1, a17_1],
            [0, e15_0, e16_0, e17_0],     [0, e15_1, e16_1, e17_1])

def harvest_A(tag, a0, a1, e0, e1, seed, cadical):
    cnf, A0, A1, E0, E1 = d13.build_stageA_now17(a0, a1, e0, e1, pin_da13=False, pin_da16_v2=True)
    p = f"/tmp/r39_14A_{seed}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    res = subprocess.run([cadical, "-q", f"--seed={seed}", "-t", "20", p], capture_output=True, text=True)
    try: os.remove(p)
    except OSError: pass
    if res.returncode != 10: return None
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
    return [g(A0[i]) for i in range(18, 22)], [g(A1[i]) for i in range(18, 22)]

def build_conn(fix_A0, fix_A1, v3_E0, v3_E1, free_16=True, free_15=False):
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 22):
        if i >= 18:
            A0[i] = cnf.const32(fix_A0[i - 18]); A1[i] = cnf.const32(fix_A1[i - 18])
        else:
            A0[i] = cnf.vec()
            if i == 17 or (free_16 and i == 16): A1[i] = cnf.vec()
            else: A1[i] = A0[i] if b13.dA_v2[i] == 0 else cnf.add2(A0[i], cnf.const32(b13.dA_v2[i]))
    for i in range(11, 22):
        E0[i] = cnf.vec()
        if i >= 19:
            j = i - 18; d = (v3_E1[j] - v3_E0[j]) & M
            E1[i] = E0[i] if d == 0 else cnf.add2(E0[i], cnf.const32(d))
            xv = v3_E0[j] ^ v3_E1[j]
            for b in range(32):
                if (xv >> b) & 1: cnf.eq_bit(E0[i][b], cnf.ONE if ((v3_E0[j] >> b) & 1) else cnf.ZERO)
                else: cnf.eq_bit(E0[i][b], E1[i][b])
        elif i in (17, 18) or (free_16 and i == 16) or (free_15 and i == 15):
            E1[i] = cnf.vec()
        else:
            E1[i] = E0[i] if b13.dE_v2[i] == 0 else cnf.add2(E0[i], cnf.const32(b13.dE_v2[i]))
    cnf.eq_bit(E0[12][30], cnf.ZERO)
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    for idx in range(11, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))
    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(b13.dW_mod[9])]))
    cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
             cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(b13.dW_mod[10])]))
    W0, W1 = {}, {}
    for r in (11, 12, 16, 17):
        W0[r] = cnf.vec(); W1[r] = cnf.add2(W0[r], cnf.const32(b13.dW_mod[r]))
        idx = r + 4; Kr = cnf.const32(b13.K[r])
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))
    for r in (13, 14, 15):
        idx = r + 4
        cnf.eq32(cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])]),
                 cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])]))
    cnf.eq32(cnf.s0(W1[11]), cnf.add2(cnf.s0(W0[11]), cnf.const32(b13.ds0_11)))
    cnf.eq32(cnf.s0(W1[12]), cnf.add2(cnf.s0(W0[12]), cnf.const32(b13.ds0_12)))
    cnf.eq32(cnf.s0(W1[16]), cnf.add2(cnf.s0(W0[16]), cnf.const32(b13.ds0_16)))
    cnf.eq32(cnf.s1(W1[16]), cnf.add2(cnf.s1(W0[16]), cnf.const32(b13.ds1_16)))
    cnf.eq32(cnf.s0(W1[17]), cnf.add2(cnf.s0(W0[17]), cnf.const32(b13.ds0_17)))
    cnf.eq32(cnf.s1(W1[17]), cnf.add2(cnf.s1(W0[17]), cnf.const32(b13.ds1_17)))
    return cnf, A0, A1, E0, E1

def run_w(job):
    wid, tag, de19, fa0, fa1, e0, e1, f16, f15, extra_flags, seed, cadical, tout = job
    cnf, A0, A1, E0, E1 = build_conn(fa0, fa1, e0, e1, free_16=f16, free_15=f15)
    p = f"/tmp/r39_14a_{wid}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    res = subprocess.run([cadical, "-q", f"--seed={seed}", "-t", str(tout)] + extra_flags + [p], capture_output=True, text=True)
    dt = time.time() - t0
    try: os.remove(p)
    except OSError: pass
    st = {10: "SAT", 20: "UNSAT"}.get(res.returncode, f"TO({res.returncode})")
    if res.returncode != 10:
        return f"  [w{wid}] {tag:38s}: {st:6s} in {dt:6.2f}s (v={cnf.nv} cl={len(cnf.cl)})", None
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
    sA0 = {i: g(A0[i]) for i in range(7, 22)}; sA1 = {i: g(A1[i]) for i in range(7, 22)}
    sE0 = {i: g(E0[i]) for i in range(11, 22)}; sE1 = {i: g(E1[i]) for i in range(11, 22)}
    ok, why = b13.verify_spine(sA0, sA1, sE0, sE1)
    hw17 = bin(sE0[21]^sE1[21]).count("1"); diff = bin((sA0[8]^sA0[7])^(~sE0[12]&M)).count("1")
    return f"  [w{wid}] {tag:38s}: SAT!!! ({why}) in {dt:6.2f}s | hw17={hw17} diff={diff} dE17={(sE1[21]-sE0[21])&M:08x}", (tag, de19, sA0, sA1, sE0, sE1) if ok else None

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cadical", required=True)
    ap.add_argument("--tails", required=True)
    ap.add_argument("--mode", choices=["m1max", "m3"], required=True)
    ap.add_argument("--tout", type=int, default=145)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    recs = c13.load_v3_top(args.tails)
    r4 = recs[3]; r5 = recs[4] # V3 #4 (+4.84b) & V3 #5 (+4.82b)
    s1_a0, s1_a1, s1_e0, s1_e1 = make_shortcut1_tuple()

    # Known alive Stage-A states for V3 #4 and V3 #5 from task-6965:
    A4_0 = [0x94abdfc5, 0xfdd6af9f, 0xe45d5754, 0x6f282d03]
    A4_1 = [(A4_0[j] + ((r4[2][j]-r4[1][j])&M))&M for j in range(4)]
    A5_0 = [0x16d44275, 0x7c3b300f, 0x04517dee, 0x047551ba]
    A5_1 = [(A5_0[j] + ((r5[2][j]-r5[1][j])&M))&M for j in range(4)]

    jobs = []
    if args.mode == "m1max":
        # Harvest 3 Stage-A states for Shortcut-1 (hw17=7, dE16=0x100 exact V2!)
        s1_As = []
        for sd in (101, 202, 303, 404, 505):
            h = harvest_A("S1", s1_a0, s1_a1, s1_e0, s1_e1, sd, args.cadical)
            if h is not None: s1_As.append(h)
            if len(s1_As) >= 3: break
        print(f"[m1max] Harvested {len(s1_As)} Stage-A states for Shortcut-1 (hw17=7, dE16=0x100). Launching 10 workers ({args.tout}s)...", flush=True)
        jobs = [
            (0, "V3#4 (+4.84b) f16 s1001",         0x00080020, A4_0, A4_1, r4[3], r4[4], True,  False, [], 1001, args.cadical, args.tout),
            (1, "V3#4 (+4.84b) f16 s2002 ph=0",    0x00080020, A4_0, A4_1, r4[3], r4[4], True,  False, ["--phase=false"], 2002, args.cadical, args.tout),
            (2, "V3#4 (+4.84b) f16 s3003 ri=100",  0x00080020, A4_0, A4_1, r4[3], r4[4], True,  False, ["--restartint=100"], 3003, args.cadical, args.tout),
            (3, "V3#5 (+4.82b) f16 s4004",         0xfff80020, A5_0, A5_1, r5[3], r5[4], True,  False, [], 4004, args.cadical, args.tout),
            (4, "V3#5 (+4.82b) f16 s5005 ph=0",    0xfff80020, A5_0, A5_1, r5[3], r5[4], True,  False, ["--phase=false"], 5005, args.cadical, args.tout),
        ]
        for k in range(5):
            if s1_As:
                sa0, sa1 = s1_As[k % len(s1_As)]
                f16 = (k >= 2)
                jobs.append((5 + k, f"S1-hw7 (+4.06b) dE16=V2 f16={int(f16)} k{k}", 0xfff80020, sa0, sa1, s1_e0, s1_e1, f16, False, [], 6006 + k*77, args.cadical, args.tout))
    else:
        print(f"[m3] Launching 8-worker portfolio on V3#4 & V3#5 ({args.tout}s)...", flush=True)
        jobs = [
            (0, "V3#4 f16+f15 s7001",        0x00080020, A4_0, A4_1, r4[3], r4[4], True, True,  [], 7001, args.cadical, args.tout),
            (1, "V3#4 f16+f15 s7002 ph=0",   0x00080020, A4_0, A4_1, r4[3], r4[4], True, True,  ["--phase=false"], 7002, args.cadical, args.tout),
            (2, "V3#4 f16     s7003 ri=20",  0x00080020, A4_0, A4_1, r4[3], r4[4], True, False, ["--restartint=20"], 7003, args.cadical, args.tout),
            (3, "V3#4 f16     s7004 stab=0", 0x00080020, A4_0, A4_1, r4[3], r4[4], True, False, ["--stabilize=false"], 7004, args.cadical, args.tout),
            (4, "V3#5 f16+f15 s7005",        0xfff80020, A5_0, A5_1, r5[3], r5[4], True, True,  [], 7005, args.cadical, args.tout),
            (5, "V3#5 f16+f15 s7006 ph=0",   0xfff80020, A5_0, A5_1, r5[3], r5[4], True, True,  ["--phase=false"], 7006, args.cadical, args.tout),
            (6, "V3#5 f16     s7007 ri=20",  0xfff80020, A5_0, A5_1, r5[3], r5[4], True, False, ["--restartint=20"], 7007, args.cadical, args.tout),
            (7, "V3#5 f16     s7008 stab=0", 0xfff80020, A5_0, A5_1, r5[3], r5[4], True, False, ["--stabilize=false"], 7008, args.cadical, args.tout),
        ]

    solved = []
    with ThreadPoolExecutor(max_workers=len(jobs)) as ex:
        for msg, rec in ex.map(run_w, jobs):
            print(msg, flush=True)
            if rec is not None: solved.append(rec)
    with open(args.out, "w") as f:
        for tag, de19, sA0, sA1, sE0, sE1 in solved:
            f.write(f"# {tag} dE19={de19:08x}\n")
            f.write("A0 " + " ".join(f"{sA0.get(i,0):08x}" for i in range(7, 26)) + "\n")
            f.write("A1 " + " ".join(f"{sA1.get(i,0):08x}" for i in range(7, 26)) + "\n")
            f.write("E0 " + " ".join(f"{sE0.get(i,0):08x}" for i in range(11, 26)) + "\n")
            f.write("E1 " + " ".join(f"{sE1.get(i,0):08x}" for i in range(11, 26)) + "\n")
    print(f"\n[{args.mode}] Solved {len(solved)}/{len(jobs)} FULL V3 spines -> {args.out}")

if __name__ == "__main__":
    main()
