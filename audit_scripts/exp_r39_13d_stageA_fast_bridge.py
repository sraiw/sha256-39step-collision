#!/usr/bin/env python3
"""
exp_r39_13d_stageA_fast_bridge.py — Zero-W17 Fast Stage-A + Automatic Stage-B V3 Pipeline!
Eliminates W17 s0/s1 from Stage A using the exact algebraic bridge identity:
    dA[13] == dE[21] - 2*dA[17] - dS1(E[20]) - dCH(E[20],E[19],E[18]) - dW17 + dT2(A[16],A[15],A[14])
Any Stage-A SAT hit immediately triggers Stage B (FixedV3 r=8..17 connector solving E[11..17] + W[11,12,16,17])!
"""
import sys, os, time, subprocess, argparse
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13

M = b13.M

def build_stageA_now17(v3_A0, v3_A1, v3_E0, v3_E1, pin_da13=True, pin_da16_v2=False, max_hw_da16=None):
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(14, 22):
        A0[i] = cnf.vec()
        if i in (14, 15, 21): A1[i] = A0[i]
        elif i == 16 and pin_da16_v2: A1[i] = cnf.add2(A0[i], cnf.const32(b13.dA_v2[16]))
        elif i >= 18:
            j = i - 18
            d = (v3_A1[j] - v3_A0[j]) & M
            A1[i] = A0[i] if d == 0 else cnf.add2(A0[i], cnf.const32(d))
            xv = v3_A0[j] ^ v3_A1[j]
            for b in range(32):
                if (xv >> b) & 1:
                    cnf.eq_bit(A0[i][b], cnf.ONE if ((v3_A0[j] >> b) & 1) else cnf.ZERO)
                else:
                    cnf.eq_bit(A0[i][b], A1[i][b])
        else:
            A1[i] = cnf.vec()

    for i in range(18, 22):
        E0[i] = cnf.vec()
        if i >= 19:
            j = i - 18
            d = (v3_E1[j] - v3_E0[j]) & M
            E1[i] = E0[i] if d == 0 else cnf.add2(E0[i], cnf.const32(d))
            xv = v3_E0[j] ^ v3_E1[j]
            for b in range(32):
                if (xv >> b) & 1:
                    cnf.eq_bit(E0[i][b], cnf.ONE if ((v3_E0[j] >> b) & 1) else cnf.ZERO)
                else:
                    cnf.eq_bit(E0[i][b], E1[i][b])
        else:
            E1[i] = cnf.vec() # dE[18] free!

    # Exact r=18 differential equations (dE18=0, dA18=-2^30)
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    dMAJ18 = (((v3_A1[0] - v3_A0[0]) & M) + 0xc0000000) & M
    cnf.eq32(cnf.MAJ(A1[21], A1[20], A1[19]),
             cnf.add2(cnf.MAJ(A0[21], A0[20], A0[19]), cnf.const32(dMAJ18)))

    # 4 backward T2 state-links (idx = 18..21)
    for idx in range(18, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    # Exact zero-W17 algebraic bridge equation for dA[13] == dA_V2[13] (0x087a0ee0)!
    # dA[13] + 2*dA[17] + dS1(E20) + dCH(E20..18) + dW17 == dE[21] + dT2(A16..14)
    if pin_da13:
        t2_17_0 = cnf.add2(cnf.S0(A0[16]), cnf.MAJ(A0[16], A0[15], A0[14]))
        t2_17_1 = cnf.add2(cnf.S0(A1[16]), cnf.MAJ(A1[16], A1[15], A1[14]))
        lhs = cnf.add_many([cnf.const32((b13.dA_v2[13] + b13.dW_mod[17]) & M),
                            A1[17], A1[17], cnf.S1(E1[20]), cnf.CH(E1[20], E1[19], E1[18]), E0[21], t2_17_0])
        rhs = cnf.add_many([A0[17], A0[17], cnf.S1(E0[20]), cnf.CH(E0[20], E0[19], E0[18]), E1[21], t2_17_1])
        cnf.eq32(lhs, rhs)

    if max_hw_da16 is not None:
        # Sinz at_most_k on xA[16]
        lits = [cnf.xor2(A0[16][b], A1[16][b]) for b in range(32)]
        k = max_hw_da16; n = 32
        s = [[cnf.var() for _ in range(k)] for _ in range(n - 1)]
        cnf.cl.append([-lits[0], s[0][0]])
        for j in range(1, k): cnf.cl.append([-s[0][j]])
        for i in range(1, n - 1):
            cnf.cl.append([-lits[i], s[i][0]]); cnf.cl.append([-s[i-1][0], s[i][0]])
            for j in range(1, k):
                cnf.cl.append([-lits[i], -s[i-1][j-1], s[i][j]]); cnf.cl.append([-s[i-1][j], s[i][j]])
            cnf.cl.append([-lits[i], -s[i-1][k-1]])
        cnf.cl.append([-lits[n-1], -s[n-2][k-1]])

    return cnf, A0, A1, E0, E1

def solve_stageB_fixed(sA0, sA1, sE0, sE1, cadical, wid, tout=15):
    """FixedV3 Stage B: A[14..21], E[18..21] FIXED from Stage A -> solve E[11..17] + A[7..13] + W[11,12,16,17]!"""
    cnf = b13.CNF()
    A0 = {i: cnf.const32(sA0[i]) for i in range(14, 22)}
    A1 = {i: cnf.const32(sA1[i]) for i in range(14, 22)}
    E0 = {i: cnf.const32(sE0[i]) for i in range(18, 22)}
    E1 = {i: cnf.const32(sE1[i]) for i in range(18, 22)}
    for i in range(7, 14):
        A0[i] = cnf.vec()
        if i <= 11: A1[i] = A0[i]
        elif i == 12: A1[i] = cnf.add2(A0[i], cnf.const32(0x40000000))
        else: A1[i] = cnf.vec() # dA[13] free!
    for i in range(11, 18):
        E0[i] = cnf.vec()
        if i == 11: E1[i] = E0[i]
        elif i == 12: E1[i] = cnf.add2(E0[i], cnf.const32(0x40000000))
        else: E1[i] = cnf.vec()
    cnf.eq_bit(E0[12][30], cnf.ZERO)
    for idx in range(11, 18):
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
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)
    cnf.eq32(cnf.s0(W1[11]), cnf.add2(cnf.s0(W0[11]), cnf.const32(b13.ds0_11)))
    cnf.eq32(cnf.s0(W1[12]), cnf.add2(cnf.s0(W0[12]), cnf.const32(b13.ds0_12)))
    cnf.eq32(cnf.s0(W1[16]), cnf.add2(cnf.s0(W0[16]), cnf.const32(b13.ds0_16)))
    cnf.eq32(cnf.s1(W1[16]), cnf.add2(cnf.s1(W0[16]), cnf.const32(b13.ds1_16)))
    cnf.eq32(cnf.s0(W1[17]), cnf.add2(cnf.s0(W0[17]), cnf.const32(b13.ds0_17)))
    cnf.eq32(cnf.s1(W1[17]), cnf.add2(cnf.s1(W0[17]), cnf.const32(b13.ds1_17)))

    p = f"/tmp/r39_13dB_{wid}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    res = subprocess.run([cadical, "-q", "-t", str(tout), p], capture_output=True, text=True)
    dt = time.time() - t0
    try: os.remove(p)
    except OSError: pass
    st = {10: "SAT", 20: "UNSAT"}.get(res.returncode, f"TO({res.returncode})")
    if res.returncode != 10: return st, dt, None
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
    fA0 = {i: g(A0[i]) for i in range(7, 22)}; fA1 = {i: g(A1[i]) for i in range(7, 22)}
    fE0 = {i: g(E0[i]) for i in range(11, 22)}; fE1 = {i: g(E1[i]) for i in range(11, 22)}
    return st, dt, (fA0, fA1, fE0, fE1)

def run_job(job):
    wid, tag, de19, a0, a1, e0, e1, kw, seed, cadical, tout = job
    cnf, A0, A1, E0, E1 = build_stageA_now17(a0, a1, e0, e1, **kw)
    p = f"/tmp/r39_13dA_{wid}.cnf"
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
        return f"  [w{wid}] {tag:38s}: StageA={st:6s} in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)})", None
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
    sA0 = {i: g(A0[i]) for i in range(14, 22)}; sA1 = {i: g(A1[i]) for i in range(14, 22)}
    sE0 = {i: g(E0[i]) for i in range(18, 22)}; sE1 = {i: g(E1[i]) for i in range(18, 22)}
    hwA12 = bin(sA0[16]^sA1[16]).count("1")
    stB, dtB, full = solve_stageB_fixed(sA0, sA1, sE0, sE1, cadical, wid, tout=15)
    msg = f"  [w{wid}] {tag:38s}: StageA=SAT({dt:4.2f}s hwA12={hwA12:2d}) -> StageB={stB:6s}({dtB:4.2f}s)!"
    if full is not None:
        ok, why = b13.verify_spine(*full)
        msg += f" VERIFY={why}!!"
        return msg, (tag, de19, *full) if ok else None
    return msg, None

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cadical", required=True)
    ap.add_argument("--tails", required=True)
    ap.add_argument("--tout", type=int, default=25)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    recs = c13.load_v3_top(args.tails)
    def get_de19(hdr):
        for tok in hdr.split():
            if tok.startswith("dE19="): return int(tok[5:], 16)
        return 0xfff80020
    v2_a0 = [b13.Av0[i] for i in range(18, 22)]; v2_a1 = [b13.Av1[i] for i in range(18, 22)]
    v2_e0 = [b13.Ev0[i] for i in range(18, 22)]; v2_e1 = [b13.Ev1[i] for i in range(18, 22)]
    jobs = [
        (0, "CAL V2 dA13+dA16=V2 (zero-W17)",    0xfff80020, v2_a0, v2_a1, v2_e0, v2_e1, dict(pin_da13=True,  pin_da16_v2=True),  101, args.cadical, args.tout),
        (1, "V3 #1 (+5.16b) dA13=V2 (zero-W17)", get_de19(recs[0][0]), recs[0][1], recs[0][2], recs[0][3], recs[0][4], dict(pin_da13=True,  pin_da16_v2=False), 202, args.cadical, args.tout),
        (2, "V3 #2 (+4.92b) dA13=V2 (zero-W17)", get_de19(recs[1][0]), recs[1][1], recs[1][2], recs[1][3], recs[1][4], dict(pin_da13=True,  pin_da16_v2=False), 303, args.cadical, args.tout),
        (3, "V3 #3 (+4.84b) dA13=V2 (zero-W17)", get_de19(recs[2][0]), recs[2][1], recs[2][2], recs[2][3], recs[2][4], dict(pin_da13=True,  pin_da16_v2=False), 404, args.cadical, args.tout),
        (4, "V3 #4 (+4.84b) dA13=V2 (zero-W17)", get_de19(recs[3][0]), recs[3][1], recs[3][2], recs[3][3], recs[3][4], dict(pin_da13=True,  pin_da16_v2=False), 505, args.cadical, args.tout),
        (5, "V3 #7 (+4.80b) dA13=V2 (zero-W17)", get_de19(recs[6][0]), recs[6][1], recs[6][2], recs[6][3], recs[6][4], dict(pin_da13=True,  pin_da16_v2=False), 606, args.cadical, args.tout),
        (6, "V3 #1 (+5.16b) dA16=V2 only",       get_de19(recs[0][0]), recs[0][1], recs[0][2], recs[0][3], recs[0][4], dict(pin_da13=False, pin_da16_v2=True),  707, args.cadical, args.tout),
        (7, "V3 #2 (+4.92b) dA16=V2 only",       get_de19(recs[1][0]), recs[1][1], recs[1][2], recs[1][3], recs[1][4], dict(pin_da13=False, pin_da16_v2=True),  808, args.cadical, args.tout),
        (8, "V3 #1 (+5.16b) hwA12<=4 only",      get_de19(recs[0][0]), recs[0][1], recs[0][2], recs[0][3], recs[0][4], dict(pin_da13=False, max_hw_da16=4),     909, args.cadical, args.tout),
        (9, "V3 #7 (+4.80b) hwA12<=4 only",      get_de19(recs[6][0]), recs[6][1], recs[6][2], recs[6][3], recs[6][4], dict(pin_da13=False, max_hw_da16=4),    1010, args.cadical, args.tout),
    ]
    out_recs = []
    with ThreadPoolExecutor(max_workers=10) as ex:
        for msg, rec in ex.map(run_job, jobs):
            print(msg, flush=True)
            if rec is not None: out_recs.append(rec)
    with open(args.out, "w") as f:
        for tag, de19, sA0, sA1, sE0, sE1 in out_recs:
            f.write(f"# {tag} dE19={de19:08x}\n")
            f.write("A0 " + " ".join(f"{sA0.get(i,0):08x}" for i in range(7, 26)) + "\n")
            f.write("A1 " + " ".join(f"{sA1.get(i,0):08x}" for i in range(7, 26)) + "\n")
            f.write("E0 " + " ".join(f"{sE0.get(i,0):08x}" for i in range(11, 26)) + "\n")
            f.write("E1 " + " ".join(f"{sE1.get(i,0):08x}" for i in range(11, 26)) + "\n")
    print(f"\nSolved {len(out_recs)}/10 FULL StageA+StageB V3 SPINES -> {args.out}")

if __name__ == "__main__":
    main()
