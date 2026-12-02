#!/usr/bin/env python3
"""
exp_r39_13e_v3_linearW_connect_m1max.py — Linearized-W 10-Core V3 Connector on M1 Max!
Key algebraic speedup:
  Replaces ALL 6 nonlinear 32-bit s0/s1 modular adders on W[11], W[12], W[16], W[17]
  with exact bit-level linear XOR constraints via 2*(x & mask) == (mask - d) mod 2^32,
  deleting ~15,000 clauses!
Connects top hw(xE17)=6 V3 tails from v3_top_tails.txt (+4.78..+5.16 bits vs V2!) using
EACH V3 tail's OWN matched (dA[18..21], xA[18..20], dE[19..21], xE[19..21]), ALL values
A0[7..21], E0[11..21] FREE, dA[8..12],dE[8..12] = V2 (or d[16,17] free), and CaDiCaL --sat!
"""
import sys, os, time, subprocess, argparse
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_13c_stageA_v3 as c13

M = b13.M

def solve_xor_to_mod(mask, d):
    rhs = (mask - d) & M
    assert (rhs & 1) == 0
    req_val = (rhs >> 1) & 0x7FFFFFFF
    req_mask = mask & 0x7FFFFFFF
    assert (req_val & ~req_mask) == 0
    return req_mask, req_val

# Precompute exact linear bit masks for W[11], W[12], W[16], W[17] (zero adders!)
W_LIN = {}
for r in (11, 12, 16, 17):
    dw = b13.dW_mod[r]
    xw = b13.W0v[r] ^ b13.W1v[r]
    wm, wv = solve_xor_to_mod(xw, dw)
    s0x = b13.s0(xw); ds0 = (b13.s0(b13.W1v[r]) - b13.s0(b13.W0v[r])) & M
    s0m, s0v = solve_xor_to_mod(s0x, ds0)
    s1m = s1v = 0
    if r in (16, 17):
        s1x = b13.s1(xw); ds1 = (b13.s1(b13.W1v[r]) - b13.s1(b13.W0v[r])) & M
        s1m, s1v = solve_xor_to_mod(s1x, ds1)
    W_LIN[r] = (xw, wm, wv, s0m, s0v, s1m, s1v)

def add_lin_s0_bit(cnf, wvec, b, req_bit):
    # s0(w)[b] = w[(b+7)%32] ^ w[(b+18)%32] ^ (w[b+3] if b+3<32 else 0) == req_bit
    a = wvec[(b + 7) % 32]; c = wvec[(b + 18) % 32]
    d = wvec[b + 3] if (b + 3) < 32 else cnf.ZERO
    z = cnf.xor3(a, c, d)
    cnf.eq_bit(z, cnf.ONE if req_bit else cnf.ZERO)

def add_lin_s1_bit(cnf, wvec, b, req_bit):
    # s1(w)[b] = w[(b+17)%32] ^ w[(b+19)%32] ^ (w[b+10] if b+10<32 else 0) == req_bit
    a = wvec[(b + 17) % 32]; c = wvec[(b + 19) % 32]
    d = wvec[b + 10] if (b + 10) < 32 else cnf.ZERO
    z = cnf.xor3(a, c, d)
    cnf.eq_bit(z, cnf.ONE if req_bit else cnf.ZERO)

def make_xor_twin(cnf, vec0, xmask, dmod):
    """Create vec1 = vec0 + dmod with vec0 ^ vec1 == xmask using ZERO adders!"""
    rm, rv = solve_xor_to_mod(xmask, dmod)
    vec1 = []
    for b in range(32):
        if (rm >> b) & 1:
            cnf.eq_bit(vec0[b], cnf.ONE if ((rv >> b) & 1) else cnf.ZERO)
        if (xmask >> b) & 1:
            vec1.append(-vec0[b])
        else:
            vec1.append(vec0[b])
    return vec1

def build_v3_linearW(v3_A0, v3_A1, v3_E0, v3_E1, free_16=False, free_15=False, pin_v2_left_x=True):
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}

    for i in range(7, 22):
        A0[i] = cnf.vec()
        if i in (7, 8, 9, 10, 11, 14, 15, 21):
            A1[i] = A0[i]
        elif i == 12:
            A1[i] = make_xor_twin(cnf, A0[i], 0x40000000, 0x40000000)
        elif i >= 18:
            j = i - 18
            d = (v3_A1[j] - v3_A0[j]) & M; x = v3_A0[j] ^ v3_A1[j]
            A1[i] = A0[i] if d == 0 else make_xor_twin(cnf, A0[i], x, d)
        elif i == 17 or (free_16 and i == 16):
            A1[i] = cnf.vec()
        else:
            if pin_v2_left_x:
                A1[i] = make_xor_twin(cnf, A0[i], b13.Av0[i] ^ b13.Av1[i], b13.dA_v2[i])
            else:
                A1[i] = cnf.add2(A0[i], cnf.const32(b13.dA_v2[i]))

    for i in range(11, 22):
        E0[i] = cnf.vec()
        if i == 11:
            E1[i] = E0[i]
        elif i == 12:
            E1[i] = make_xor_twin(cnf, E0[i], 0x40000000, 0x40000000)
        elif i >= 19:
            j = i - 18
            d = (v3_E1[j] - v3_E0[j]) & M; x = v3_E0[j] ^ v3_E1[j]
            E1[i] = E0[i] if d == 0 else make_xor_twin(cnf, E0[i], x, d)
        elif i in (17, 18) or (free_16 and i == 16) or (free_15 and i == 15):
            E1[i] = cnf.vec()
        else:
            if pin_v2_left_x:
                E1[i] = make_xor_twin(cnf, E0[i], b13.Ev0[i] ^ b13.Ev1[i], b13.dE_v2[i])
            else:
                E1[i] = cnf.add2(E0[i], cnf.const32(b13.dE_v2[i]))

    # Exact r=18 differential equations (dE18=0, dA18=-2^30)
    cnf.eq32(cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])]),
             cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])]))
    dMAJ18 = (((v3_A1[0] - v3_A0[0]) & M) + 0xc0000000) & M
    cnf.eq32(cnf.MAJ(A1[21], A1[20], A1[19]),
             cnf.add2(cnf.MAJ(A0[21], A0[20], A0[19]), cnf.const32(dMAJ18)))

    # State links idx = 11..21
    for idx in range(11, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    # r=9 (dW9), r=10 (dW10)
    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(b13.dW_mod[9])]))
    cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
             cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(b13.dW_mod[10])]))

    # r=11, 12, 16, 17 with LINEARIZED W_LIN (zero s0/s1 adders!)
    for r in (11, 12, 16, 17):
        xw, wm, wv, s0m, s0v, s1m, s1v = W_LIN[r]
        w0 = cnf.vec()
        w1 = make_xor_twin(cnf, w0, xw, b13.dW_mod[r])
        for b in range(32):
            if (s0m >> b) & 1: add_lin_s0_bit(cnf, w0, b, (s0v >> b) & 1)
            if (s1m >> b) & 1: add_lin_s1_bit(cnf, w0, b, (s1v >> b) & 1)
        idx = r + 4; Kr = cnf.const32(b13.K[r])
        for A, E, W in ((A0, E0, w0), (A1, E1, w1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W]))

    # r=13, 14, 15 (dW=0)
    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    return cnf, A0, A1, E0, E1

def run_job(job):
    wid, tag, de19, a0, a1, e0, e1, kw, seed, cadical, tout = job
    cnf, A0, A1, E0, E1 = build_v3_linearW(a0, a1, e0, e1, **kw)
    p = f"/tmp/r39_13e_{wid}.cnf"
    with open(p, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    cmd = [cadical, "-q", f"--seed={seed}", "-t", str(tout), p]
    res = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t0
    try: os.remove(p)
    except OSError: pass
    st = {10: "SAT", 20: "UNSAT"}.get(res.returncode, f"TO({res.returncode})")
    if res.returncode != 10:
        return f"  [w{wid}] {tag:40s}: {st:6s} in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)})", None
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
    msg = (f"  [w{wid}] {tag:40s}: SAT!!! ({why}) in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)}) | "
           f"hw17={hw17} diff={diff} dE17={(sE1[21]-sE0[21])&M:08x}")
    return msg, (tag, de19, sA0, sA1, sE0, sE1) if ok else None

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cadical", required=True)
    ap.add_argument("--tails", required=True)
    ap.add_argument("--tout", type=int, default=90)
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
        (0, "CAL V2 linearW d[17] F (pinLeftX)",     0xfff80020, v2_a0, v2_a1, v2_e0, v2_e1, dict(free_16=False, pin_v2_left_x=True),  101, args.cadical, args.tout),
        (1, "V3 #1 (+5.16b) linW d[17] F pinLX",     get_de19(recs[0][0]), recs[0][1], recs[0][2], recs[0][3], recs[0][4], dict(free_16=False, pin_v2_left_x=True),  202, args.cadical, args.tout),
        (2, "V3 #2 (+4.92b) linW d[17] F pinLX",     get_de19(recs[1][0]), recs[1][1], recs[1][2], recs[1][3], recs[1][4], dict(free_16=False, pin_v2_left_x=True),  303, args.cadical, args.tout),
        (3, "V3 #3 (+4.84b) linW d[17] F pinLX",     get_de19(recs[2][0]), recs[2][1], recs[2][2], recs[2][3], recs[2][4], dict(free_16=False, pin_v2_left_x=True),  404, args.cadical, args.tout),
        (4, "V3 #4 (+4.84b) linW d[17] F pinLX",     get_de19(recs[3][0]), recs[3][1], recs[3][2], recs[3][3], recs[3][4], dict(free_16=False, pin_v2_left_x=True),  505, args.cadical, args.tout),
        (5, "V3 #7 (+4.80b) linW d[17] F pinLX",     get_de19(recs[6][0]), recs[6][1], recs[6][2], recs[6][3], recs[6][4], dict(free_16=False, pin_v2_left_x=True),  606, args.cadical, args.tout),
        (6, "V3 #1 (+5.16b) linW d[16,17] F",        get_de19(recs[0][0]), recs[0][1], recs[0][2], recs[0][3], recs[0][4], dict(free_16=True,  pin_v2_left_x=True),  707, args.cadical, args.tout),
        (7, "V3 #2 (+4.92b) linW d[16,17] F",        get_de19(recs[1][0]), recs[1][1], recs[1][2], recs[1][3], recs[1][4], dict(free_16=True,  pin_v2_left_x=True),  808, args.cadical, args.tout),
        (8, "V3 #1 (+5.16b) linW d[15,16,17] F",     get_de19(recs[0][0]), recs[0][1], recs[0][2], recs[0][3], recs[0][4], dict(free_16=True,  free_15=True, pin_v2_left_x=True), 909, args.cadical, args.tout),
        (9, "V3 #1 (+5.16b) linW d[16,17] F modL",   get_de19(recs[0][0]), recs[0][1], recs[0][2], recs[0][3], recs[0][4], dict(free_16=True,  pin_v2_left_x=False), 1010, args.cadical, args.tout),
    ]
    out_recs = []
    t0 = time.time()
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
    print(f"\nSolved {len(out_recs)}/10 FULL Linear-W V3 spines in {time.time()-t0:.2f}s -> {args.out}")

if __name__ == "__main__":
    main()
