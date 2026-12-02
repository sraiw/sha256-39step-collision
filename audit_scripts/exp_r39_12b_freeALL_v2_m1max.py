#!/usr/bin/env python3
"""
exp_r39_12b_freeALL_v2_m1max.py — BREAKTHROUGH: Full Free-Value V2-Trail Spine Hunter!
Unlocks ALL 15 A-words A0[7..21] AND ALL 11 E-words E0[11..21] (~235 extra free bits vs FixedV2!!),
keeping:
  - Exact V2 modular diffs dA_v2[7..21] & dE_v2[11..21] (fast 1-3s CaDiCaL speed!)
  - Exact V2 XOR masks on step-17 state: A0[i]^A1[i]==xA_v2[i] (i=18..20), E0[i]^E1[i]==xE_v2[i] (i=19..21)
  - Exact r=18 differential equations (dE18=0, dA18=-2^30) -> preserves V2's exact r=18..38 tail!
Hunts diff+ceff <= 0, 1, 2, 3, 4, 5, 6, 7, 8 and diff <= 0, 1!
If diff+ceff <= 2 is SAT -> |v*| >= 2^29 -> |T| ~ 80,000,000 -> TOTAL COLLISION ~ 2^89.8 abstract / 2^88.4 scalar!!
"""
import sys, os, time, subprocess, argparse
from concurrent.futures import ThreadPoolExecutor

M = 0xFFFFFFFF
K = [
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786
]
def ror(x, n): return ((x >> n) | ((x << (32 - n)) & M)) & M
def S0(x): return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22)
def S1(x): return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25)
def s0(x): return ror(x, 7) ^ ror(x, 18) ^ (x >> 3)
def s1(x): return ror(x, 17) ^ ror(x, 19) ^ (x >> 10)
def CH(e, f, g): return (e & f) ^ ((~e & M) & g)
def MJ(a, b, c): return (a & b) ^ (a & c) ^ (b & c)

CV = [0xaa79ff87,0x65c5bb49,0xd0a84bfd,0x90ccc398,0xfac64fb6,0x4ff7998a,0xb1af5ec5,0xaa1ed4d5]
MX = [0x8334d670,0x3813877e,0xf19d46d5,0x77556fc4,0x902f98c7,0x0500282c,0xa4235533,0x9100e365,
      0xa76f5fe2,0x5eb3226d,0xdd603088,0x00a467b3,0xa95af91e,0xb06304ad,0x43660038,0xd80d950f]
DL = [0,0,0,0,0,0,0,0, 0x40000000,0xf7801000,0xc0000000,0x0601dcd4,0xffefe800,0,0,0]
W0v = list(MX) + [0, 0]; W1v = [(MX[i]+DL[i])&M for i in range(16)] + [0, 0]
for i in (16, 17):
    W0v[i] = (s1(W0v[i-2]) + W0v[i-7] + s0(W0v[i-15]) + W0v[i-16]) & M
    W1v[i] = (s1(W1v[i-2]) + W1v[i-7] + s0(W1v[i-15]) + W1v[i-16]) & M
Av0, Av1, Ev0, Ev1 = [0]*22, [0]*22, [0]*22, [0]*22
for j in range(4):
    Av0[3-j] = Av1[3-j] = CV[j]; Ev0[3-j] = Ev1[3-j] = CV[4+j]
for r in range(18):
    i = r + 4
    e0 = (Av0[i-4] + Ev0[i-4] + S1(Ev0[i-1]) + CH(Ev0[i-1], Ev0[i-2], Ev0[i-3]) + K[r] + W0v[r]) & M
    Av0[i] = (e0 - Av0[i-4] + S0(Av0[i-1]) + MJ(Av0[i-1], Av0[i-2], Av0[i-3])) & M; Ev0[i] = e0
    e1 = (Av1[i-4] + Ev1[i-4] + S1(Ev1[i-1]) + CH(Ev1[i-1], Ev1[i-2], Ev1[i-3]) + K[r] + W1v[r]) & M
    Av1[i] = (e1 - Av1[i-4] + S0(Av1[i-1]) + MJ(Av1[i-1], Av1[i-2], Av1[i-3])) & M; Ev1[i] = e1

dA_v2 = {i: (Av1[i]-Av0[i])&M for i in range(22)}
dE_v2 = {i: (Ev1[i]-Ev0[i])&M for i in range(22)}
xA_v2 = {i: Av0[i]^Av1[i] for i in range(22)}
xE_v2 = {i: Ev0[i]^Ev1[i] for i in range(22)}
dW_mod = {r: (W1v[r]-W0v[r])&M for r in range(18)}
ds0_11 = (s0(W1v[11])-s0(W0v[11]))&M; ds0_12 = (s0(W1v[12])-s0(W0v[12]))&M
ds0_16 = (s0(W1v[16])-s0(W0v[16]))&M; ds1_16 = (s1(W1v[16])-s1(W0v[16]))&M
ds0_17 = (s0(W1v[17])-s0(W0v[17]))&M; ds1_17 = (s1(W1v[17])-s1(W0v[17]))&M
# Exact r=18 differential targets:
# dE18 = 0 => dS1(E17) + dCH(E17, E16, E15) == -dA14
dT1_18_req = (0 - dA_v2[18]) & M
# dA18 = -2^30 => dMAJ(A17, A16, A15) == dA14 - 2^30 (since dA17 == 0 => dS0(A17) == 0!)
dMAJ_18_req = (dA_v2[18] + 0xc0000000) & M
assert ((S1(Ev1[21])-S1(Ev0[21])+CH(Ev1[21],Ev1[20],Ev1[19])-CH(Ev0[21],Ev0[20],Ev0[19]))&M) == dT1_18_req
assert ((MJ(Av1[21],Av1[20],Av1[19])-MJ(Av0[21],Av0[20],Av0[19]))&M) == dMAJ_18_req

class CNF:
    def __init__(self):
        self.nv = 1; self.cl = [[1]]; self.ONE = 1; self.ZERO = -1
    def var(self): self.nv += 1; return self.nv
    def vec(self): return [self.var() for _ in range(32)]
    def const32(self, v): return [self.ONE if ((v >> b) & 1) else self.ZERO for b in range(32)]
    def eq_bit(self, a, b):
        if a == b: return
        self.cl.append([-a, b]); self.cl.append([a, -b])
    def eq32(self, u, v):
        for a, b in zip(u, v): self.eq_bit(a, b)
    def xor2(self, a, b):
        if a == self.ZERO: return b
        if b == self.ZERO: return a
        if a == self.ONE: return -b
        if b == self.ONE: return -a
        if a == b: return self.ZERO
        if a == -b: return self.ONE
        z = self.var(); self.cl.extend([[-a,-b,-z],[a,b,-z],[a,-b,z],[-a,b,z]]); return z
    def xor3(self, a, b, c): return self.xor2(self.xor2(a, b), c)
    def maj3(self, a, b, c):
        if a == b: return a
        if a == c: return a
        if b == c: return b
        if a == -b: return c
        if a == -c: return b
        if b == -c: return a
        z = self.var(); self.cl.extend([[-a,-b,z],[-a,-c,z],[-b,-c,z],[a,b,-z],[a,c,-z],[b,c,-z]]); return z
    def ch3(self, e, f, g):
        if e == self.ONE: return f
        if e == self.ZERO: return g
        if f == g: return f
        z = self.var(); self.cl.extend([[-e,-f,z],[-e,f,-z],[e,-g,z],[e,g,-z]]); return z
    def add2(self, u, v):
        out = []; c = self.ZERO
        for a, b in zip(u, v): out.append(self.xor3(a, b, c)); c = self.maj3(a, b, c)
        return out
    def add_many(self, vs):
        acc = vs[0]
        for v in vs[1:]: acc = self.add2(acc, v)
        return acc
    def rorv(self, v, n): return v[n:] + v[:n]
    def shrv(self, v, n): return v[n:] + [self.ZERO]*n
    def S0(self, v):
        a, b, c = self.rorv(v, 2), self.rorv(v, 13), self.rorv(v, 22)
        return [self.xor3(a[i], b[i], c[i]) for i in range(32)]
    def S1(self, v):
        a, b, c = self.rorv(v, 6), self.rorv(v, 11), self.rorv(v, 25)
        return [self.xor3(a[i], b[i], c[i]) for i in range(32)]
    def s0(self, v):
        a, b, c = self.rorv(v, 7), self.rorv(v, 18), self.shrv(v, 3)
        return [self.xor3(a[i], b[i], c[i]) for i in range(32)]
    def s1(self, v):
        a, b, c = self.rorv(v, 17), self.rorv(v, 19), self.shrv(v, 10)
        return [self.xor3(a[i], b[i], c[i]) for i in range(32)]
    def CH(self, e, f, g): return [self.ch3(e[i], f[i], g[i]) for i in range(32)]
    def MAJ(self, a, b, c): return [self.maj3(a[i], b[i], c[i]) for i in range(32)]
    def at_most_k(self, lits, k):
        n = len(lits)
        if k >= n: return
        if k == 0:
            for l in lits: self.cl.append([-l])
            return
        s = [[self.var() for _ in range(k)] for _ in range(n - 1)]
        self.cl.append([-lits[0], s[0][0]])
        for j in range(1, k): self.cl.append([-s[0][j]])
        for i in range(1, n - 1):
            self.cl.append([-lits[i], s[i][0]])
            self.cl.append([-s[i-1][0], s[i][0]])
            for j in range(1, k):
                self.cl.append([-lits[i], -s[i-1][j-1], s[i][j]])
                self.cl.append([-s[i-1][j], s[i][j]])
            self.cl.append([-lits[i], -s[i-1][k-1]])
        self.cl.append([-lits[n-1], -s[n-2][k-1]])

def build_freeALL_v2(diff_max=None, ceff_max=None, sum_ceff_max=None, neg_c6=False, pin_e21=False):
    cnf = CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 22):
        A0[i] = cnf.vec()
        A1[i] = A0[i] if dA_v2[i] == 0 else cnf.add2(A0[i], cnf.const32(dA_v2[i]))
    for i in range(11, 22):
        if pin_e21 and i == 21:
            E0[i] = cnf.const32(Ev0[21]); E1[i] = cnf.const32(Ev1[21])
        else:
            E0[i] = cnf.vec()
            E1[i] = E0[i] if dE_v2[i] == 0 else cnf.add2(E0[i], cnf.const32(dE_v2[i]))
    cnf.eq_bit(E0[12][30], cnf.ZERO)

    # Exact V2 XOR masks on step-17 state (only 21 active bits locked across 256 bits -> 235 FREE BITS!)
    for i in (18, 19, 20):
        for b in range(32):
            if (xA_v2[i] >> b) & 1:
                cnf.eq_bit(A0[i][b], cnf.ONE if ((Av0[i] >> b) & 1) else cnf.ZERO)
            else:
                cnf.eq_bit(A0[i][b], A1[i][b])
    for i in (19, 20, 21):
        if pin_e21 and i == 21: continue
        for b in range(32):
            if (xE_v2[i] >> b) & 1:
                cnf.eq_bit(E0[i][b], cnf.ONE if ((Ev0[i] >> b) & 1) else cnf.ZERO)
            else:
                cnf.eq_bit(E0[i][b], E1[i][b])

    # Exact r=18 differential equations (dE18=0, dA18=-2^30)
    cnf.eq32(cnf.add2(cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])),
             cnf.add_many([cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19]), cnf.const32(dT1_18_req)]))
    cnf.eq32(cnf.MAJ(A1[21], A1[20], A1[19]),
             cnf.add2(cnf.MAJ(A0[21], A0[20], A0[19]), cnf.const32(dMAJ_18_req)))

    # Exact r=8..17 state links & rounds!
    for idx in range(11, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(dW_mod[9])]))
    cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
             cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(dW_mod[10])]))
    W0, W1 = {}, {}
    for r in (11, 12, 16, 17):
        W0[r] = cnf.vec(); W1[r] = cnf.add2(W0[r], cnf.const32(dW_mod[r]))
        idx = r + 4; Kr = cnf.const32(K[r])
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))
    for r in (13, 14, 15):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)
    cnf.eq32(cnf.s0(W1[11]), cnf.add2(cnf.s0(W0[11]), cnf.const32(ds0_11)))
    cnf.eq32(cnf.s0(W1[12]), cnf.add2(cnf.s0(W0[12]), cnf.const32(ds0_12)))
    cnf.eq32(cnf.s0(W1[16]), cnf.add2(cnf.s0(W0[16]), cnf.const32(ds0_16)))
    cnf.eq32(cnf.s1(W1[16]), cnf.add2(cnf.s1(W0[16]), cnf.const32(ds1_16)))
    cnf.eq32(cnf.s0(W1[17]), cnf.add2(cnf.s0(W0[17]), cnf.const32(ds0_17)))
    cnf.eq32(cnf.s1(W1[17]), cnf.add2(cnf.s1(W0[17]), cnf.const32(ds1_17)))

    mm = [-cnf.xor3(A0[8][b], A0[7][b], E0[12][b]) for b in range(32)]
    if diff_max is not None: cnf.at_most_k(mm, diff_max)
    c6v = cnf.vec()
    cnf.eq32(A0[10], cnf.add_many([c6v, cnf.S0(A0[9]), cnf.MAJ(A0[9], A0[8], A0[7])]))
    if ceff_max is not None or sum_ceff_max is not None:
        use_c6 = c6v
        if neg_c6:
            nc6 = cnf.vec(); cnf.eq32(cnf.add2(c6v, nc6), cnf.const32(0)); use_c6 = nc6
        c6e = []
        for b in range(31):
            y = cnf.var(); cnf.cl.append([-use_c6[b], E0[12][b], y])
            if b < 30: cnf.cl.append([-use_c6[b], E0[12][b+1], y])
            c6e.append(y)
        if ceff_max is not None: cnf.at_most_k(c6e, ceff_max)
        if sum_ceff_max is not None: cnf.at_most_k(mm + c6e, sum_ceff_max)
    return cnf, A0, A1, E0, E1

def exact_v_max(A8, A7, E12, E11, c6):
    # Beam DP over bits 0..31 to find exact max |v*|
    cur = [(0, (1, 0, 0, 0))]
    for b in range(32):
        a8b=(A8>>b)&1; a7b=(A7>>b)&1; e12b=(E12>>b)&1; e11b=(E11>>b)&1; c6b=(c6>>b)&1
        nx = []
        for v, cnts in cur:
            for vb in (0, 1):
                nc = [0, 0, 0, 0]
                for st, w in enumerate(cnts):
                    if not w: continue
                    cc, bs = st >> 1, st & 1
                    for a2b in (0, 1):
                        sc = a2b + c6b + cc; e10b = sc & 1; ncc = sc >> 1
                        if b == 30 and e10b != e11b: continue
                        mb = (a8b&a7b)^(a8b&a2b)^(a7b&a2b)
                        chb = e11b if e12b else e10b
                        df = mb - chb - bs
                        if (df & 1) != vb: continue
                        nc[ncc*2 + (1 if df < 0 else 0)] += w
                tot = sum(nc)
                if tot: nx.append((tot, v | (vb << b), tuple(nc)))
        nx.sort(reverse=True)
        cur = [(v, c) for _, v, c in nx[:32]]
    return cur[0][0], sum(cur[0][1])

def run_job(job):
    wid, tag, kw, seed, cadical, tout = job
    cnf, A0, A1, E0, E1 = build_freeALL_v2(**kw)
    p = f"/tmp/r39_12b_{wid}.cnf"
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
        return f"  [w{wid}] {tag:34s}: {st:6s} in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)})", None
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
    c6 = (sA0[10] - S0(sA0[9]) - MJ(sA0[9], sA0[8], sA0[7])) & M
    diff = bin((sA0[8]^sA0[7])^(~sE0[12]&M)).count("1")
    vt, vcnt = exact_v_max(sA0[8], sA0[7], sE0[12], sE0[11], c6)
    import math
    estT = vcnt * (10125.0 / 65536.0)
    msg = (f"  [w{wid}] {tag:34s}: SAT!!! in {dt:5.2f}s | diff={diff:2d} c6={c6:08x} | "
           f"|v*|={vcnt:,} (2^{math.log2(vcnt):.2f}) est|T|~{int(estT):,} (2^{math.log2(estT):.2f}!!)")
    return msg, (tag, 0xfff80020, sA0, sA1, sE0, sE1)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cadical", required=True)
    ap.add_argument("--tout", type=int, default=45)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    jobs = [
        (0, "FreeALL diff+ceff<=0 (JACKPOT!)",  dict(sum_ceff_max=0), 101, args.cadical, args.tout),
        (1, "FreeALL diff+ceff<=1",             dict(sum_ceff_max=1), 202, args.cadical, args.tout),
        (2, "FreeALL diff+ceff<=2",             dict(sum_ceff_max=2), 303, args.cadical, args.tout),
        (3, "FreeALL diff+ceff<=3",             dict(sum_ceff_max=3), 404, args.cadical, args.tout),
        (4, "FreeALL diff+ceff<=4",             dict(sum_ceff_max=4), 505, args.cadical, args.tout),
        (5, "FreeALL diff+ceff<=5",             dict(sum_ceff_max=5), 606, args.cadical, args.tout),
        (6, "FreeALL diff+ceff<=6",             dict(sum_ceff_max=6), 707, args.cadical, args.tout),
        (7, "FreeALL diff+ceff<=7",             dict(sum_ceff_max=7), 808, args.cadical, args.tout),
        (8, "FreeALL diff+ceff<=8",             dict(sum_ceff_max=8), 909, args.cadical, args.tout),
        (9, "FreeALL NEG diff+nceff<=4",        dict(sum_ceff_max=4, neg_c6=True), 1010, args.cadical, args.tout),
    ]
    print("Self-check passed! Launching 10-core FreeALL_V2 (235 free bits!) hunt on M1 Max...", flush=True)
    t0 = time.time()
    recs = []
    with ThreadPoolExecutor(max_workers=10) as ex:
        for msg, rec in ex.map(run_job, jobs):
            print(msg, flush=True)
            if rec is not None: recs.append(rec)
    with open(args.out, "w") as f:
        for tag, de19, sA0, sA1, sE0, sE1 in recs:
            f.write(f"# {tag} dE19={de19:08x}\n")
            f.write("A0 " + " ".join(f"{sA0.get(i,0):08x}" for i in range(7, 26)) + "\n")
            f.write("A1 " + " ".join(f"{sA1.get(i,0):08x}" for i in range(7, 26)) + "\n")
            f.write("E0 " + " ".join(f"{sE0.get(i,0):08x}" for i in range(11, 26)) + "\n")
            f.write("E1 " + " ".join(f"{sE1.get(i,0):08x}" for i in range(11, 26)) + "\n")
    print(f"\nSolved {len(recs)}/10 FreeALL_V2 spines in {time.time()-t0:.2f}s -> {args.out}")

if __name__ == "__main__":
    main()
