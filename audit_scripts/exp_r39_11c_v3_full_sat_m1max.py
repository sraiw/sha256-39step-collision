#!/usr/bin/env python3
"""
exp_r39_11c_v3_full_sat_m1max.py — Full r=8..21 Joint SAT Search for a Sparser V3 Spine on T23!
Connects T23 message schedule (r=8..17: dW[8..17], ds0/ds1 on W11,W12,W16,W17, dA[7..11]=0,
dE[11]=0, dE[12]=0x40000000, E12[30]=0) ALL THE WAY THROUGH r=18..21 (dW[18..21]=0,
dA17=0, dE18=0, dA18=0xc0000000, dA19=0, dE19 in 4 signs, dA20=0, dE20=0xfcff0000, dA21=0, dE21=0),
directly minimizing hw(E0[21]^E1[21]) (V2 had 8 -> targeting 5 or 6 for +4..+6 bits on p_tail!!)
AND optionally diff = popcount((A8^A7)^~E12) simultaneously!
"""
import sys, os, time, subprocess, argparse
from concurrent.futures import ThreadPoolExecutor

M = 0xFFFFFFFF
K = [
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da
]
def ror(x, n): return ((x >> n) | ((x << (32 - n)) & M)) & M
def S0(x): return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22)
def S1(x): return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25)
def s0(x): return ror(x, 7) ^ ror(x, 18) ^ (x >> 3)
def s1(x): return ror(x, 17) ^ ror(x, 19) ^ (x >> 10)
def CH(e, f, g): return (e & f) ^ ((~e & M) & g)
def MJ(a, b, c): return (a & b) ^ (a & c) ^ (b & c)

# T23 exact message schedule constants from V2
MX = [0x8334d670,0x3813877e,0xf19d46d5,0x77556fc4,0x902f98c7,0x0500282c,0xa4235533,0x9100e365,
      0xa76f5fe2,0x5eb3226d,0xdd603088,0x00a467b3,0xa95af91e,0xb06304ad,0x43660038,0xd80d950f]
DL = [0,0,0,0,0,0,0,0, 0x40000000,0xf7801000,0xc0000000,0x0601dcd4,0xffefe800,0,0,0]
W0v = list(MX) + [0, 0]; W1v = [(MX[i]+DL[i])&M for i in range(16)] + [0, 0]
for i in (16, 17):
    W0v[i] = (s1(W0v[i-2]) + W0v[i-7] + s0(W0v[i-15]) + W0v[i-16]) & M
    W1v[i] = (s1(W1v[i-2]) + W1v[i-7] + s0(W1v[i-15]) + W1v[i-16]) & M
dW_mod = {r: (W1v[r] - W0v[r]) & M for r in range(8, 18)}
ds0_11 = (s0(W1v[11]) - s0(W0v[11])) & M
ds0_12 = (s0(W1v[12]) - s0(W0v[12])) & M
ds0_16 = (s0(W1v[16]) - s0(W0v[16])) & M
ds1_16 = (s1(W1v[16]) - s1(W0v[16])) & M
ds0_17 = (s0(W1v[17]) - s0(W0v[17])) & M
ds1_17 = (s1(W1v[17]) - s1(W0v[17])) & M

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

def build_v3_cnf(dE19, max_hw_e17, max_hw_e16=None, max_hw_a15=None, max_diff=None, pin_w16_17_v2=False, force_e14_zero=False):
    cnf = CNF()
    # State indices i = r + 4:
    # A[7..25] (r=3..21), E[11..25] (r=7..21)
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 26):
        A0[i] = cnf.vec()
        if i <= 11 or i == 21 or i >= 23: A1[i] = A0[i]  # dA=0 at r<=7, r=17, r=19..21!
        elif i == 12: A1[i] = cnf.add2(A0[i], cnf.const32(0x40000000)) # dA12 == dE12 == +2^30!
        elif i == 22: A1[i] = cnf.add2(A0[i], cnf.const32(0xc0000000)) # dA18 == -2^30!
        else: A1[i] = cnf.vec()
    for i in range(11, 26):
        E0[i] = cnf.vec()
        if i == 11 or i == 22 or i == 25: E1[i] = E0[i] # dE11=0, dE18=0, dE21=0!
        elif i == 12: E1[i] = cnf.add2(E0[i], cnf.const32(0x40000000))
        elif i == 23: E1[i] = cnf.add2(E0[i], cnf.const32(dE19))
        elif i == 24: E1[i] = cnf.add2(E0[i], cnf.const32(0xfcff0000)) # dE20 == -0x03010000!
        elif i == 18 and force_e14_zero: E1[i] = E0[i]
        else: E1[i] = cnf.vec()

    cnf.eq_bit(E0[12][30], cnf.ZERO) # E12[30] == 0

    # State link: E[idx] + T2(A[idx-1..idx-3]) == A[idx-4] + A[idx] for idx = 11..25!
    for idx in range(11, 26):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    # r=9 (idx=13): dW9 = 0xf7801000 -> E1[13]-E0[13] - (S1(E1[12])-S1(E0[12])) - dCH9 == dW9
    # Wait: E[13] = A[9] + E[9] + S1(E[12]) + CH(E[12], E[11], E[10]) + K9 + W9!
    # Since A1[9]==A0[9], E1[9]==E0[9], E1[11]==E0[11], E1[10]==E0[10], AND E12[30]=0, E10[30]==E11[30],
    # dCH(E[12], E[11], E[10]) == 0 IDENTICALLY!
    # So (E1[13] - E0[13]) - (S1(E1[12]) - S1(E0[12])) == dW9 == 0xf7801000!
    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])),
             cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(dW_mod[9])]))

    # r=10 (idx=14): dW10 = 0xc0000000 (A10, E10 have zero diff!)
    cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
             cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(dW_mod[10])]))

    # r=11, 12, 16, 17 with W0[r], W1[r] and exact T23 s0/s1 differentials!
    W0, W1 = {}, {}
    for r in (11, 12, 16, 17):
        if pin_w16_17_v2 and r in (16, 17):
            W0[r] = cnf.const32(W0v[r]); W1[r] = cnf.const32(W1v[r])
        else:
            W0[r] = cnf.vec(); W1[r] = cnf.add2(W0[r], cnf.const32(dW_mod[r]))
        idx = r + 4; Kr = cnf.const32(K[r])
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))

    # r=13, 14, 15, 18, 19, 20, 21: dW[r] == 0!
    for r in (13, 14, 15, 18, 19, 20, 21):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    cnf.eq32(cnf.s0(W1[11]), cnf.add2(cnf.s0(W0[11]), cnf.const32(ds0_11)))
    cnf.eq32(cnf.s0(W1[12]), cnf.add2(cnf.s0(W0[12]), cnf.const32(ds0_12)))
    if not pin_w16_17_v2:
        cnf.eq32(cnf.s0(W1[16]), cnf.add2(cnf.s0(W0[16]), cnf.const32(ds0_16)))
        cnf.eq32(cnf.s1(W1[16]), cnf.add2(cnf.s1(W0[16]), cnf.const32(ds1_16)))
        cnf.eq32(cnf.s0(W1[17]), cnf.add2(cnf.s0(W0[17]), cnf.const32(ds0_17)))
        cnf.eq32(cnf.s1(W1[17]), cnf.add2(cnf.s1(W0[17]), cnf.const32(ds1_17)))

    # Sparsity objectives on step-17 state (E[21]=E17, E[20]=E16, A[19]=A15)!
    xE17 = [cnf.xor2(E0[21][b], E1[21][b]) for b in range(32)]
    cnf.at_most_k(xE17, max_hw_e17)
    if max_hw_e16 is not None:
        xE16 = [cnf.xor2(E0[20][b], E1[20][b]) for b in range(32)]
        cnf.at_most_k(xE16, max_hw_e16)
    if max_hw_a15 is not None:
        xA15 = [cnf.xor2(A0[19][b], A1[19][b]) for b in range(32)]
        cnf.at_most_k(xA15, max_hw_a15)
    if max_diff is not None:
        mm = [-cnf.xor3(A0[8][b], A0[7][b], E0[12][b]) for b in range(32)]
        cnf.at_most_k(mm, max_diff)

    return cnf, A0, A1, E0, E1, W0

def run_job(job):
    wid, tag, kw, seed, cadical, tout = job
    cnf, A0, A1, E0, E1, W0 = build_v3_cnf(**kw)
    p = f"/tmp/r39_v3sat_{wid}.cnf"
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
        return f"  [w{wid}] {tag:34s}: {st:6s} in {dt:5.2f}s (cl={len(cnf.cl)})", None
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
    diff = bin((sA0[8]^sA0[7])^(~sE0[12]&M)).count("1")
    msg = (f"  [w{wid}] {tag:34s}: SAT!!! in {dt:5.2f}s | hw(e17..14={hw17},{hw16},{hw15},{hw14}) diff={diff} "
           f"W16={g(W0[16]):08x} W17={g(W0[17]):08x} dE17={(sE1[21]-sE0[21])&M:08x}")
    rec = (tag, kw["dE19"], sA0, sA1, sE0, sE1)
    return msg, rec

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cadical", required=True)
    ap.add_argument("--tout", type=int, default=45)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    jobs = [
        (0, "dE19=0007ffe0 hw17<=6 (freeW)",     dict(dE19=0x0007ffe0, max_hw_e17=6, max_hw_e16=2), 101, args.cadical, args.tout),
        (1, "dE19=fff80020 hw17<=6 (freeW)",     dict(dE19=0xfff80020, max_hw_e17=6, max_hw_e16=2), 202, args.cadical, args.tout),
        (2, "dE19=00080020 hw17<=6 (freeW)",     dict(dE19=0x00080020, max_hw_e17=6, max_hw_e16=2), 303, args.cadical, args.tout),
        (3, "dE19=fff7ffe0 hw17<=6 (freeW)",     dict(dE19=0xfff7ffe0, max_hw_e17=6, max_hw_e16=2), 404, args.cadical, args.tout),
        (4, "dE19=0007ffe0 hw17<=5 (freeW)",     dict(dE19=0x0007ffe0, max_hw_e17=5, max_hw_e16=3), 505, args.cadical, args.tout),
        (5, "dE19=00080020 hw17<=5 (freeW)",     dict(dE19=0x00080020, max_hw_e17=5, max_hw_e16=3), 606, args.cadical, args.tout),
        (6, "dE19=fff80020 hw17<=6 (pinW16/17)", dict(dE19=0xfff80020, max_hw_e17=6, max_hw_e16=2, pin_w16_17_v2=True), 707, args.cadical, args.tout),
        (7, "dE19=0007ffe0 hw17<=6 (pinW16/17)", dict(dE19=0x0007ffe0, max_hw_e17=6, max_hw_e16=2, pin_w16_17_v2=True), 808, args.cadical, args.tout),
        (8, "dE19=fff80020 hw17<=6 diff<=10",    dict(dE19=0xfff80020, max_hw_e17=6, max_hw_e16=2, max_diff=10), 909, args.cadical, args.tout),
        (9, "dE19=0007ffe0 hw17<=6 diff<=10",    dict(dE19=0x0007ffe0, max_hw_e17=6, max_hw_e16=2, max_diff=10), 1010, args.cadical, args.tout),
    ]
    t0 = time.time()
    recs = []
    with ThreadPoolExecutor(max_workers=10) as ex:
        for msg, rec in ex.map(run_job, jobs):
            print(msg, flush=True)
            if rec is not None: recs.append(rec)
    with open(args.out, "w") as f:
        for tag, de19, sA0, sA1, sE0, sE1 in recs:
            f.write(f"# {tag} dE19={de19:08x}\n")
            f.write("A0 " + " ".join(f"{sA0[i]:08x}" for i in range(7, 22)) + "\n")
            f.write("A1 " + " ".join(f"{sA1[i]:08x}" for i in range(7, 22)) + "\n")
            f.write("E0 " + " ".join(f"{sE0[i]:08x}" for i in range(11, 22)) + "\n")
            f.write("E1 " + " ".join(f"{sE1[i]:08x}" for i in range(11, 22)) + "\n")
    print(f"\nSolved {len(recs)}/10 full r=8..21 V3 spines in {time.time()-t0:.2f}s -> {args.out}")

if __name__ == "__main__":
    main()
