#!/usr/bin/env python3
"""
exp_r39_9e_freeE20_m1max.py — Standalone 10-Core M1 Max Hunter for FreeE18..20 (EXACT V2 tail!)
Unfixes E[18], E[19], E[20] (and back-propagated A[16..7], E[17..11]) while keeping:
  - A[17..21] = V2, E[21] = V2 (100% bit-identical to V2!)
  - E[20] matches Ev0[20] on all carry bits of E[20] + 0x100 (so E20_0^E20_1 == Ev0[20]^Ev1[20],
    making dCH(E22, E21, E20) IDENTICAL to V2 for every E22 with dE22==0!)
  - CH(E21_1, E20_1, E19_1) - CH(E21_0, E20_0, E19_0) == dCH18_V2 (exact r=18 T1 differential!)
  - dE[18] == 0 (exact r=18 h differential!)
Hunts diff<=0, diff<=1, diff<=2, AND diff+ceff<=2..8 — targeting |v*| = 2^26..2^30 (|T| > 10,000,000!!)!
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
W0v = list(MX) + [0, 0]
W1v = [(MX[i] + DL[i]) & M for i in range(16)] + [0, 0]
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

dA_mod = {i: (Av1[i] - Av0[i]) & M for i in range(22)}
dE_mod = {i: (Ev1[i] - Ev0[i]) & M for i in range(22)}
dW_mod = {r: (W1v[r] - W0v[r]) & M for r in range(18)}
ds0_11 = (s0(W1v[11]) - s0(W0v[11])) & M
ds0_12 = (s0(W1v[12]) - s0(W0v[12])) & M
ds0_16 = (s0(W1v[16]) - s0(W0v[16])) & M
ds1_16 = (s1(W1v[16]) - s1(W0v[16])) & M
ds0_17 = (s0(W1v[17]) - s0(W0v[17])) & M
ds1_17 = (s1(W1v[17]) - s1(W0v[17])) & M
d9_base = (Ev1[13] - S1(Ev1[12]) - (Ev0[13] - S1(Ev0[12]))) & M
dch18_v2 = (CH(Ev1[21], Ev1[20], Ev1[19]) - CH(Ev0[21], Ev0[20], Ev0[19])) & M
x20_v2 = Ev0[20] ^ Ev1[20]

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

def build_freeE20(diff_max=None, ceff_max=None, sum_ceff_max=None, neg_c6=False, pin_w10_b30=False):
    cnf = CNF()
    A0 = {i: cnf.const32(Av0[i]) for i in range(17, 22)}
    A1 = {i: cnf.const32(Av1[i]) for i in range(17, 22)}
    E0 = {21: cnf.const32(Ev0[21])}; E1 = {21: cnf.const32(Ev1[21])}
    for i in range(11, 21):
        E0[i] = cnf.vec()
        E1[i] = E0[i] if dE_mod[i] == 0 else cnf.add2(E0[i], cnf.const32(dE_mod[i]))
    for i in range(7, 17):
        A0[i] = cnf.vec()
        A1[i] = A0[i] if dA_mod[i] == 0 else cnf.add2(A0[i], cnf.const32(dA_mod[i]))
    cnf.eq_bit(E0[12][30], cnf.ZERO)
    # Lock E20 on all bits of x20_v2 so E20_0^E20_1 == x20_v2 bit-for-bit!
    for b in range(32):
        if (x20_v2 >> b) & 1:
            cnf.eq_bit(E0[20][b], cnf.ONE if ((Ev0[20] >> b) & 1) else cnf.ZERO)
    # Exact r=18 T1 CH differential!
    cnf.eq32(cnf.CH(E1[21], E1[20], E1[19]),
             cnf.add2(cnf.CH(E0[21], E0[20], E0[19]), cnf.const32(dch18_v2)))

    for idx in range(11, 21):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add2(cnf.add2(E0[13], cnf.S1(E1[12])), cnf.const32(d9_base)))
    lhs10 = cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])])
    rhs10 = cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(dW_mod[10])])
    cnf.eq32(lhs10, rhs10)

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
    return cnf, A0, E0

def worker(job):
    wid, tag, kw, seed, cadical, budget, per_t = job
    cnf, A0, E0 = build_freeE20(**kw)
    p = f"/tmp/r39_fe20_{wid}.cnf"
    models = []
    ts = time.time()
    for k in range(25):
        rem = budget - (time.time() - ts)
        if rem < 2.0: break
        tlim = min(per_t, max(1, int(rem)))
        with open(p, "w") as f:
            f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
            for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
        res = subprocess.run([cadical, "-q", f"--seed={seed+k*41}", "-t", str(tlim), p], capture_output=True, text=True)
        if res.returncode == 20:
            try: os.remove(p)
            except OSError: pass
            return wid, tag, "UNSAT/DONE", models
        if res.returncode != 10: continue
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
        bt = tuple(g(E0[i]) for i in (20, 19, 18, 17, 16, 15, 14, 13, 12, 11))
        models.append(bt)
        blk = []
        for idx in (20, 19, 18, 17, 16, 15, 14, 13):
            for lit in E0[idx]:
                if lit in (cnf.ZERO, cnf.ONE): continue
                v_val = vals[abs(lit)] if lit > 0 else (1 - vals[abs(lit)])
                blk.append(-lit if v_val == 1 else lit)
        cnf.cl.append(blk)
    try: os.remove(p)
    except OSError: pass
    return wid, tag, "BUDGET", models

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cadical", required=True)
    ap.add_argument("--budget", type=float, default=65.0)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    print(f"x20_v2 = {x20_v2:08x} (pop={bin(x20_v2).count('1')} bits locked out of 32)")
    jobs = [
        (0, "FreeE20 diff<=3 (A)",      dict(diff_max=3), 1101, args.cadical, args.budget, 16),
        (1, "FreeE20 diff<=3 (B)",      dict(diff_max=3), 2202, args.cadical, args.budget, 16),
        (2, "FreeE20 diff<=3 ceff<=9",  dict(diff_max=3, ceff_max=9), 3303, args.cadical, args.budget, 16),
        (3, "FreeE20 diff<=4 ceff<=7",  dict(diff_max=4, ceff_max=7), 4404, args.cadical, args.budget, 16),
        (4, "FreeE20 diff<=4 ceff<=8",  dict(diff_max=4, ceff_max=8), 5505, args.cadical, args.budget, 14),
        (5, "FreeE20 diff<=4 ceff<=9",  dict(diff_max=4, ceff_max=9), 6606, args.cadical, args.budget, 12),
        (6, "FreeE20 diff+ceff<=9",     dict(sum_ceff_max=9),  7707, args.cadical, args.budget, 16),
        (7, "FreeE20 diff+ceff<=10",    dict(sum_ceff_max=10), 8808, args.cadical, args.budget, 14),
        (8, "FreeE20 diff+ceff<=11",    dict(sum_ceff_max=11), 9909, args.cadical, args.budget, 12),
        (9, "FreeE20 NEG d+nceff<=10",  dict(sum_ceff_max=10, neg_c6=True), 10101, args.cadical, args.budget, 14),
    ]
    t0 = time.time()
    seen = {}
    with ThreadPoolExecutor(max_workers=10) as ex:
        for wid, tag, st, mods in ex.map(worker, jobs):
            print(f"  [m1 w{wid}] {tag:24s}: {st:10s} | {len(mods):2d} models")
            for m in mods: seen.setdefault(m[:8], m)
    with open(args.out, "w") as f:
        for m in seen.values():
            f.write(" ".join(f"{x:08x}" for x in m) + "\n")
    print(f"\nHarvested {len(seen)} UNIQUE FreeE18..20 bases in {time.time()-t0:.2f}s -> {args.out}")

if __name__ == "__main__":
    main()
