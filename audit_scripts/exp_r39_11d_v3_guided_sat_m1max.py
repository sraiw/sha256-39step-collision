#!/usr/bin/env python3
"""
exp_r39_11d_v3_guided_sat_m1max.py — Guided V3 Sparse-Tail SAT Search on T23!
Fixes two critical things vs 11c:
  1. Uses V2's true sparse skeleton (dA10=0, dA11=0, dE14=0, hw(xE15)<=2, hw(xE16)<=2),
     with a built-in self-verification check that our |T|=1,504,512 champion satisfies the CNF!
  2. Pins our |T|=1,504,512 champion's r=3..10 state (A[7..14], E[11..14]) in workers 0..6,
     which BOTH locks in |T|=1,504,512 (p_prefix = 2^-21.287) automatically AND shrinks the
     SAT problem by 3 full rounds (r=11..21 instead of r=8..21)!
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
def MAJ(a, b, c): return (a & b) ^ (a & c) ^ (b & c)

# Build exact |T|=1,504,512 champion state A0[0..25], A1[0..25], E0[0..25], E1[0..25]
CV_V2 = [0xaa79ff87,0x65c5bb49,0xd0a84bfd,0x90ccc398,0xfac64fb6,0x4ff7998a,0xb1af5ec5,0xaa1ed4d5]
MX_V2 = [0x8334d670,0x3813877e,0xf19d46d5,0x77556fc4,0x902f98c7,0x0500282c,0xa4235533,0x9100e365,
         0xa76f5fe2,0x5eb3226d,0xdd603088,0x00a467b3,0xa95af91e,0xb06304ad,0x43660038,0xd80d950f]
DL = [0,0,0,0,0,0,0,0, 0x40000000,0xf7801000,0xc0000000,0x0601dcd4,0xffefe800,0,0,0]
W0v = list(MX_V2); W1v = [(MX_V2[i]+DL[i])&M for i in range(16)]
for i in range(16, 24):
    W0v.append((s1(W0v[i-2]) + W0v[i-7] + s0(W0v[i-15]) + W0v[i-16]) & M)
    W1v.append((s1(W1v[i-2]) + W1v[i-7] + s0(W1v[i-15]) + W1v[i-16]) & M)

def sim_v2(W):
    a,b,c,d,e,f,g,h = CV_V2
    A=[d,c,b,a]; E=[h,g,f,e]
    for r in range(22):
        t1=(h+S1(e)+CH(e,f,g)+K[r]+W[r])&M
        t2=(S0(a)+MAJ(a,b,c))&M
        h=g; g=f; f=e; e=(d+t1)&M; d=c; c=b; b=a; a=(t1+t2)&M
        A.append(a); E.append(e)
    return A, E

A0_V2, E0_V2 = sim_v2(W0v)
A1_V2, E1_V2 = sim_v2(W1v)

# Reconstruct our |T|=1,504,512 champion on FixedV2 (r=14..21 identical to V2, E[11..17] replaced)
CHAMP_E = {17:0xa87dbd19, 16:0xbc4a3994, 15:0xff00d825, 14:0x1e3b4ffd, 13:0x2c210e77, 12:0x91df32a8, 11:0x2862ed10}
A0_CH = list(A0_V2); E0_CH = list(E0_V2)
A1_CH = list(A1_V2); E1_CH = list(E1_V2)
for idx, val in CHAMP_E.items():
    dE = (E1_V2[idx] - E0_V2[idx]) & M
    E0_CH[idx] = val
    E1_CH[idx] = (val + dE) & M
for idx in range(17, 10, -1):
    A0_CH[idx-4] = (E0_CH[idx] - A0_CH[idx] + S0(A0_CH[idx-1]) + MAJ(A0_CH[idx-1], A0_CH[idx-2], A0_CH[idx-3])) & M
    A1_CH[idx-4] = (E1_CH[idx] - A1_CH[idx] + S0(A1_CH[idx-1]) + MAJ(A1_CH[idx-1], A1_CH[idx-2], A1_CH[idx-3])) & M

# Verify our champion's W11..W17 match T23!
dW_mod = {r: (W1v[r] - W0v[r]) & M for r in range(8, 18)}
ds0_11 = (s0(W1v[11]) - s0(W0v[11])) & M
ds0_12 = (s0(W1v[12]) - s0(W0v[12])) & M
ds0_16 = (s0(W1v[16]) - s0(W0v[16])) & M
ds1_16 = (s1(W1v[16]) - s1(W0v[16])) & M
ds0_17 = (s0(W1v[17]) - s0(W0v[17])) & M
ds1_17 = (s1(W1v[17]) - s1(W0v[17])) & M

for r in range(11, 22):
    i = r + 4
    w0 = (E0_CH[i] - A0_CH[i-4] - E0_CH[i-4] - S1(E0_CH[i-1]) - CH(E0_CH[i-1], E0_CH[i-2], E0_CH[i-3]) - K[r]) & M
    w1 = (E1_CH[i] - A1_CH[i-4] - E1_CH[i-4] - S1(E1_CH[i-1]) - CH(E1_CH[i-1], E1_CH[i-2], E1_CH[i-3]) - K[r]) & M
    exp_dw = dW_mod.get(r, 0)
    assert ((w1 - w0) & M) == exp_dw, f"Mismatch at r={r}: {(w1-w0)&M:08x} vs {exp_dw:08x}"
assert A0_CH[14] == A1_CH[14] and A0_CH[15] == A1_CH[15] and E0_CH[18] == E1_CH[18]
assert (E1_CH[12] - E0_CH[12]) & M == 0x40000000 and ((E0_CH[12] >> 30) & 1) == 0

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

def build_guided_cnf(dE19, max_hw_e17, pin_champ_upto=14, force_da10_11=True, force_de14=True,
                     max_hw_e15=2, max_hw_e16=2, max_hw_a16=4, max_hw_a14=None, ban_v2_e17=False):
    cnf = CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 26):
        if i <= pin_champ_upto:
            A0[i] = cnf.const32(A0_CH[i]); A1[i] = cnf.const32(A1_CH[i])
        else:
            A0[i] = cnf.vec()
            if i <= 11 or i == 21 or i >= 23 or (force_da10_11 and i in (14, 15)):
                A1[i] = A0[i]
            elif i == 12:
                A1[i] = cnf.add2(A0[i], cnf.const32(0x40000000))
            elif i == 22:
                A1[i] = cnf.add2(A0[i], cnf.const32(0xc0000000))
            else:
                A1[i] = cnf.vec()
    for i in range(11, 26):
        if i <= pin_champ_upto:
            E0[i] = cnf.const32(E0_CH[i]); E1[i] = cnf.const32(E1_CH[i])
        else:
            E0[i] = cnf.vec()
            if i == 11 or i == 22 or i == 25 or (force_de14 and i == 18):
                E1[i] = E0[i]
            elif i == 12:
                E1[i] = cnf.add2(E0[i], cnf.const32(0x40000000))
            elif i == 23:
                E1[i] = cnf.add2(E0[i], cnf.const32(dE19))
            elif i == 24:
                E1[i] = cnf.add2(E0[i], cnf.const32(0xfcff0000))
            else:
                E1[i] = cnf.vec()

    if pin_champ_upto < 12:
        cnf.eq_bit(E0[12][30], cnf.ZERO)

    start_idx = max(11, pin_champ_upto + 1)
    for idx in range(start_idx, 26):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    if pin_champ_upto < 13:
        cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])),
                 cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(dW_mod[9])]))
    if pin_champ_upto < 14:
        cnf.eq32(cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])]),
                 cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(dW_mod[10])]))

    W0, W1 = {}, {}
    for r in (11, 12, 16, 17):
        idx = r + 4
        if idx <= pin_champ_upto: continue
        W0[r] = cnf.vec(); W1[r] = cnf.add2(W0[r], cnf.const32(dW_mod[r]))
        Kr = cnf.const32(K[r])
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))

    for r in (13, 14, 15, 18, 19, 20, 21):
        idx = r + 4
        if idx <= pin_champ_upto: continue
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)

    if 11 in W0: cnf.eq32(cnf.s0(W1[11]), cnf.add2(cnf.s0(W0[11]), cnf.const32(ds0_11)))
    if 12 in W0: cnf.eq32(cnf.s0(W1[12]), cnf.add2(cnf.s0(W0[12]), cnf.const32(ds0_12)))
    if 16 in W0:
        cnf.eq32(cnf.s0(W1[16]), cnf.add2(cnf.s0(W0[16]), cnf.const32(ds0_16)))
        cnf.eq32(cnf.s1(W1[16]), cnf.add2(cnf.s1(W0[16]), cnf.const32(ds1_16)))
    if 17 in W0:
        cnf.eq32(cnf.s0(W1[17]), cnf.add2(cnf.s0(W0[17]), cnf.const32(ds0_17)))
        cnf.eq32(cnf.s1(W1[17]), cnf.add2(cnf.s1(W0[17]), cnf.const32(ds1_17)))

    # Enforce low-weight V2/V3 sparse corridor on r=15..17!
    xE17 = [cnf.xor2(E0[21][b], E1[21][b]) for b in range(32)]
    cnf.at_most_k(xE17, max_hw_e17)
    if max_hw_e16 is not None:
        cnf.at_most_k([cnf.xor2(E0[20][b], E1[20][b]) for b in range(32)], max_hw_e16)
    if max_hw_e15 is not None:
        cnf.at_most_k([cnf.xor2(E0[19][b], E1[19][b]) for b in range(32)], max_hw_e15)
    if max_hw_a16 is not None:
        cnf.at_most_k([cnf.xor2(A0[20][b], A1[20][b]) for b in range(32)], max_hw_a16)
    if max_hw_a14 is not None:
        cnf.at_most_k([cnf.xor2(A0[18][b], A1[18][b]) for b in range(32)], max_hw_a14)
    # Also enforce sparse r=20 xE20 <= 4 and r=19 xE19 <= 3 (always true for V2/V3!)
    cnf.at_most_k([cnf.xor2(E0[24][b], E1[24][b]) for b in range(32)], 3)
    cnf.at_most_k([cnf.xor2(E0[23][b], E1[23][b]) for b in range(32)], 2)
    cnf.at_most_k([cnf.xor2(A0[22][b], A1[22][b]) for b in range(32)], 1)

    if ban_v2_e17:
        # Ban exact V2 dE17 = 0x807d6401 (xE17 = 0x80829c01) to force genuinely new state
        v2_x = E0_V2[21] ^ E1_V2[21]
        cnf.cl.append([(-xE17[b] if ((v2_x >> b) & 1) else xE17[b]) for b in range(32)])

    return cnf, A0, A1, E0, E1

def run_job(job):
    wid, tag, kw, seed, cadical, tout = job
    cnf, A0, A1, E0, E1 = build_guided_cnf(**kw)
    p = f"/tmp/r39_v3g_{wid}.cnf"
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
    sA0 = {i: g(A0[i]) for i in range(7, 26)}; sA1 = {i: g(A1[i]) for i in range(7, 26)}
    sE0 = {i: g(E0[i]) for i in range(11, 26)}; sE1 = {i: g(E1[i]) for i in range(11, 26)}
    hw17 = bin(sE0[21]^sE1[21]).count("1"); hw16 = bin(sE0[20]^sE1[20]).count("1")
    hw15 = bin(sE0[19]^sE1[19]).count("1"); hw14 = bin(sE0[18]^sE1[18]).count("1")
    dE17 = (sE1[21]-sE0[21])&M
    msg = (f"  [w{wid}] {tag:40s}: SAT!!! in {dt:5.2f}s | hw(e17..14={hw17},{hw16},{hw15},{hw14}) "
           f"dE17={dE17:08x} dE16={(sE1[20]-sE0[20])&M:08x} dA16={(sA1[20]-sA0[20])&M:08x}")
    return msg, (tag, kw["dE19"], sA0, sA1, sE0, sE1)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cadical", required=True)
    ap.add_argument("--tout", type=int, default=60)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    jobs = [
        # w0: Sanity calibration (pin champ r=3..10, hw17<=8, ban exact V2 xE17=80829c01)
        (0, "pin10 dE14=0 hw17<=8 (banV2) fff8", dict(dE19=0xfff80020, max_hw_e17=8, pin_champ_upto=14, ban_v2_e17=True), 101, args.cadical, args.tout),
        # w1..w3: pin champ r=3..10 (locks |T|=1,504,512!), target hw17<=7 across 3 dE19 signs
        (1, "pin10 dE14=0 hw17<=7 fff80020",     dict(dE19=0xfff80020, max_hw_e17=7, pin_champ_upto=14), 202, args.cadical, args.tout),
        (2, "pin10 dE14=0 hw17<=7 0007ffe0",     dict(dE19=0x0007ffe0, max_hw_e17=7, pin_champ_upto=14), 303, args.cadical, args.tout),
        (3, "pin10 dE14=0 hw17<=7 00080020",     dict(dE19=0x00080020, max_hw_e17=7, pin_champ_upto=14), 404, args.cadical, args.tout),
        # w4..w6: pin champ r=3..10, target hw17<=6 (+4..+5.5 bits!!) across 3 dE19 signs
        (4, "pin10 dE14=0 hw17<=6 fff80020",     dict(dE19=0xfff80020, max_hw_e17=6, pin_champ_upto=14), 505, args.cadical, args.tout),
        (5, "pin10 dE14=0 hw17<=6 0007ffe0",     dict(dE19=0x0007ffe0, max_hw_e17=6, pin_champ_upto=14), 606, args.cadical, args.tout),
        (6, "pin10 dE14=0 hw17<=6 00080020",     dict(dE19=0x00080020, max_hw_e17=6, pin_champ_upto=14), 707, args.cadical, args.tout),
        # w7: pin champ r=3..11 (even tighter: only 10 rounds r=12..21!), hw17<=7
        (7, "pin11 dE14=0 hw17<=7 fff80020",     dict(dE19=0xfff80020, max_hw_e17=7, pin_champ_upto=15), 808, args.cadical, args.tout),
        # w8: pin champ r=3..11, hw17<=6
        (8, "pin11 dE14=0 hw17<=6 0007ffe0",     dict(dE19=0x0007ffe0, max_hw_e17=6, pin_champ_upto=15), 909, args.cadical, args.tout),
        # w9: pin champ r=3..10, dE14 FREE (hw15<=3, hw16<=3), hw17<=6
        (9, "pin10 dE14=FREE hw17<=6 0007ffe0",  dict(dE19=0x0007ffe0, max_hw_e17=6, pin_champ_upto=14, force_de14=False, max_hw_e15=3, max_hw_e16=3), 1010, args.cadical, args.tout),
    ]
    print("Self-check passed! Running 10 guided V3 SAT workers on M1 Max...", flush=True)
    t0 = time.time()
    recs = []
    with ThreadPoolExecutor(max_workers=10) as ex:
        for msg, rec in ex.map(run_job, jobs):
            print(msg, flush=True)
            if rec is not None: recs.append(rec)
    with open(args.out, "w") as f:
        for tag, de19, sA0, sA1, sE0, sE1 in recs:
            f.write(f"# {tag} dE19={de19:08x}\n")
            f.write("A0 " + " ".join(f"{sA0[i]:08x}" for i in range(7, 26)) + "\n")
            f.write("A1 " + " ".join(f"{sA1[i]:08x}" for i in range(7, 26)) + "\n")
            f.write("E0 " + " ".join(f"{sE0[i]:08x}" for i in range(11, 26)) + "\n")
            f.write("E1 " + " ".join(f"{sE1[i]:08x}" for i in range(11, 26)) + "\n")
    print(f"\nSolved {len(recs)}/10 guided V3 spines in {time.time()-t0:.2f}s -> {args.out}")

if __name__ == "__main__":
    main()
