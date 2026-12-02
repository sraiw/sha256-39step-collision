#!/usr/bin/env python3
"""
exp_r39_12a_v3_stage1_and_hw7.py — 10-Core M1 Max Dual Attack:
  Workers 0..4 (TRACK 1 — FAST V2-DIFF PERTURBATION):
    Keep V2's exact modular diffs dA[7..21] and dE[11..21] (which solved in 1-2s in FreeE20!),
    EXCEPT free E0[21] (requiring hw(xE17)=7 -> xE17=0x8082a401!!) and optionally free dE14
    (or keep dE14=0 and allow A0[18..21] free!), and enforce r=18..21!
  Workers 5..9 (TRACK 2 — STAGE 1 ONLY: r=14..21 with dA[14]=dA[15]=0, ZERO r=8..13!):
    Tests how fast CaDiCaL finds a brand-new hw(xE17)=6 V3 step-17 state with dA10=dA11=0!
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
dW_mod = {r: (W1v[r]-W0v[r])&M for r in range(18)}
ds0_11 = (s0(W1v[11])-s0(W0v[11]))&M; ds0_12 = (s0(W1v[12])-s0(W0v[12]))&M
ds0_16 = (s0(W1v[16])-s0(W0v[16]))&M; ds1_16 = (s1(W1v[16])-s1(W0v[16]))&M
ds0_17 = (s0(W1v[17])-s0(W0v[17]))&M; ds1_17 = (s1(W1v[17])-s1(W0v[17]))&M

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

def build_track1_v2diff_hw7(free_a_vals=False, free_de14=False, free_de17_val=None, diff_max=None):
    """Keep V2's exact dA[7..21] & dE[11..21] (except optional dE14 free), free E0[21] -> xE17=0x8082a401 (hw=7)!"""
    cnf = CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 22):
        if not free_a_vals and i >= 17:
            A0[i] = cnf.const32(Av0[i]); A1[i] = cnf.const32(Av1[i])
        else:
            A0[i] = cnf.vec()
            A1[i] = A0[i] if dA_v2[i] == 0 else cnf.add2(A0[i], cnf.const32(dA_v2[i]))
    for i in range(11, 22):
        E0[i] = cnf.vec()
        if i == 18 and free_de14:
            E1[i] = cnf.vec()
        elif i == 21 and free_de17_val is not None:
            E1[i] = cnf.add2(E0[i], cnf.const32(free_de17_val))
        else:
            E1[i] = E0[i] if dE_v2[i] == 0 else cnf.add2(E0[i], cnf.const32(dE_v2[i]))
    cnf.eq_bit(E0[12][30], cnf.ZERO)

    # Enforce hw(E0[21]^E1[21]) <= 7 (for dE17=0x807d6401, forces xE17=0x8082a401!)
    xE17 = [cnf.xor2(E0[21][b], E1[21][b]) for b in range(32)]
    cnf.at_most_k(xE17, 7 if free_de17_val is None else 6)

    # Exact r=18 equations!
    # 1) dE18 = 0: dA14 + dE14 + dS1(E17) + dCH(E17, E16, E15) == 0
    lhs18 = cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])])
    rhs18 = cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])])
    cnf.eq32(lhs18, rhs18)
    # 2) dA18 = -2^30: -dA14 + dT2(A17, A16, A15) == -2^30 (if free_a_vals!)
    if free_a_vals:
        t2_0 = cnf.add2(cnf.S0(A0[21]), cnf.MAJ(A0[21], A0[20], A0[19]))
        t2_1 = cnf.add2(cnf.S0(A1[21]), cnf.MAJ(A1[21], A1[20], A1[19]))
        cnf.eq32(cnf.add2(t2_1, A0[18]), cnf.add_many([t2_0, A1[18], cnf.const32(0xc0000000)]))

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
    if diff_max is not None:
        mm = [-cnf.xor3(A0[8][b], A0[7][b], E0[12][b]) for b in range(32)]
        cnf.at_most_k(mm, diff_max)
    return cnf, A0, A1, E0, E1

def build_track2_stage1(dE19, max_hw_e17, max_hw_a16=4, force_de14=False):
    """STAGE 1 ONLY: r=14..21 with dA[14]=dA[15]=0 (ZERO r=8..13, ZERO W[8..17]!)."""
    cnf = CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(14, 26):
        A0[i] = cnf.vec()
        if i in (14, 15, 21, 23, 24, 25): A1[i] = A0[i]
        elif i == 22: A1[i] = cnf.add2(A0[i], cnf.const32(0xc0000000))
        else: A1[i] = cnf.vec()
    for i in range(18, 26):
        E0[i] = cnf.vec()
        if i in (22, 25) or (force_de14 and i == 18): E1[i] = E0[i]
        elif i == 23: E1[i] = cnf.add2(E0[i], cnf.const32(dE19))
        elif i == 24: E1[i] = cnf.add2(E0[i], cnf.const32(0xfcff0000))
        else: E1[i] = cnf.vec()
    for idx in range(18, 26):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))
    for r in (18, 19, 20, 21):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)
    cnf.at_most_k([cnf.xor2(E0[21][b], E1[21][b]) for b in range(32)], max_hw_e17)
    cnf.at_most_k([cnf.xor2(E0[20][b], E1[20][b]) for b in range(32)], 2)
    cnf.at_most_k([cnf.xor2(E0[24][b], E1[24][b]) for b in range(32)], 3)
    cnf.at_most_k([cnf.xor2(E0[23][b], E1[23][b]) for b in range(32)], 2)
    cnf.at_most_k([cnf.xor2(A0[22][b], A1[22][b]) for b in range(32)], 1)
    if max_hw_a16 is not None:
        cnf.at_most_k([cnf.xor2(A0[16][b], A1[16][b]) for b in range(32)], max_hw_a16)
    return cnf, A0, A1, E0, E1

def run_job(job):
    wid, track, tag, kw, seed, cadical, tout = job
    if track == 1: cnf, A0, A1, E0, E1 = build_track1_v2diff_hw7(**kw)
    else:          cnf, A0, A1, E0, E1 = build_track2_stage1(**kw)
    p = f"/tmp/r39_12a_{wid}.cnf"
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
    sA0 = {i: g(A0[i]) for i in A0}; sA1 = {i: g(A1[i]) for i in A1}
    sE0 = {i: g(E0[i]) for i in E0}; sE1 = {i: g(E1[i]) for i in E1}
    hw17 = bin(sE0[21]^sE1[21]).count("1"); hw16 = bin(sE0[20]^sE1[20]).count("1")
    hw15 = bin(sE0[19]^sE1[19]).count("1"); hw14 = bin(sE0[18]^sE1[18]).count("1")
    extra = f"diff={bin((sA0[8]^sA0[7])^(~sE0[12]&M)).count('1')}" if track==1 else f"hwA12={bin(sA0[16]^sA1[16]).count('1')}"
    msg = f"  [w{wid}] {tag:40s}: SAT!!! in {dt:5.2f}s | hw(e17..14={hw17},{hw16},{hw15},{hw14}) {extra} xE17={sE0[21]^sE1[21]:08x}"
    return msg, (track, tag, kw.get("dE19", 0xfff80020), sA0, sA1, sE0, sE1)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cadical", required=True)
    ap.add_argument("--tout", type=int, default=30)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    jobs = [
        # TRACK 1: Exact V2 modular diffs, ONLY xE17=0x8082a401 (hw=7)!
        (0, 1, "T1 V2diff hw17=7 fixA dE14=0",        dict(free_a_vals=False, free_de14=False), 101, args.cadical, args.tout),
        (1, 1, "T1 V2diff hw17=7 freeA dE14=0",       dict(free_a_vals=True,  free_de14=False), 202, args.cadical, args.tout),
        (2, 1, "T1 V2diff hw17=7 fixA dE14=FREE",     dict(free_a_vals=False, free_de14=True),  303, args.cadical, args.tout),
        (3, 1, "T1 V2diff hw17=7 freeA dE14=FREE",    dict(free_a_vals=True,  free_de14=True),  404, args.cadical, args.tout),
        (4, 1, "T1 V2diff hw17=7 freeA dE14=F d<=8",  dict(free_a_vals=True,  free_de14=True, diff_max=8), 505, args.cadical, args.tout),
        # TRACK 2: STAGE 1 ONLY (r=14..21, dA10=dA11=0, ZERO r=8..13!)
        (5, 2, "T2 STG1 hw17<=6 dE19=0007ffe0",       dict(dE19=0x0007ffe0, max_hw_e17=6, max_hw_a16=None), 606, args.cadical, args.tout),
        (6, 2, "T2 STG1 hw17<=6 dE19=fff80020",       dict(dE19=0xfff80020, max_hw_e17=6, max_hw_a16=None), 707, args.cadical, args.tout),
        (7, 2, "T2 STG1 hw17<=6 dE19=00080020",       dict(dE19=0x00080020, max_hw_e17=6, max_hw_a16=None), 808, args.cadical, args.tout),
        (8, 2, "T2 STG1 hw17<=6 hwA12<=4 0007",       dict(dE19=0x0007ffe0, max_hw_e17=6, max_hw_a16=4),    909, args.cadical, args.tout),
        (9, 2, "T2 STG1 hw17<=7 dE14=0 fff8",         dict(dE19=0xfff80020, max_hw_e17=7, max_hw_a16=4, force_de14=True), 1010, args.cadical, args.tout),
    ]
    t0 = time.time()
    recs = []
    with ThreadPoolExecutor(max_workers=10) as ex:
        for msg, rec in ex.map(run_job, jobs):
            print(msg, flush=True)
            if rec is not None: recs.append(rec)
    with open(args.out, "w") as f:
        for track, tag, de19, sA0, sA1, sE0, sE1 in recs:
            if track == 1:
                f.write(f"# {tag} dE19={de19:08x}\n")
                f.write("A0 " + " ".join(f"{sA0.get(i,0):08x}" for i in range(7, 26)) + "\n")
                f.write("A1 " + " ".join(f"{sA1.get(i,0):08x}" for i in range(7, 26)) + "\n")
                f.write("E0 " + " ".join(f"{sE0.get(i,0):08x}" for i in range(11, 26)) + "\n")
                f.write("E1 " + " ".join(f"{sE1.get(i,0):08x}" for i in range(11, 26)) + "\n")
    print(f"\nSolved {len(recs)}/10 jobs in {time.time()-t0:.2f}s -> {args.out}")

if __name__ == "__main__":
    main()
