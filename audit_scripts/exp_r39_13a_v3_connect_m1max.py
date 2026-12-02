#!/usr/bin/env python3
"""
exp_r39_13a_v3_connect_m1max.py — 10-Core M1 Max V3 Spine Connector (Exact [cal6] Architecture!)
Uses the [cal6] architecture that solved V2 in 17.39s on 1 core:
  - A[18..21] = V2 FIXED (exact r=18..21 A-side compatibility for dE19=fff80020, dE20=fcff0000!)
  - E[19..21] pinned ONLY to a top V3 hw(xE17)=6 tail's sparse diffs (dE17, xE17, dE16, xE16, dE15, xE15),
    with ALL E0[11..21] values FREE!
  - dE[18] (dE14) FREE and dynamically coupled via exact r=18 equation dE18 == 0!
  - Middle connector: d[17] (r=13) FREE (w0..w5), or d[16,17] (r=12..13) FREE (w6..w7),
    or even dE[19,20] flexible (w8..w9)!
Every SAT hit is 100% independently verified forward on r=8..18 + T23 ds0/ds1 and written for full r=18..38 SMC!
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

def build_v3_conn(v3_E0, v3_E1, free_16=False, pin_e14_diff=False, free_e15_16=False):
    """
    v3_E0, v3_E1: 4-tuples for idx=18,19,20,21 (E14,E15,E16,E17) from v3_fixedAv2.txt!
    A[18..21] = EXACT V2!
    """
    cnf = CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    for i in range(7, 22):
        if i >= 18:
            A0[i] = cnf.const32(Av0[i]); A1[i] = cnf.const32(Av1[i])
        else:
            A0[i] = cnf.vec()
            if i == 17 or (free_16 and i == 16):
                A1[i] = cnf.vec()
            else:
                A1[i] = A0[i] if dA_v2[i] == 0 else cnf.add2(A0[i], cnf.const32(dA_v2[i]))

    for i in range(11, 22):
        E0[i] = cnf.vec()
        if i >= 18:
            j = i - 18
            if i == 18 and not pin_e14_diff:
                E1[i] = cnf.vec()
            elif i in (19, 20) and free_e15_16:
                E1[i] = cnf.vec()
            else:
                d = (v3_E1[j] - v3_E0[j]) & M
                E1[i] = E0[i] if d == 0 else cnf.add2(E0[i], cnf.const32(d))
                # Pin exact XOR sign bits on E15..E17 so r=18..23 SMC stays identical to V3 scout!
                if i >= 19:
                    xv = v3_E0[j] ^ v3_E1[j]
                    for b in range(32):
                        if (xv >> b) & 1:
                            cnf.eq_bit(E0[i][b], cnf.ONE if ((v3_E0[j] >> b) & 1) else cnf.ZERO)
                        else:
                            cnf.eq_bit(E0[i][b], E1[i][b])
        elif i == 17 or (free_16 and i == 16):
            E1[i] = cnf.vec()
        else:
            E1[i] = E0[i] if dE_v2[i] == 0 else cnf.add2(E0[i], cnf.const32(dE_v2[i]))

    cnf.eq_bit(E0[12][30], cnf.ZERO)

    # Exact r=18 equation: dE18 == 0 <=> dA14_V2 + dE14 + dS1(E17) + dCH(E17, E16, E15) == 0!
    lhs18 = cnf.add_many([A1[18], E1[18], cnf.S1(E1[21]), cnf.CH(E1[21], E1[20], E1[19])])
    rhs18 = cnf.add_many([A0[18], E0[18], cnf.S1(E0[21]), cnf.CH(E0[21], E0[20], E0[19])])
    cnf.eq32(lhs18, rhs18)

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
    return cnf, A0, A1, E0, E1

def load_tails(path):
    tails = []
    with open(path) as f:
        hdr = None; e0 = None
        for line in f:
            line = line.strip()
            if line.startswith("#"): hdr = line[2:]
            elif line.startswith("E0 "): e0 = [int(x, 16) for x in line.split()[1:]]
            elif line.startswith("E1 ") and e0 is not None:
                e1 = [int(x, 16) for x in line.split()[1:]]
                tails.append((hdr, e0, e1)); e0 = None
    return tails

def verify_spine(sA0, sA1, sE0, sE1):
    for idx in range(11, 22):
        for A, E in ((sA0, sE0), (sA1, sE1)):
            t2 = (S0(A[idx-1]) + MJ(A[idx-1], A[idx-2], A[idx-3])) & M
            if ((E[idx] + t2) & M) != ((A[idx-4] + A[idx]) & M): return False, f"link {idx}"
    if ((sE1[13]-S1(sE1[12])-(sE0[13]-S1(sE0[12])))&M) != dW_mod[9]: return False, "dW9"
    if (((sE1[14]-S1(sE1[13])-CH(sE1[13],sE1[12],sE1[11]))-(sE0[14]-S1(sE0[13])-CH(sE0[13],sE0[12],sE0[11])))&M) != dW_mod[10]: return False, "dW10"
    for r in range(11, 18):
        i = r + 4
        w0 = (sE0[i]-sA0[i-4]-sE0[i-4]-S1(sE0[i-1])-CH(sE0[i-1],sE0[i-2],sE0[i-3])-K[r]) & M
        w1 = (sE1[i]-sA1[i-4]-sE1[i-4]-S1(sE1[i-1])-CH(sE1[i-1],sE1[i-2],sE1[i-3])-K[r]) & M
        if ((w1 - w0) & M) != dW_mod[r]: return False, f"dW{r}"
        if r==11 and ((s0(w1)-s0(w0))&M) != ds0_11: return False, "ds0_11"
        if r==12 and ((s0(w1)-s0(w0))&M) != ds0_12: return False, "ds0_12"
        if r==16 and (((s0(w1)-s0(w0))&M)!=ds0_16 or ((s1(w1)-s1(w0))&M)!=ds1_16): return False, "ds16"
        if r==17 and (((s0(w1)-s0(w0))&M)!=ds0_17 or ((s1(w1)-s1(w0))&M)!=ds1_17): return False, "ds17"
    de18 = ((sA1[18]+sE1[18]+S1(sE1[21])+CH(sE1[21],sE1[20],sE1[19])) -
            (sA0[18]+sE0[18]+S1(sE0[21])+CH(sE0[21],sE0[20],sE0[19]))) & M
    if de18 != 0: return False, f"dE18={de18:08x}"
    return True, "OK"

def run_job(job):
    wid, tag, e0, e1, kw, seed, cadical, tout = job
    cnf, A0, A1, E0, E1 = build_v3_conn(e0, e1, **kw)
    p = f"/tmp/r39_13a_{wid}.cnf"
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
    sA0 = {i: g(A0[i]) for i in range(7, 22)}; sA1 = {i: g(A1[i]) for i in range(7, 22)}
    sE0 = {i: g(E0[i]) for i in range(11, 22)}; sE1 = {i: g(E1[i]) for i in range(11, 22)}
    ok, reason = verify_spine(sA0, sA1, sE0, sE1)
    hw17 = bin(sE0[21]^sE1[21]).count("1"); hw16 = bin(sE0[20]^sE1[20]).count("1")
    hw15 = bin(sE0[19]^sE1[19]).count("1"); hw14 = bin(sE0[18]^sE1[18]).count("1")
    diff = bin((sA0[8]^sA0[7])^(~sE0[12]&M)).count("1")
    msg = (f"  [w{wid}] {tag:40s}: SAT!!! ({reason}) in {dt:5.2f}s | hw(e17..14={hw17},{hw16},{hw15},{hw14}) "
           f"diff={diff} dE17={(sE1[21]-sE0[21])&M:08x}")
    return msg, (tag, 0xfff80020, sA0, sA1, sE0, sE1) if ok else None

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cadical", required=True)
    ap.add_argument("--tails", required=True)
    ap.add_argument("--tout", type=int, default=90)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    tails = load_tails(args.tails)
    print(f"Loaded {len(tails)} V3 fixed-A_V2 tails. Launching 10-core [cal6] SAT connector on M1 Max...", flush=True)
    jobs = [
        # w0..w5: exact [cal6] architecture (free d[17] & dE[18]) on top 6 V3 hw=6 tails!
        (0, "V3 #1 (+5.06b) d[17]+dE14 FREE",  tails[0][1], tails[0][2], dict(free_16=False), 101, args.cadical, args.tout),
        (1, "V3 #2 (+4.98b) d[17]+dE14 FREE",  tails[1][1], tails[1][2], dict(free_16=False), 202, args.cadical, args.tout),
        (2, "V3 #3 (+4.95b) d[17]+dE14 FREE",  tails[2][1], tails[2][2], dict(free_16=False), 303, args.cadical, args.tout),
        (3, "V3 #4 (+4.90b) d[17]+dE14 FREE",  tails[3][1], tails[3][2], dict(free_16=False), 404, args.cadical, args.tout),
        (4, "V3 #6 (+4.87b) d[17]+dE14 FREE",  tails[5][1], tails[5][2], dict(free_16=False), 505, args.cadical, args.tout),
        (5, "V3 #9 (+4.78b) d[17]+dE14 FREE",  tails[8][1], tails[8][2], dict(free_16=False), 606, args.cadical, args.tout),
        # w6..w7: free d[16,17] + dE[18] on top 2 V3 tails!
        (6, "V3 #1 (+5.06b) d[16,17]+dE14 F",  tails[0][1], tails[0][2], dict(free_16=True),  707, args.cadical, args.tout),
        (7, "V3 #3 (+4.95b) d[16,17]+dE14 F",  tails[2][1], tails[2][2], dict(free_16=True),  808, args.cadical, args.tout),
        # w8..w9: pin EXACT scout dE14 too on #3 and #6 (lowest hw14=5!)
        (8, "V3 #3 (+4.95b) pin-dE14 d[17] F", tails[2][1], tails[2][2], dict(free_16=False, pin_e14_diff=True), 909, args.cadical, args.tout),
        (9, "V3 #6 (+4.87b) pin-dE14 d[17] F", tails[5][1], tails[5][2], dict(free_16=False, pin_e14_diff=True), 1010, args.cadical, args.tout),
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
            f.write("A0 " + " ".join(f"{sA0.get(i,0):08x}" for i in range(7, 26)) + "\n")
            f.write("A1 " + " ".join(f"{sA1.get(i,0):08x}" for i in range(7, 26)) + "\n")
            f.write("E0 " + " ".join(f"{sE0.get(i,0):08x}" for i in range(11, 26)) + "\n")
            f.write("E1 " + " ".join(f"{sE1.get(i,0):08x}" for i in range(11, 26)) + "\n")
    print(f"\nConnected {len(recs)}/10 FULL V3 SPINES in {time.time()-t0:.2f}s -> {args.out}")

if __name__ == "__main__":
    main()
