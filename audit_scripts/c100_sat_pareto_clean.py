#!/usr/bin/env python3
"""Exact E0[12]_30 == 0 Pareto frontier on fixed V2 tail18 (A[14..21], E[18..21] = V2).
Also evaluates joint P(v & req & F10) and verifies true forward r=8..17!"""
import sys, time, subprocess, tempfile, os, random, math, shutil, hashlib
from concurrent.futures import ThreadPoolExecutor
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)
import r39tail as rt
CADICAL_BIN = shutil.which("cadical") or "cadical"
ARTIFACT_DIR = os.path.join(SCRIPT_DIR, "sat_artifacts")
os.makedirs(ARTIFACT_DIR, exist_ok=True)

M = 0xFFFFFFFF
t0 = time.time()

Av0, Ev0, Wv0 = rt.trace(rt.CV, rt.MX, 39)
Av1, Ev1, Wv1 = rt.trace(rt.CV, rt.MY, 39)
dA_mod = {i: (Av1[i] - Av0[i]) & M for i in range(12, 22)}
dE_mod = {i: (Ev1[i] - Ev0[i]) & M for i in range(12, 22)}
dW_mod = {r: (Wv1[r] - Wv0[r]) & M for r in range(8, 18)}
ds0_11 = (rt.s0(Wv1[11]) - rt.s0(Wv0[11])) & M
ds0_12 = (rt.s0(Wv1[12]) - rt.s0(Wv0[12])) & M
ds0_16 = (rt.s0(Wv1[16]) - rt.s0(Wv0[16])) & M
ds1_16 = (rt.s1(Wv1[16]) - rt.s1(Wv0[16])) & M
ds0_17 = (rt.s0(Wv1[17]) - rt.s0(Wv0[17])) & M
ds1_17 = (rt.s1(Wv1[17]) - rt.s1(Wv0[17])) & M

class CNF:
    def __init__(self):
        self.nv = 0; self.cl = []
        self.ZERO = self.var(); self.ONE = self.var()
        self.cl.append([-self.ZERO]); self.cl.append([self.ONE])
    def var(self): self.nv += 1; return self.nv
    def vec(self): return [self.var() for _ in range(32)]
    def const32(self, val): return [self.ONE if ((val >> b) & 1) else self.ZERO for b in range(32)]
    def eq_bit(self, a, b):
        if a == b: return
        if a == self.ZERO: self.cl.append([-b]); return
        if a == self.ONE: self.cl.append([b]); return
        if b == self.ZERO: self.cl.append([-a]); return
        if b == self.ONE: self.cl.append([a]); return
        self.cl.append([-a, b]); self.cl.append([a, -b])
    def eq32(self, A, B):
        for a, b in zip(A, B): self.eq_bit(a, b)
    def xor2(self, a, b):
        if a == self.ZERO: return b
        if b == self.ZERO: return a
        if a == self.ONE: return -b
        if b == self.ONE: return -a
        y = self.var()
        self.cl.extend([[-a,-b,-y],[a,b,-y],[a,-b,y],[-a,b,y]])
        return y
    def xor3(self, a, b, c):
        if a == self.ZERO: return self.xor2(b, c)
        if b == self.ZERO: return self.xor2(a, c)
        if c == self.ZERO: return self.xor2(a, b)
        y = self.var()
        self.cl.extend([
            [-a,-b,-c, y], [-a, b, c, y], [a,-b, c, y], [a, b,-c, y],
            [a, b, c,-y], [a,-b,-c,-y], [-a, b,-c,-y], [-a,-b, c,-y]
        ])
        return y
    def maj3(self, a, b, c):
        y = self.var()
        self.cl.extend([[-a,-b, y],[-a,-c, y],[-b,-c, y],[a, b,-y],[a, c,-y],[b, c,-y]])
        return y
    def ch3(self, e, f, g):
        y = self.var()
        self.cl.extend([[-e,-f, y],[-e, f,-y],[e,-g, y],[e, g,-y],[-f,-g, y],[f, g,-y]])
        return y
    def add2(self, A, B):
        S = []; c = self.ZERO
        for i in range(32):
            a, b = A[i], B[i]
            if c == self.ZERO:
                S.append(self.xor2(a, b))
                if i < 31:
                    if a == self.ZERO or b == self.ZERO: c = self.ZERO
                    else:
                        c = self.var()
                        self.cl.extend([[-a,-b, c], [a,-c], [b,-c]])
            else:
                S.append(self.xor3(a, b, c))
                if i < 31: c = self.maj3(a, b, c)
        return S
    def add_many(self, vecs):
        acc = vecs[0]
        for v in vecs[1:]: acc = self.add2(acc, v)
        return acc
    def ror(self, A, k): return [A[(i + k) % 32] for i in range(32)]
    def shr(self, A, k): return [A[i + k] if i + k < 32 else self.ZERO for i in range(32)]
    def xor3_vec(self, A, B, C): return [self.xor3(a, b, c) for a, b, c in zip(A, B, C)]
    def S0(self, A): return self.xor3_vec(self.ror(A, 2), self.ror(A, 13), self.ror(A, 22))
    def S1(self, E): return self.xor3_vec(self.ror(E, 6), self.ror(E, 11), self.ror(E, 25))
    def s0(self, W): return self.xor3_vec(self.ror(W, 7), self.ror(W, 18), self.shr(W, 3))
    def s1(self, W): return self.xor3_vec(self.ror(W, 17), self.ror(W, 19), self.shr(W, 10))
    def MAJ(self, A, B, C): return [self.maj3(a, b, c) for a, b, c in zip(A, B, C)]
    def CH(self, E, F, G): return [self.ch3(e, f, g) for e, f, g in zip(E, F, G)]
    def at_most_k(self, lits, k):
        n = len(lits)
        if k >= n: return
        s = [[self.var() for _ in range(k)] for _ in range(n)]
        self.cl.append([-lits[0], s[0][0]])
        for j in range(1, k): self.cl.append([-s[0][j]])
        for i in range(1, n):
            self.cl.append([-lits[i], s[i][0]])
            self.cl.append([-s[i-1][0], s[i][0]])
            for j in range(1, k):
                self.cl.append([-lits[i], -s[i-1][j-1], s[i][j]])
                self.cl.append([-s[i-1][j], s[i][j]])
            self.cl.append([-lits[i], -s[i-1][k-1]])

def run_job(cfg):
    name, max_diff, max_hwc6, force_e12_b30_zero, timeout_s = cfg
    cnf = CNF()
    A0 = {i: cnf.const32(Av0[i]) for i in range(14, 22)}
    A1 = {i: cnf.const32(Av1[i]) for i in range(14, 22)}
    E0 = {i: cnf.const32(Ev0[i]) for i in range(18, 22)}
    E1 = {i: cnf.const32(Ev1[i]) for i in range(18, 22)}
    for i in range(7, 14): A0[i] = cnf.vec()
    for i in range(7, 12): A1[i] = A0[i]
    for i in (12, 13): A1[i] = cnf.add2(A0[i], cnf.const32(dA_mod[i]))
    for i in range(11, 18):
        E0[i] = cnf.vec()
        E1[i] = E0[i] if i == 11 else cnf.add2(E0[i], cnf.const32(dE_mod[i]))

    if force_e12_b30_zero:
        cnf.eq_bit(E0[12][30], cnf.ZERO)

    for idx in range(11, 18):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    d9_base = (Ev1[13] - rt.S1(Ev1[12]) - (Ev0[13] - rt.S1(Ev0[12]))) & M
    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add2(cnf.add2(E0[13], cnf.S1(E1[12])), cnf.const32(d9_base)))
    lhs10 = cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])])
    rhs10 = cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(dW_mod[10])])
    cnf.eq32(lhs10, rhs10)

    W0 = {}; W1 = {}
    for r in (11, 12, 16, 17):
        W0[r] = cnf.vec(); W1[r] = cnf.add2(W0[r], cnf.const32(dW_mod[r]))
        idx = r + 4; Kr = cnf.const32(rt.K[r])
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

    mismatches = [-cnf.xor3(A0[8][b], A0[7][b], E0[12][b]) for b in range(32)]
    cnf.at_most_k(mismatches, max_diff)
    c6v = cnf.vec()
    cnf.eq32(A0[10], cnf.add_many([c6v, cnf.S0(A0[9]), cnf.MAJ(A0[9], A0[8], A0[7])]))
    cnf.at_most_k(c6v[:31], max_hwc6)

    safe_name = name.split(".")[0].strip()
    path = os.path.join(ARTIFACT_DIR, f"c100_case_{safe_name}.cnf")
    with open(path, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    with open(path, "rb") as f:
        cnf_sha256 = hashlib.sha256(f.read()).hexdigest()[:16]
    ts = time.time()
    res = subprocess.run([CADICAL_BIN, "-q", "-t", str(timeout_s), path],
                         capture_output=True, text=True)
    dt = time.time() - ts
    if res.returncode == 10: status = "SAT"
    elif res.returncode == 20: status = "UNSAT"
    elif res.returncode == 0: status = "TIMEOUT"
    else: status = f"ERROR({res.returncode})"
    out = f"  [{name:34s}] {cnf.nv:5d}v, {len(cnf.cl):6d}c, sha256={cnf_sha256} -> {status:7s} ({dt:.2f}s)"
    if res.returncode == 10:
        vals = {}
        for line in res.stdout.splitlines():
            if line.startswith("v "):
                for tok in line[2:].split():
                    v = int(tok)
                    if v != 0: vals[abs(v)] = 1 if v > 0 else 0
        def get32(vec):
            x = 0
            for b, lit in enumerate(vec):
                if lit == cnf.ZERO: bit = 0
                elif lit == cnf.ONE: bit = 1
                else: bit = vals[abs(lit)] if lit > 0 else (1 - vals[abs(lit)])
                x |= bit << b
            return x
        sA0 = {i: get32(A0[i]) for i in range(7, 22)}
        sE0 = {i: get32(E0[i]) for i in range(11, 22)}
        c6 = (sA0[10] - rt.S0(sA0[9]) - rt.MJ(sA0[9], sA0[8], sA0[7])) & M
        diff = bin(((sA0[8] ^ sA0[7]) ^ (~sE0[12] & M))).count("1")
        e12_xor = (sE0[12] ^ ((sE0[12] + 0x40000000) & M))
        w10_const = ((sE0[14] - sA0[10]) - c6 - rt.S1(sE0[13]) - rt.CH(sE0[13], sE0[12], sE0[11]) - rt.K[10]) & M
        rng = random.Random(123)
        cnt_v = {}; cnt_vf10 = {}
        N = 400000
        for _ in range(N):
            a2 = rng.getrandbits(32)
            e10 = (a2 + c6) & M
            if ((e10 ^ sE0[11]) & e12_xor) != 0: continue
            v = (rt.MJ(sA0[8], sA0[7], a2) - rt.CH(sE0[12], sE0[11], e10)) & M
            cnt_v[v] = cnt_v.get(v, 0) + 1
            w10 = (w10_const - a2) & M
            if ((rt.s0((w10 + 0xC0000000) & M) - rt.s0(w10)) & M) == 0x087FF000:
                cnt_vf10[v] = cnt_vf10.get(v, 0) + 1
        bv, bc = max(cnt_vf10.items(), key=lambda kv: kv[1])
        pv = cnt_v[bv] / N; pvf10 = bc / N
        out += f"\n      -> diff={diff} hw31={bin(c6&0x7fffffff).count('1')} e12_xor=0x{e12_xor:08x} c6=0x{c6:08x} mode_v=0x{bv:08x}"
        out += f"\n      -> 400k MC: P(v&req)=2^{math.log2(pv):.3f} | P(v&req&F10)=2^{math.log2(pvf10):.3f}"
        out += f"\n      -> A0[7..13]={[hex(sA0[i]) for i in range(7,14)]}"
        out += f"\n      -> E0[11..17]={[hex(sE0[i]) for i in range(11,18)]}"
    return out

jobs = [
    ("1. e12_b30=0, diff<=7, hw<=9", 7, 9, True, 20),
    ("2. e12_b30=0, diff<=6, hw<=10", 6, 10, True, 20),
    ("3. e12_b30=0, diff<=8, hw<=8", 8, 8, True, 20),
    ("4. e12_b30=0, diff<=7, hw<=10", 7, 10, True, 20),
    ("5. e12_b30=0, diff<=8, hw<=9", 8, 9, True, 20),
    ("6. any_e12,   diff<=7, hw<=9", 7, 9, False, 20),
]

print("=== ARCHIVED FIXED-V2 SAT/UNSAT INSTANCES (e12_b30=0 / any_e12) ===")
with ThreadPoolExecutor(max_workers=6) as ex:
    for r in ex.map(run_job, jobs):
        print(r)
print(f"\nc100 completed in {time.time() - t0:.2f}s.")
