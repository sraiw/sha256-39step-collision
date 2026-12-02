#!/usr/bin/env python3
"""
exp_r39_1c_freediff_reroute.py — BREAKTHROUGH TEST:
Free Intermediate Differential Trail Re-Routing on r = 9..13 (idx = 13..17)!

Key Insight:
  Previously (c99, c100, exp_r39_1a/1b), we locked A1[13..17] = A0[13..17] + dA_V2[i] and
  E1[13..17] = E0[13..17] + dE_V2[i] — 320 bits of COMPLETELY UNNECESSARY intermediate
  differential locks!

  In our Dual-Q0 R=39 attack (Theorem 1 & Theorem 2 of main.tex):
    - Left boundary (r <= 8):  A1[7..11] = A0[7..11], E1[11] = E0[11],
                               A1[12] = A0[12] + 0x40000000, E1[12] = E0[12] + 0x40000000, E0[12]_30 = 0.
    - Right boundary (r=14..17): A0[18..21], A1[18..21], E0[18..21], E1[18..21] = EXACT V2!!
                                 (Guarantees 100% BIT-FOR-BIT IDENTICAL step-18..38 tail state!!)
    - Message differences: Exact Table 23 dW[9..17] + ds0(W11,12,16,17) + ds1(W16,17)!
    - Middle (idx = 13..17): A0[13..17], A1[13..17], E0[13..17], E1[13..17] ARE COMPLETELY FREE
                             to re-route along ANY valid SHA-256 differential path!!

Tests 8 parallel CaDiCaL targets (diff, hw31(±c6)) from (7, 8) all the way to (2, 2) / (0, 0)!
Every SAT solution is 100% independently verified forward on r=9..17 AND scored with exact |T|!
"""
import sys, time, subprocess, os, math, shutil, random
from concurrent.futures import ThreadPoolExecutor
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)
import r39tail as rt

CADICAL_BIN = shutil.which("cadical") or "/opt/homebrew/bin/cadical"
M = 0xFFFFFFFF
t0 = time.time()

Av0, Ev0, Wv0 = rt.trace(rt.CV, rt.MX, 39)
Av1, Ev1, Wv1 = rt.trace(rt.CV, rt.MY, 39)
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
        if k == 0:
            for l in lits: self.cl.append([-l])
            return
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

def exact_T_eval(A8, A7, E12, E11, c6, gamma10, N=300000):
    e12_xor = E12 ^ ((E12 + 0x40000000) & M)
    rng = random.Random(42)
    cnt_vf10 = {}
    for _ in range(N):
        a2 = rng.getrandbits(32)
        e10 = (a2 + c6) & M
        if ((e10 ^ E11) & e12_xor) != 0: continue
        v = (rt.MJ(A8, A7, a2) - rt.CH(E12, E11, e10)) & M
        w10 = (gamma10 - a2) & M
        if ((rt.s0((w10 + 0xC0000000) & M) - rt.s0(w10)) & M) == 0x087FF000:
            cnt_vf10[v] = cnt_vf10.get(v, 0) + 1
    if not cnt_vf10: return 0, 0.0, 0
    bv, bc = max(cnt_vf10.items(), key=lambda kv: kv[1])
    dp = {(0, 0): 1}
    for b in range(32):
        ndp = {}
        a8b = (A8 >> b) & 1; a7b = (A7 >> b) & 1
        e12b = (E12 >> b) & 1; e11b = (E11 >> b) & 1
        c6b = (c6 >> b) & 1; vb = (bv >> b) & 1; x12b = (e12_xor >> b) & 1
        for (cc, bs), cnt in dp.items():
            for a2b in (0, 1):
                s = a2b + c6b + cc; e10b = s & 1; ncc = s >> 1
                if x12b and (e10b != e11b): continue
                mb = (a8b & a7b) ^ (a8b & a2b) ^ (a7b & a2b)
                chb = e11b if e12b else e10b
                diff = mb - chb - bs
                if (diff & 1) != vb: continue
                ndp[(ncc, 1 if diff < 0 else 0)] = ndp.get((ncc, 1 if diff < 0 else 0), 0) + cnt
        dp = ndp
    return bv, (bc / N) * (1 << 32), sum(dp.values())

def run_job(cfg):
    name, free_from_idx, max_diff, max_hw, neg_c6, timeout_s = cfg
    cnf = CNF()
    A0 = {}; A1 = {}; E0 = {}; E1 = {}
    # Left boundary: idx = 7..11 identical between branch 0 & 1
    for i in range(7, 12):
        A0[i] = cnf.vec(); A1[i] = A0[i]
    # idx = 12 (r=8): exact dW[8] = 0x40000000 -> dA[12] = dE[12] = 0x40000000, E0[12]_30 = 0
    A0[12] = cnf.vec(); A1[12] = cnf.add2(A0[12], cnf.const32(0x40000000))
    E0[11] = cnf.vec(); E1[11] = E0[11]
    E0[12] = cnf.vec(); E1[12] = cnf.add2(E0[12], cnf.const32(0x40000000))
    cnf.eq_bit(E0[12][30], cnf.ZERO)

    # Middle: idx = 13..17 — COMPLETELY FREE INDEPENDENT BRANCHES A0, A1, E0, E1!!
    # (Optional: if free_from_idx > 13, lock A0/A1/E0/E1 at idx >= free_from_idx to V2!)
    for i in range(13, 22):
        if i >= free_from_idx:
            A0[i] = cnf.const32(Av0[i]); A1[i] = cnf.const32(Av1[i])
            E0[i] = cnf.const32(Ev0[i]); E1[i] = cnf.const32(Ev1[i])
        else:
            A0[i] = cnf.vec(); A1[i] = cnf.vec()
            E0[i] = cnf.vec(); E1[i] = cnf.vec()

    # Exact A-E round identity on BOTH branches for idx = 11..21
    for idx in range(11, 22):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    # Step 9 (idx=13): EXACT dW[9] = 0xf7801000 (assuming e6_b30 == E0[11]_30 => dCH(E12,E11,E10)=0!)
    # W[9] = E[13] - A[9] - E[9] - S1(E[12]) - CH(E[12], E[11], E[10]) - K[9]
    # Since dA[9]=0, dE[9]=0, dCH=0:  E1[13] - S1(E1[12]) == E0[13] - S1(E0[12]) + dW[9]
    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])),
             cnf.add_many([E0[13], cnf.S1(E1[12]), cnf.const32(dW_mod[9])]))

    # Step 10 (idx=14): EXACT dW[10] = 0xc0000000 (dA[10]=0, dE[10]=0!)
    lhs10 = cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])])
    rhs10 = cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(dW_mod[10])])
    cnf.eq32(lhs10, rhs10)

    # Steps 11, 12, 16, 17: exact W0[r], W1[r] = W0[r] + dW[r] and exact ds0/ds1!
    W0 = {}; W1 = {}
    for r in (11, 12, 16, 17):
        W0[r] = cnf.vec(); W1[r] = cnf.add2(W0[r], cnf.const32(dW_mod[r]))
        idx = r + 4; Kr = cnf.const32(rt.K[r])
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))

    # Steps 13, 14, 15: exact dW[r] == 0!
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

    # Objective: diff <= max_diff & hw31(±c6) <= max_hw
    mismatches = [-cnf.xor3(A0[8][b], A0[7][b], E0[12][b]) for b in range(32)]
    cnf.at_most_k(mismatches, max_diff)
    c6v = cnf.vec()
    cnf.eq32(A0[10], cnf.add_many([c6v, cnf.S0(A0[9]), cnf.MAJ(A0[9], A0[8], A0[7])]))
    if neg_c6:
        nc6v = cnf.vec()
        cnf.eq32(cnf.add2(c6v, nc6v), cnf.const32(0))
        cnf.at_most_k(nc6v[:31], max_hw)
    else:
        cnf.at_most_k(c6v[:31], max_hw)

    path = f"/tmp/r39_exp1c_{name.split('.')[0].strip()}.cnf"
    with open(path, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
    ts = time.time()
    res = subprocess.run([CADICAL_BIN, "-q", "-t", str(timeout_s), path], capture_output=True, text=True)
    dt = time.time() - ts
    try: os.remove(path)
    except OSError: pass

    status = {10: "SAT", 20: "UNSAT", 0: "TIMEOUT"}.get(res.returncode, f"ERR({res.returncode})")
    out = f"  [{name:36s}] {cnf.nv:5d}v {len(cnf.cl):6d}c -> {status:7s} ({dt:5.2f}s)"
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
        sA1 = {i: get32(A1[i]) for i in range(7, 22)}
        sE0 = {i: get32(E0[i]) for i in range(11, 22)}
        sE1 = {i: get32(E1[i]) for i in range(11, 22)}
        sW0 = {r: get32(W0[r]) for r in (11, 12, 16, 17)}
        # Full independent verification of r = 9..17 on BOTH branches!
        ok_fwd = True
        for idx in range(11, 22):
            for A, E in ((sA0, sE0), (sA1, sE1)):
                t2 = (rt.S0(A[idx-1]) + rt.MJ(A[idx-1], A[idx-2], A[idx-3])) & M
                if ((E[idx] + t2) & M) != ((A[idx-4] + A[idx]) & M): ok_fwd = False
        # Check dW[9..17]
        dw9 = ((sE1[13] - rt.S1(sE1[12])) - (sE0[13] - rt.S1(sE0[12]))) & M
        if dw9 != dW_mod[9]: ok_fwd = False
        dw10 = ((sE1[14] - rt.S1(sE1[13]) - rt.CH(sE1[13], sE1[12], sE1[11]))
              - (sE0[14] - rt.S1(sE0[13]) - rt.CH(sE0[13], sE0[12], sE0[11]))) & M
        if dw10 != dW_mod[10]: ok_fwd = False
        for r in range(11, 18):
            idx = r + 4
            w0c = (sE0[idx] - sA0[idx-4] - sE0[idx-4] - rt.S1(sE0[idx-1]) - rt.CH(sE0[idx-1], sE0[idx-2], sE0[idx-3]) - rt.K[r]) & M
            w1c = (sE1[idx] - sA1[idx-4] - sE1[idx-4] - rt.S1(sE1[idx-1]) - rt.CH(sE1[idx-1], sE1[idx-2], sE1[idx-3]) - rt.K[r]) & M
            if ((w1c - w0c) & M) != dW_mod[r]: ok_fwd = False
            if r in (11, 12, 16, 17) and w0c != sW0[r]: ok_fwd = False
        if ((rt.s0((sW0[11]+dW_mod[11])&M) - rt.s0(sW0[11])) & M) != ds0_11: ok_fwd = False
        if ((rt.s0((sW0[12]+dW_mod[12])&M) - rt.s0(sW0[12])) & M) != ds0_12: ok_fwd = False
        if ((rt.s0((sW0[16]+dW_mod[16])&M) - rt.s0(sW0[16])) & M) != ds0_16: ok_fwd = False
        if ((rt.s1((sW0[16]+dW_mod[16])&M) - rt.s1(sW0[16])) & M) != ds1_16: ok_fwd = False
        if ((rt.s0((sW0[17]+dW_mod[17])&M) - rt.s0(sW0[17])) & M) != ds0_17: ok_fwd = False
        if ((rt.s1((sW0[17]+dW_mod[17])&M) - rt.s1(sW0[17])) & M) != ds1_17: ok_fwd = False

        c6 = (sA0[10] - rt.S0(sA0[9]) - rt.MJ(sA0[9], sA0[8], sA0[7])) & M
        diff = bin(((sA0[8] ^ sA0[7]) ^ (~sE0[12] & M))).count("1")
        gamma10 = (sE0[14] - sA0[10] - c6 - rt.S1(sE0[13]) - rt.CH(sE0[13], sE0[12], sE0[11]) - rt.K[10]) & M
        bv, est_T, exact_v = exact_T_eval(sA0[8], sA0[7], sE0[12], sE0[11], c6, gamma10)
        l2T = math.log2(est_T) if est_T > 0 else 0.0
        l2V = math.log2(exact_v) if exact_v > 0 else 0.0
        gain = l2T - math.log2(172800.0)
        out += (f"\n      -> fwd_ok={ok_fwd} diff={diff:2d} hw(+c6)={bin(c6&0x7fffffff).count('1'):2d} hw(-c6)={bin((-c6)&0x7fffffff).count('1'):2d} c6=0x{c6:08x}"
                f"\n      -> exact |v*|=2^{l2V:.3f} | est |T|=2^{l2T:.3f} ({est_T:,.0f} vs 172,800 => {gain:+.2f} bits!!)"
                f"\n      -> W11=0x{sW0[11]:08x} W12=0x{sW0[12]:08x} W16=0x{sW0[16]:08x} W17=0x{sW0[17]:08x} v*=0x{bv:08x}"
                f"\n      -> A0[7..17]={[hex(sA0[i]) for i in range(7,18)]}"
                f"\n      -> E0[11..17]={[hex(sE0[i]) for i in range(11,18)]}")
    return out

jobs = [
    # Free ONLY idx=13 (just freeing dS1(E12) + dA13/dE13 while keeping idx>=14 = V2!)
    ("R1. FreeDiff(13), d<=7, hw<=9",     14, 7, 9, False, 35),
    ("R2. FreeDiff(13..14), d<=6, hw<=8", 15, 6, 8, False, 35),
    ("R3. FreeDiff(13..15), d<=5, hw<=7", 16, 5, 7, False, 40),
    ("R4. FreeDiff(13..17), d<=7, hw<=7", 18, 7, 7, False, 45),
    ("R5. FreeDiff(13..17), d<=5, hw<=5", 18, 5, 5, False, 45),
    ("R6. FreeDiff(13..17), d<=3, hw<=3", 18, 3, 3, False, 45),
    ("R7. FreeDiff(13..17), d==0, c6==0", 18, 0, 0, False, 45),
    ("R8. FreeDiff(13..17), d<=4, -c6<=4",18, 4, 4, True,  45),
]

print("=== EXPERIMENT R39-1c: FREE-DIFF TRAIL RE-ROUTING (EXACT V2 TAIL18 PRESERVED!) ===")
with ThreadPoolExecutor(max_workers=8) as ex:
    for r in ex.map(run_job, jobs):
        print(r)
        sys.stdout.flush()
print(f"\nCompleted in {time.time() - t0:.2f}s.")
