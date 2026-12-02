#!/usr/bin/env python3
"""
exp_r39_8a_deep_harvest.py — Standalone Parallel CaDiCaL FixedV2 (E15, E14, E13) Base Harvester.
Uses the proved E17=V2, E16=V2, A13=V2, A12=V2 reduction (41K clauses, ~3x faster!) and runs
disjoint Pareto-frontier workers targeting pure diff<=5/6, diff+ceff<=12..14, cdir, and neg-c6!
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

# Compute V2 spine constants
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
    Av0[3-j] = Av1[3-j] = CV[j]
    Ev0[3-j] = Ev1[3-j] = CV[4+j]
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
d9_base = (Ev1[13] - S1(Ev1[12]) - (Ev0[13] - S1(Ev0[12]))) & M

class CNF:
    def __init__(self):
        self.nv = 1
        self.cl = [[1]]
        self.ONE = 1
        self.ZERO = -1
    def var(self):
        self.nv += 1
        return self.nv
    def vec(self):
        return [self.var() for _ in range(32)]
    def const32(self, v):
        return [self.ONE if ((v >> b) & 1) else self.ZERO for b in range(32)]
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
        z = self.var()
        self.cl.extend([[-a,-b,-z],[a,b,-z],[a,-b,z],[-a,b,z]])
        return z
    def xor3(self, a, b, c):
        return self.xor2(self.xor2(a, b), c)
    def and2(self, a, b):
        if a == self.ZERO or b == self.ZERO: return self.ZERO
        if a == self.ONE: return b
        if b == self.ONE: return a
        if a == b: return a
        if a == -b: return self.ZERO
        z = self.var()
        self.cl.extend([[-z, a], [-z, b], [-a, -b, z]])
        return z
    def maj3(self, a, b, c):
        if a == b: return a
        if a == c: return a
        if b == c: return b
        if a == -b: return c
        if a == -c: return b
        if b == -c: return a
        z = self.var()
        self.cl.extend([[-a,-b,z],[-a,-c,z],[-b,-c,z],[a,b,-z],[a,c,-z],[b,c,-z]])
        return z
    def ch3(self, e, f, g):
        if e == self.ONE: return f
        if e == self.ZERO: return g
        if f == g: return f
        z = self.var()
        self.cl.extend([[-e,-f,z],[-e,f,-z],[e,-g,z],[e,g,-z]])
        return z
    def add2(self, u, v):
        out = []; c = self.ZERO
        for a, b in zip(u, v):
            out.append(self.xor3(a, b, c))
            c = self.maj3(a, b, c)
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

def build_cnf(diff_max=None, ceff_max=None, cdir_max=None, sum_ceff_max=None, sum_cdir_max=None,
              neg_c6=False, bit_pin=None, fix_words=None, forbid_word=None):
    cnf = CNF()
    A0 = {i: cnf.const32(Av0[i]) for i in range(12, 22)}
    A1 = {i: cnf.const32(Av1[i]) for i in range(12, 22)}
    E0 = {i: cnf.const32(Ev0[i]) for i in range(16, 22)}
    E1 = {i: cnf.const32(Ev1[i]) for i in range(16, 22)}
    for i in range(7, 12): A0[i] = cnf.vec(); A1[i] = A0[i]
    for i in range(11, 16):
        if fix_words and i in fix_words:
            E0[i] = cnf.const32(fix_words[i])
        else:
            E0[i] = cnf.vec()
        E1[i] = E0[i] if i == 11 else cnf.add2(E0[i], cnf.const32(dE_mod[i]))
    cnf.eq_bit(E0[12][30], cnf.ZERO)
    if bit_pin is not None:
        idx_p, bit_p, val_p = bit_pin
        cnf.eq_bit(E0[idx_p][bit_p], cnf.ONE if val_p else cnf.ZERO)
    if forbid_word is not None:
        idx_f, val_f = forbid_word
        blk = []
        for b in range(32):
            lit = E0[idx_f][b]
            if lit in (cnf.ZERO, cnf.ONE): continue
            blk.append(-lit if ((val_f >> b) & 1) else lit)
        if blk: cnf.cl.append(blk)

    for idx in range(11, 16):
        for A, E in ((A0, E0), (A1, E1)):
            t2 = cnf.add2(cnf.S0(A[idx-1]), cnf.MAJ(A[idx-1], A[idx-2], A[idx-3]))
            cnf.eq32(cnf.add2(E[idx], t2), cnf.add2(A[idx-4], A[idx]))

    cnf.eq32(cnf.add2(E1[13], cnf.S1(E0[12])), cnf.add2(cnf.add2(E0[13], cnf.S1(E1[12])), cnf.const32(d9_base)))
    lhs10 = cnf.add_many([E1[14], cnf.S1(E0[13]), cnf.CH(E0[13], E0[12], E0[11])])
    rhs10 = cnf.add_many([E0[14], cnf.S1(E1[13]), cnf.CH(E1[13], E1[12], E1[11]), cnf.const32(dW_mod[10])])
    cnf.eq32(lhs10, rhs10)

    W0, W1 = {}, {}
    for r in (11, 12):
        W0[r] = cnf.vec(); W1[r] = cnf.add2(W0[r], cnf.const32(dW_mod[r]))
        idx = r + 4; Kr = cnf.const32(K[r])
        for A, E, W in ((A0, E0, W0), (A1, E1, W1)):
            cnf.eq32(E[idx], cnf.add_many([A[idx-4], E[idx-4], cnf.S1(E[idx-1]), cnf.CH(E[idx-1], E[idx-2], E[idx-3]), Kr, W[r]]))
    for r in (13, 14):
        idx = r + 4
        lhs = cnf.add_many([E1[idx], A0[idx-4], E0[idx-4], cnf.S1(E0[idx-1]), cnf.CH(E0[idx-1], E0[idx-2], E0[idx-3])])
        rhs = cnf.add_many([E0[idx], A1[idx-4], E1[idx-4], cnf.S1(E1[idx-1]), cnf.CH(E1[idx-1], E1[idx-2], E1[idx-3])])
        cnf.eq32(lhs, rhs)
    cnf.eq32(cnf.s0(W1[11]), cnf.add2(cnf.s0(W0[11]), cnf.const32(ds0_11)))
    cnf.eq32(cnf.s0(W1[12]), cnf.add2(cnf.s0(W0[12]), cnf.const32(ds0_12)))

    mm = [-cnf.xor3(A0[8][b], A0[7][b], E0[12][b]) for b in range(32)]
    if diff_max is not None:
        cnf.at_most_k(mm, diff_max)

    if any(x is not None for x in (ceff_max, cdir_max, sum_ceff_max, sum_cdir_max)):
        c6v = cnf.vec()
        cnf.eq32(A0[10], cnf.add_many([c6v, cnf.S0(A0[9]), cnf.MAJ(A0[9], A0[8], A0[7])]))
        use_c6 = c6v
        if neg_c6:
            nc6v = cnf.vec(); cnf.eq32(cnf.add2(c6v, nc6v), cnf.const32(0)); use_c6 = nc6v
        if ceff_max is not None or sum_ceff_max is not None:
            c6e = []
            for b in range(31):
                y = cnf.var(); cnf.cl.append([-use_c6[b], E0[12][b], y])
                if b < 30: cnf.cl.append([-use_c6[b], E0[12][b+1], y])
                c6e.append(y)
            if ceff_max is not None: cnf.at_most_k(c6e, ceff_max)
            if sum_ceff_max is not None: cnf.at_most_k(mm + c6e, sum_ceff_max)
        if cdir_max is not None or sum_cdir_max is not None:
            c6d = []
            for b in range(31):
                y = cnf.var(); cnf.cl.append([-use_c6[b], E0[12][b], y]); c6d.append(y)
            if cdir_max is not None: cnf.at_most_k(c6d, cdir_max)
            if sum_cdir_max is not None: cnf.at_most_k(mm + c6d, sum_cdir_max)
    return cnf, E0

def run_worker(args):
    wid, tag, kw, seed, cadical_bin, budget, per_call_t = args
    cnf, E0 = build_cnf(**kw)
    path = f"/tmp/r39_dh_{os.getpid()}_{wid}.cnf"
    found = []
    ts = time.time()
    for k in range(300):
        rem = budget - (time.time() - ts)
        if rem < 1.5: break
        tlim = min(per_call_t, max(1, int(rem)))
        with open(path, "w") as f:
            f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
            for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
        res = subprocess.run([cadical_bin, "-q", f"--seed={seed + k*31}", "-t", str(tlim), path],
                             capture_output=True, text=True)
        if res.returncode != 10:
            if res.returncode == 20: break # exhausted!
            continue # timeout on this seed -> try next seed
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
        bt = (Ev0[17], Ev0[16], get32(E0[15]), get32(E0[14]), get32(E0[13]))
        found.append(bt)
        blk = []
        for vec in (E0[15], E0[14], E0[13]):
            for lit in vec:
                if lit in (cnf.ZERO, cnf.ONE): continue
                v_val = vals[abs(lit)] if lit > 0 else (1 - vals[abs(lit)])
                blk.append(-lit if v_val == 1 else lit)
        cnf.cl.append(blk)
    try: os.remove(path)
    except OSError: pass
    return wid, tag, found

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["m1max", "m3", "m1max_w2", "m3_w2"], required=True)
    ap.add_argument("--cadical", required=True)
    ap.add_argument("--budget", type=float, default=95.0)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    if args.mode == "m1max":
        specs = [
            (0, "diff<=5 (all)",         dict(diff_max=5), 1101, 10),
            (1, "diff<=5 E14[31]=0",     dict(diff_max=5, bit_pin=(14,31,0)), 2202, 10),
            (2, "diff<=5 E14[31]=1",     dict(diff_max=5, bit_pin=(14,31,1)), 3303, 10),
            (3, "diff<=6 ceff<=9",       dict(diff_max=6, ceff_max=9),  4404, 10),
            (4, "diff<=6 ceff<=10",      dict(diff_max=6, ceff_max=10), 5505, 8),
            (5, "diff<=6 ceff<=11",      dict(diff_max=6, ceff_max=11), 6606, 6),
            (6, "diff+ceff<=12",         dict(sum_ceff_max=12), 7707, 10),
            (7, "diff+ceff<=13 (A)",     dict(sum_ceff_max=13), 8808, 8),
            (8, "diff+ceff<=13 E14[31]=0", dict(sum_ceff_max=13, bit_pin=(14,31,0)), 9909, 8),
            (9, "diff<=7 ceff<=9",       dict(diff_max=7, ceff_max=9), 10101, 6),
        ]
        n_thr = 10
    elif args.mode == "m1max_w2":
        specs = [
            (20, "PURE diff<=7 (all)",     dict(diff_max=7), 20001, 8),
            (21, "PURE diff<=7 E15!=d825", dict(diff_max=7, forbid_word=(15, 0xff00d825)), 21001, 8),
            (22, "PURE diff<=7 E14[31]=1", dict(diff_max=7, bit_pin=(14,31,1)), 22001, 8),
            (23, "PURE diff<=8 E15=d825",  dict(diff_max=8, fix_words={15: 0xff00d825}), 23001, 6),
            (24, "PURE diff<=10 E15,14*",  dict(diff_max=10, fix_words={15: 0xff00d825, 14: 0x1e3b4ffd}), 24001, 4),
            (25, "PURE diff<=8 E14[31]=0", dict(diff_max=8, bit_pin=(14,31,0)), 25001, 6),
            (26, "PURE diff<=8 E14[31]=1", dict(diff_max=8, bit_pin=(14,31,1)), 26001, 6),
            (27, "PURE diff<=8 E15!=d825", dict(diff_max=8, forbid_word=(15, 0xff00d825)), 27001, 6),
            (28, "diff<=8 ceff<=11",       dict(diff_max=8, ceff_max=11), 28001, 6),
            (29, "diff<=8 ceff<=12",       dict(diff_max=8, ceff_max=12), 29001, 6),
        ]
        n_thr = 10
    elif args.mode == "m3_w2":
        specs = [
            (30, "PURE diff<=8 (all)",     dict(diff_max=8), 30001, 6),
            (31, "PURE diff<=8 E13[31]=0", dict(diff_max=8, bit_pin=(13,31,0)), 31001, 6),
            (32, "PURE diff<=8 E13[31]=1", dict(diff_max=8, bit_pin=(13,31,1)), 32001, 6),
            (33, "PURE diff<=9 E15=d825",  dict(diff_max=9, fix_words={15: 0xff00d825}), 33001, 5),
            (34, "diff<=8 E15=ff00f821",   dict(diff_max=8, fix_words={15: 0xff00f821}), 34001, 6),
            (35, "diff<=8 E15=ff00f831",   dict(diff_max=8, fix_words={15: 0xff00f831}), 35001, 6),
            (36, "diff<=8 E15=ff00f825",   dict(diff_max=8, fix_words={15: 0xff00f825}), 36001, 6),
            (37, "diff<=8 NEG nceff<=12",  dict(diff_max=8, ceff_max=12, neg_c6=True), 37001, 6),
        ]
        n_thr = 8
    else:
        specs = [
            (10, "diff<=6 (pure A)",     dict(diff_max=6), 11111, 6),
            (11, "diff<=6 E14[31]=1",    dict(diff_max=6, bit_pin=(14,31,1)), 12222, 6),
            (12, "diff<=7 cdir<=5",      dict(diff_max=7, cdir_max=5), 13333, 8),
            (13, "diff<=7 cdir<=6",      dict(diff_max=7, cdir_max=6), 14444, 6),
            (14, "diff+ceff<=14 (A)",    dict(sum_ceff_max=14), 15555, 6),
            (15, "diff<=7 ceff<=10 (A)", dict(diff_max=7, ceff_max=10), 16666, 5),
            (16, "diff+cdir<=11",        dict(sum_cdir_max=11), 17777, 8),
            (17, "NEG diff<=7 nceff<=10",dict(diff_max=7, ceff_max=10, neg_c6=True), 18888, 8),
        ]
        n_thr = 8

    t0 = time.time()
    work = [(wid, tag, kw, seed, args.cadical, args.budget, pt) for wid, tag, kw, seed, pt in specs]
    seen = set()
    with ThreadPoolExecutor(max_workers=n_thr) as ex:
        for wid, tag, flist in ex.map(run_worker, work):
            new_c = sum(1 for x in flist if x not in seen)
            for x in flist: seen.add(x)
            print(f"  [{args.mode} w{wid:02d}] {tag:24s}: {len(flist):3d} models (+{new_c:3d} unique)")
    with open(args.out, "w") as f:
        for bt in sorted(seen):
            f.write(" ".join(f"{x:08x}" for x in bt) + "\n")
    print(f"[{args.mode}] DONE in {time.time()-t0:.2f}s => {len(seen)} UNIQUE (E17..E13) bases -> {args.out}")

if __name__ == "__main__":
    main()
