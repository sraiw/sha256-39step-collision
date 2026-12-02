#!/usr/bin/env python3
"""
exp_r39_6a_harvest_bases.py — Fast 8-way parallel CaDiCaL harvest of distinct FixedV2
(E17, E16, E15, E14, E13) bases (25s budget) for the 10-core M1 Max exhaustive C sweeper!
"""
import sys, time, subprocess, os
from concurrent.futures import ThreadPoolExecutor
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)
import r39tail as rt
from exp_r39_1d_freeE_breakthrough import (
    CNF, Av0, Av1, Ev0, Ev1, dA_mod, dE_mod, dW_mod,
    ds0_11, ds0_12, ds0_16, ds1_16, ds0_17, ds1_17, CADICAL_BIN
)

M = 0xFFFFFFFF
t0 = time.time()

def build_cnf(c6dir_bound=None, c6eff_bound=None, neg_c6=False, mask8_bound=None):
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
    c6v = cnf.vec()
    cnf.eq32(A0[10], cnf.add_many([c6v, cnf.S0(A0[9]), cnf.MAJ(A0[9], A0[8], A0[7])]))
    use_c6 = c6v
    if neg_c6:
        nc6v = cnf.vec(); cnf.eq32(cnf.add2(c6v, nc6v), cnf.const32(0)); use_c6 = nc6v
    if c6dir_bound is not None:
        c6d = []
        for b in range(31):
            y = cnf.var(); cnf.cl.append([-use_c6[b], E0[12][b], y]); c6d.append(y)
        cnf.at_most_k(mismatches + c6d, c6dir_bound)
    if c6eff_bound is not None:
        c6e = []
        for b in range(31):
            y = cnf.var(); cnf.cl.append([-use_c6[b], E0[12][b], y])
            if b < 30: cnf.cl.append([-use_c6[b], E0[12][b+1], y])
            c6e.append(y)
        cnf.at_most_k(mismatches + c6e, c6eff_bound)
    if mask8_bound is not None:
        c6d = []
        for b in range(31):
            y = cnf.var(); cnf.cl.append([-use_c6[b], E0[12][b], y]); c6d.append(y)
        m_out = [mismatches[b] for b in range(32) if not ((rt.MASK8 >> b) & 1)]
        cnf.at_most_k(m_out + c6d, mask8_bound)
    return cnf, E0

def worker(cfg):
    wid, c6d, c6e, neg, m8, seed = cfg
    cnf, E0 = build_cnf(c6d, c6e, neg, m8)
    path = f"/tmp/r39_hb_{wid}.cnf"
    found = []
    ts = time.time()
    for k in range(60):
        if time.time() - ts > 24.0: break
        with open(path, "w") as f:
            f.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
            for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
        res = subprocess.run([CADICAL_BIN, "-q", f"--seed={seed + k*17}", "-t", "4", path],
                             capture_output=True, text=True)
        if res.returncode != 10: break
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
        bt = (get32(E0[17]), get32(E0[16]), get32(E0[15]), get32(E0[14]), get32(E0[13]), get32(E0[12]), get32(E0[11]))
        found.append(bt)
        blk = []
        for vec in (E0[17], E0[16], E0[15], E0[14], E0[13]):
            for lit in vec:
                if lit in (cnf.ZERO, cnf.ONE): continue
                v_val = vals[abs(lit)] if lit > 0 else (1 - vals[abs(lit)])
                blk.append(-lit if v_val == 1 else lit)
        cnf.cl.append(blk)
    try: os.remove(path)
    except OSError: pass
    return wid, found

cfgs = [
    (0, None, None, False, None, 1001), # unconstrained! fastest pure base discovery!
    (1, None, None, False, None, 2002),
    (2, 12,   None, False, None, 3003), # diff+c6dir <= 12
    (3, 13,   None, False, None, 4004), # diff+c6dir <= 13
    (4, None, 14,   False, None, 5005), # diff+c6eff <= 14
    (5, 13,   None, True,  None, 6006), # neg diff+c6dir <= 13
    (6, None, None, False, 8,    7007), # outM8+c6dir <= 8
    (7, None, None, False, 9,    8008), # outM8+c6dir <= 9
]

seen = {}
# Always seed our known top bases first!
for bt in [
    (Ev0[17], Ev0[16], 0xff00f821, 0x9e3a6fe9, 0xac270e77, 0x919fb36d, 0x7f608846),
    (Ev0[17], Ev0[16], 0xff00f831, 0x9e3a6fe9, 0xac630c67, 0x95dbb069, 0x7f208a4a),
    (Ev0[17], Ev0[16], Ev0[15],    Ev0[14],    Ev0[13],    Ev0[12],    Ev0[11]),
]:
    seen[bt[:5]] = bt

with ThreadPoolExecutor(max_workers=8) as ex:
    for wid, flist in ex.map(worker, cfgs):
        print(f"  worker {wid}: harvested {len(flist)} bases")
        for bt in flist:
            seen.setdefault(bt[:5], bt)

bases = list(seen.values())
out_path = os.path.join(SCRIPT_DIR, "fixedv2_harvested_bases.txt")
with open(out_path, "w") as f:
    for bt in bases:
        f.write(" ".join(f"{x:08x}" for x in bt) + "\n")
e17_diff = sum(1 for bt in bases if bt[0] != Ev0[17] or bt[1] != Ev0[16])
print(f"\nHarvested {len(bases)} UNIQUE (E17,E16,E15,E14,E13) bases ({e17_diff} with E17/E16 != V2!) in {time.time()-t0:.2f}s -> {out_path}")
