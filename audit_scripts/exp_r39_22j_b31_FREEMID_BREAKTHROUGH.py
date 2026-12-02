#!/usr/bin/env python3
"""exp_r39_22j_b31_FREEMID_BREAKTHROUGH.py — Free-Middle 4-P-Core b=31 Concrete Breakthrough!

22i's huge discovery:
  Removing the rotl1(V2) tight_wrap handcuffs on A[13], E[13..17], A[16..17] made concrete
  r=12..18 (with [w0]'s verified p_tail=2^-75.095 right boundary + dW11=0x0c03b558) solve
  in ONLY 4.14 SECONDS (48.5K clauses)!

Here on strictly 4 Apple M3 Performance cores:
  - w0: FULL concrete r=8..18 FREE-MIDDLE, dW11=0x0c03b558, ds0_11=FREE (90s --sat)
  - w1: FULL concrete r=8..18 FREE-MIDDLE, dW11=0x0c03b558, ds0_11=0xbffe7cc1 (90s --sat)
  - w2: FULL concrete r=8..18 FREE-MIDDLE, dW11=0x0c03b9a8 (2*V2), ds0_11=FREE (90s --sat)
  - w3: Incremental Right-to-Left ladder starting from the 4.14s r=12..18 SAT core:
        +r9 -> +r9,10 -> +r9,10,11(no ds0) -> +AE_13..15 -> +AE_11..15 (full concrete!)
"""
import sys, os, time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_r39_13a_v3_connect_m1max as b13
import exp_r39_20h_b31_fast_lin_sat as h20
import exp_r39_20l_b31_2v2_FULL_SFS as l20
import exp_r39_22c_mns_gc_sat as c22
import exp_r39_22e_b31_SPARSE_BREAKTHROUGH as e22
import exp_r39_22f_b31_GOLDILOCKS_SOLVE as f22

M = b13.M
K = h20.K
S0, S1, s0, s1, CH, MJ = h20.S0, h20.S1, h20.s0, h20.s1, h20.CH, h20.MJ

def build_freemid_b31(dw11, ds0_11=None, add_r9=True, add_r10=True, add_r11=True, ae_lo=11):
    """Exact 100% concrete b=31 CNF locking ONLY [w0]'s sparse r=14..17 right boundary
    (A18..20, E19..21, verified p_tail=2^-75.095) and leaving ALL of A[13], E[13..17], A[16..17] FREE!"""
    cnf = b13.CNF()
    A0, A1, E0, E1 = {}, {}, {}, {}
    a_start = 7 if ae_lo <= 14 else 12
    e_start = 11 if (add_r10 or add_r11 or ae_lo <= 15) else 12

    for i in range(a_start, 22):
        A0[i] = cnf.vec()
        if i <= 11 or i in (14, 15, 21): A1[i] = A0[i]
        elif i == 12: A1[i] = A0[i][:31] + [-A0[i][31]]
        elif i in (18, 19, 20):
            m = f22.W0_xA[i]
            A1[i] = [cnf.var() if ((m >> b) & 1) else A0[i][b] for b in range(32)]
            c22.diff_eq(cnf, [(A0[i], A1[i])], [], f22.W0_dA[i])
        else:
            A1[i] = cnf.vec() # COMPLETELY FREE A[13], A[16], A[17]!

    for i in range(e_start, 22):
        E0[i] = cnf.vec()
        if i in (11, 18): E1[i] = E0[i]
        elif i == 12: E1[i] = E0[i][:31] + [-E0[i][31]]
        elif i in (19, 20, 21):
            m = f22.W0_xE[i]
            E1[i] = [cnf.var() if ((m >> b) & 1) else E0[i][b] for b in range(32)]
            c22.diff_eq(cnf, [(E0[i], E1[i])], [], f22.W0_dE[i])
        else:
            E1[i] = cnf.vec() # COMPLETELY FREE E[13], E[14], E[15], E[16], E[17]!

    # Concrete A-E links for idx = ae_lo..21!
    for idx in range(ae_lo, 22):
        s0_0, s0_1 = e22.fold_S0_pair(cnf, A0[idx-1], A1[idx-1], False)
        mj_0, mj_1 = e22.fold_MAJ_pair(cnf, A0[idx-1], A0[idx-2], A0[idx-3], A1[idx-1], A1[idx-2], A1[idx-3], False)
        t2_0 = cnf.add2(s0_0, mj_0)
        cnf.eq32(cnf.add2(E0[idx], t2_0), cnf.add2(A0[idx-4], A0[idx]))
        if s0_0 == s0_1 and mj_0 == mj_1 and E0[idx] == E1[idx] and A0[idx-4] == A1[idx-4] and A0[idx] == A1[idx]:
            pass
        else:
            t2_1 = t2_0 if (s0_0 == s0_1 and mj_0 == mj_1) else cnf.add2(s0_1, mj_1)
            cnf.eq32(cnf.add2(E1[idx], t2_1), cnf.add2(A1[idx-4], A1[idx]))

    if add_r9:
        c22.diff_eq(cnf, [(E0[13], E1[13])], [e22.fold_S1_pair(cnf, E0[12], E1[12], True)], h20.DW9)
    if add_r10:
        c22.diff_eq(cnf, [(E0[14], E1[14])],
                    [e22.fold_S1_pair(cnf, E0[13], E1[13], True),
                     e22.fold_CH_pair(cnf, E0[13], E0[12], E0[11], E1[13], E1[12], E1[11], True)], h20.DW10)

    # Concrete W[11, 12, 16, 17] + linear schedule specs!
    W0, W1 = {}, {}
    sp16 = h20.compute_lin_spec(h20.DW16, 0x11002000, s1, (-dw11) & M)
    sp12 = h20.compute_lin_spec(h20.DW12, 0x00205000, s0, (-dw11) & M)
    w_list = ((11,) if add_r11 else ()) + (12, 16, 17)
    for r in w_list:
        W0[r] = cnf.vec()
        if r == 11:
            W1[r] = cnf.add2(W0[r], cnf.const32(dw11))
            if ds0_11 is not None:
                cnf.eq32(cnf.s0(W1[r]), cnf.add2(cnf.s0(W0[r]), cnf.const32(ds0_11)))
        elif r == 12:
            W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x00205000, h20.DW12)
            h20.apply_lin_w(cnf, W0[r], sp12, "s0")
        elif r == 16:
            W1[r] = h20.make_xor_twin_mod(cnf, W0[r], 0x11002000, h20.DW16)
            h20.apply_lin_w(cnf, W0[r], h20.W16_s0, "s0"); h20.apply_lin_w(cnf, W0[r], sp16, "s1")
        elif r == 17:
            W1[r] = W0[r][:31] + [-W0[r][31]]
            h20.apply_lin_w(cnf, W0[r], h20.W17_s0, "s0"); h20.apply_lin_w(cnf, W0[r], h20.W17_s1, "s1")
        idx = r + 4; Kr = cnf.const32(K[r])
        s1_0, s1_1 = e22.fold_S1_pair(cnf, E0[idx-1], E1[idx-1], False)
        ch_0, ch_1 = e22.fold_CH_pair(cnf, E0[idx-1], E0[idx-2], E0[idx-3], E1[idx-1], E1[idx-2], E1[idx-3], False)
        cnf.eq32(E0[idx], cnf.add_many([A0[idx-4], E0[idx-4], s1_0, ch_0, Kr, W0[r]]))
        cnf.eq32(E1[idx], cnf.add_many([A1[idx-4], E1[idx-4], s1_1, ch_1, Kr, W1[r]]))

    for r in (13, 14, 15):
        i = r + 4
        c22.diff_eq(cnf, [(E0[i], E1[i])],
                    [(A0[i-4], A1[i-4]), (E0[i-4], E1[i-4]),
                     e22.fold_S1_pair(cnf, E0[i-1], E1[i-1], True),
                     e22.fold_CH_pair(cnf, E0[i-1], E0[i-2], E0[i-3], E1[i-1], E1[i-2], E1[i-3], True)], 0)

    c22.diff_eq(cnf, [(A0[18], A1[18]), e22.fold_S1_pair(cnf, E0[21], E1[21], True),
                      e22.fold_CH_pair(cnf, E0[21], E0[20], E0[19], E1[21], E1[20], E1[19], True)], [], 0)
    c22.diff_eq(cnf, [e22.fold_MAJ_pair(cnf, A0[21], A0[20], A0[19], A1[21], A1[20], A1[19], True)], [(A0[18], A1[18])], 0x80000000)

    return cnf, A0, A1, E0, E1, W0, W1

def run_full_worker(wid, tag, dw11, ds0_11, seed, tout):
    cnf, A0, A1, E0, E1, W0, W1 = build_freemid_b31(dw11, ds0_11, True, True, True, 11)
    print(f"  [w{wid}] {tag} built: v={cnf.nv} cl={len(cnf.cl)} (FREE-MIDDLE --sat!)", flush=True)
    rc, dt, vals = f22.run_cadical_sat(cnf, seed, tout, f"22j_w{wid}")
    st = {10: "CONCRETE_SAT!!", 20: "UNSAT"}.get(rc, f"TO({rc})")
    if rc != 10:
        return f"  [w{wid}] {tag:38s}: {st:14s} in {dt:5.2f}s (cl={len(cnf.cl)})", None
    cA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(7, 22)}
    cA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(7, 22)}
    cE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
    cE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
    cW0 = {r: l20.eval_vec(cnf, W0[r], vals) for r in W0}
    cW1 = {r: l20.eval_vec(cnf, W1[r], vals) for r in W1}
    obs_ds0 = (s0(cW1[11]) - s0(cW0[11])) & M
    ok, vmsg = l20.verify_full(cA0, cA1, cE0, cE1, dw11, obs_ds0)
    hw17 = bin(cE0[21] ^ cE1[21]).count("1")
    return (f"  [w{wid}] {tag:38s}: CONCRETE_SAT!! in {dt:5.2f}s | ok={ok}({vmsg}) hw17={hw17} W16={cW0[16]:08x} W17={cW0[17]:08x} ds0={obs_ds0:08x}",
            (tag, dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1) if ok else None)

def run_ladder_worker():
    """Core 3: Step-by-step right-to-left ladder from 4.14s SAT core up to FULL r=8..18!"""
    dw11 = 0x0c03b558
    steps = [
        ("L0: r12..18 only (4.14s base)", False, False, False, 16, 15),
        ("L1: +r9 (E13)",                 True,  False, False, 16, 20),
        ("L2: +r9,r10 (E13,E14)",         True,  True,  False, 16, 20),
        ("L3: +r9,r10,r11 (W11)",         True,  True,  True,  16, 25),
        ("L4: +r9..11 + AE13..15",        True,  True,  True,  13, 25),
        ("L5: FULL r8..18 + AE11..15",    True,  True,  True,  11, 30),
    ]
    lines = ["  [w3 LADDER] Right-to-left incremental attachment on dW11=0x0c03b558:"]
    sol_out = None
    for name, r9, r10, r11, ae_lo, tout in steps:
        cnf, A0, A1, E0, E1, W0, W1 = build_freemid_b31(dw11, None, r9, r10, r11, ae_lo)
        rc, dt, vals = f22.run_cadical_sat(cnf, 101, tout, f"lad_{ae_lo}_{int(r9)}{int(r10)}{int(r11)}")
        st = {10: "SAT!!", 20: "UNSAT"}.get(rc, f"TO({rc})")
        lines.append(f"    {name:34s}: {st:6s} in {dt:5.2f}s (v={cnf.nv} cl={len(cnf.cl)})")
        print(f"    [w3 LADDER] {name:34s}: {st:6s} in {dt:5.2f}s (cl={len(cnf.cl)})", flush=True)
        if rc == 10 and ae_lo == 11:
            cA0 = {i: l20.eval_vec(cnf, A0[i], vals) for i in range(7, 22)}
            cA1 = {i: l20.eval_vec(cnf, A1[i], vals) for i in range(7, 22)}
            cE0 = {i: l20.eval_vec(cnf, E0[i], vals) for i in range(11, 22)}
            cE1 = {i: l20.eval_vec(cnf, E1[i], vals) for i in range(11, 22)}
            cW0 = {r: l20.eval_vec(cnf, W0[r], vals) for r in W0}
            cW1 = {r: l20.eval_vec(cnf, W1[r], vals) for r in W1}
            obs_ds0 = (s0(cW1[11]) - s0(cW0[11])) & M
            ok, vmsg = l20.verify_full(cA0, cA1, cE0, cE1, dw11, obs_ds0)
            lines.append(f"      >>> VERIFY={ok}({vmsg}) W16={cW0[16]:08x} W17={cW0[17]:08x} ds0={obs_ds0:08x}")
            if ok: sol_out = (name, dw11, obs_ds0, cA0, cA1, cE0, cE1, cW0, cW1)
    return "\n".join(lines), sol_out

def main():
    print("=== [22j] 4-P-CORE FREE-MIDDLE b=31 CONCRETE BREAKTHROUGH (tout=90s) ===", flush=True)
    t0 = time.time()
    hits = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        futs = [
            ex.submit(run_full_worker, 0, "FREEMID 0c03b558 ds0=FREE",     0x0c03b558,   None,       101, 90),
            ex.submit(run_full_worker, 1, "FREEMID 0c03b558 ds0=bffe7cc1", 0x0c03b558,   0xbffe7cc1, 202, 90),
            ex.submit(run_full_worker, 2, "FREEMID 0c03b9a8 ds0=FREE",     l20.DW11_2V2, None,       303, 90),
            ex.submit(run_ladder_worker),
        ]
        for fut in futs:
            msg, sol = fut.result()
            print(msg, flush=True)
            if sol is not None: hits.append(sol)
    print(f"\n[22j] Done in {time.time()-t0:.2f}s | CONCRETE FULL-FORWARD VERIFIED b=31 HITS = {len(hits)}")
    if hits:
        outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), "b31_22j_CONCRETE_BREAKTHROUGH.txt")
        with open(outp, "w") as f:
            for k, (tag, dw11_v, ds0_v, cA0, cA1, cE0, cE1, cW0, cW1) in enumerate(hits):
                f.write(f"# CONCRETE BREAKTHROUGH b=31 HIT {k}: {tag} dW11={dw11_v:08x} ds0_11={ds0_v:08x}\n")
                f.write("A0 " + " ".join(f"{i}:{cA0[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("A1 " + " ".join(f"{i}:{cA1[i]:08x}" for i in range(7, 22)) + "\n")
                f.write("E0 " + " ".join(f"{i}:{cE0[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("E1 " + " ".join(f"{i}:{cE1[i]:08x}" for i in range(11, 22)) + "\n")
                f.write("W0 " + " ".join(f"{r}:{cW0[r]:08x}" for r in sorted(cW0)) + "\n")
                f.write("W1 " + " ".join(f"{r}:{cW1[r]:08x}" for r in sorted(cW1)) + "\n")
        print(f"SAVED {len(hits)} CONCRETE VERIFIED b=31 SFS HITS to {outp}!")

if __name__ == "__main__":
    main()
