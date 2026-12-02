#!/usr/bin/env python3
"""Track 2 (c92): F_2 linearized 39-step SHA-256 message-expansion trail search."""
import itertools

# Build exact F_2 linear map: W[0..15] (512 bits) -> W[0..38] (39 * 32 = 1248 bits)
# Each bit of W[t] is represented as a 512-bit Python int (linear combination of input bits).

def ror_vec(v, n):
    # v is list of 32 ints (bit 0 = LSB, bit 31 = MSB)
    # ror(x, n): new bit b = old bit (b + n) % 32
    return [v[(b + n) % 32] for b in range(32)]

def shr_vec(v, n):
    # shr(x, n): new bit b = old bit (b + n) if b + n < 32 else 0
    return [v[b + n] if b + n < 32 else 0 for b in range(32)]

def xor_vec(a, b):
    return [x ^ y for x, y in zip(a, b)]

def s0_vec(v):
    return xor_vec(xor_vec(ror_vec(v, 7), ror_vec(v, 18)), shr_vec(v, 3))

def s1_vec(v):
    return xor_vec(xor_vec(ror_vec(v, 17), ror_vec(v, 19)), shr_vec(v, 10))

def build_expansion_matrix(n_rounds=39):
    W = []
    for t in range(16):
        W.append([1 << (t * 32 + b) for b in range(32)])
    for t in range(16, n_rounds):
        wt = xor_vec(xor_vec(s1_vec(W[t - 2]), W[t - 7]), xor_vec(s0_vec(W[t - 15]), W[t - 16]))
        W.append(wt)
    return W

def nullspace_f2(rows, n_vars=512):
    """Gaussian elimination over F_2. rows is list of n_vars-bit ints."""
    pivots = {}  # pivot_col -> row_int
    for r in rows:
        x = r
        while x:
            p = x.bit_length() - 1
            if p in pivots:
                x ^= pivots[p]
            else:
                pivots[p] = x
                break
    # Back-substitute so each pivot row has 0 in all other pivot columns
    pcols = sorted(pivots.keys())
    for p in pcols:
        row = pivots[p]
        for q in pcols:
            if q > p and ((pivots[q] >> p) & 1):
                pivots[q] ^= row
    pivot_set = set(pcols)
    free_cols = [c for c in range(n_vars) if c not in pivot_set]
    basis = []
    for fc in free_cols:
        vec = 1 << fc
        for p, row in pivots.items():
            if (row >> fc) & 1:
                vec |= 1 << p
        basis.append(vec)
    return basis

def eval_word(W_mat, t, vec):
    val = 0
    for b in range(32):
        if ((W_mat[t][b] & vec).bit_count() & 1):
            val |= 1 << b
    return val

def eval_all(W_mat, vec):
    return [eval_word(W_mat, t, vec) for t in range(len(W_mat))]

def mask_nullspace(W_mat, zero_words):
    rows = []
    for t in zero_words:
        rows.extend(W_mat[t])
    return nullspace_f2(rows, 512)

def main():
    W_mat = build_expansion_matrix(39)

    print("=== 1. TABLE 23 ZERO-WORD MASK F_2 NULLSPACE ===")
    t23_active = [8, 9, 10, 11, 12, 16, 17, 24, 26]
    t23_zero = [t for t in range(39) if t not in t23_active]
    print(f"Active words ({len(t23_active)}): {t23_active}")
    print(f"Zero words   ({len(t23_zero)}): {t23_zero}")
    basis = mask_nullspace(W_mat, t23_zero)
    print(f"F_2 nullity = {len(basis)} -> {(1 << len(basis)) - 1} non-zero codewords")

    for mask in range(1, 1 << len(basis)):
        vec = 0
        for i, b in enumerate(basis):
            if (mask >> i) & 1:
                vec ^= b
        words = eval_all(W_mat, vec)
        hw_tot = sum(w.bit_count() for w in words)
        hw_16_38 = sum(words[t].bit_count() for t in range(16, 39))
        hw_18_26 = sum(words[t].bit_count() for t in range(18, 27))
        print(f"\nCodeword #{mask}: total_HW={hw_tot}, HW[16..38]={hw_16_38}, HW[18..26]={hw_18_26}")
        for t in range(39):
            if words[t]:
                print(f"  W[{t:2d}] = 0x{words[t]:08x} (HW={words[t].bit_count():2d})")

    print("\n=== 2. SHIFTING TABLE 23 PATTERN ===")
    # Shift active words by delta such that all stay in [0..38]
    for delta in range(-8, 13):
        act = [t + delta for t in t23_active]
        if min(act) < 0 or max(act) > 38:
            continue
        zeros = [t for t in range(39) if t not in act]
        b = mask_nullspace(W_mat, zeros)
        if b:
            best = None
            for m in range(1, 1 << min(len(b), 10)):
                v = 0
                for i in range(min(len(b), 10)):
                    if (m >> i) & 1:
                        v ^= b[i]
                ws = eval_all(W_mat, v)
                hw_tot = sum(w.bit_count() for w in ws)
                hw_late = sum(ws[t].bit_count() for t in range(16, 39))
                if best is None or (hw_late, hw_tot) < best[0]:
                    best = ((hw_late, hw_tot), ws)
            print(f"  shift={delta:+2d} active={act} nullity={len(b)} best=(HW[16..38]={best[0][0]}, tot={best[0][1]})")

    print("\n=== 3. SCANNING NEARBY 39-STEP ZERO-WORD MASKS (DENSE BLOCK + SPARSE TAIL) ===")
    # Keep prefix 0..7 zero (so claw/transplant works on steps 0..7 -> 16..23)
    # Dense block of 5 consecutive words starting at d_start in {7, 8, 9, 10}, plus 4 active words in [d_start+6..38]
    # Specifically test:
    # (A) Prefix 0..7 zero, dense block 8..12, plus 2 words in 15..20 and 2 words in 21..30 (total 9 active words, 30 zero words)
    # (B) Prefix 0..7 zero, dense block 8..13 (6 words), plus 3 words in 16..30 (total 9 active words, 30 zero words)
    # (C) Prefix 0..7 zero, dense block 8..12 (5 words), plus 3 words in 16..30 (total 8 active words, 31 zero words!)
    hits = []

    # (C) 8 active words (31 zero words)
    for t1, t2, t3 in itertools.combinations(range(15, 34), 3):
        act = [8, 9, 10, 11, 12, t1, t2, t3]
        zeros = [t for t in range(39) if t not in act]
        b = mask_nullspace(W_mat, zeros)
        if b:
            for m in range(1, 1 << min(len(b), 8)):
                v = 0
                for i in range(min(len(b), 8)):
                    if (m >> i) & 1:
                        v ^= b[i]
                ws = eval_all(W_mat, v)
                hw16 = sum(ws[t].bit_count() for t in range(16, 39))
                hw18 = sum(ws[t].bit_count() for t in range(18, 39))
                hwt = sum(w.bit_count() for w in ws)
                hits.append(("8-act", act, len(b), hw18, hw16, hwt, ws))

    print(f"Found {len(hits)} 8-active-word (31 zero words) patterns with prefix 0..7=0, dense 8..12.")
    for rec in sorted(hits, key=lambda x: (x[3], x[4], x[5]))[:10]:
        print(f"  {rec[0]} act={rec[1]} null={rec[2]} HW[18..38]={rec[3]} HW[16..38]={rec[4]} tot={rec[5]}")

    # (A) 9 active words: dense 8..12 + (t1, t2) in 15..20 + (t3, t4) in 21..30
    hits9 = []
    for t1, t2 in itertools.combinations(range(15, 21), 2):
        for t3, t4 in itertools.combinations(range(21, 31), 2):
            act = [8, 9, 10, 11, 12, t1, t2, t3, t4]
            zeros = [t for t in range(39) if t not in act]
            b = mask_nullspace(W_mat, zeros)
            if b:
                best_cw = None
                for m in range(1, 1 << min(len(b), 8)):
                    v = 0
                    for i in range(min(len(b), 8)):
                        if (m >> i) & 1:
                            v ^= b[i]
                    ws = eval_all(W_mat, v)
                    hw16 = sum(ws[t].bit_count() for t in range(16, 39))
                    hw18 = sum(ws[t].bit_count() for t in range(18, 39))
                    hwt = sum(w.bit_count() for w in ws)
                    if best_cw is None or (hw18, hw16, hwt) < best_cw[:3]:
                        best_cw = (hw18, hw16, hwt, ws)
                hits9.append((best_cw[0], best_cw[1], best_cw[2], len(b), act, best_cw[3]))

    print(f"\nFound {len(hits9)} 9-active-word patterns (dense 8..12 + 2 in 15..20 + 2 in 21..30) with nullity > 0:")
    for hw18, hw16, hwt, null, act, ws in sorted(hits9)[:15]:
        wstr = ", ".join(f"W[{t}]=0x{ws[t]:x}({ws[t].bit_count()})" for t in act if ws[t])
        print(f"  act={act} null={null} HW[18..38]={hw18:2d} HW[16..38]={hw16:2d} tot={hwt:3d} | {wstr}")

    # (D) Also check dense block 7..11 or 9..13 with 4 late words!
    print("\n=== 4. SCANNING DENSE BLOCKS 7..11 AND 9..13 (+ 4 LATE WORDS) ===")
    for d0 in (7, 9):
        dense = list(range(d0, d0 + 5))
        hits_d = []
        for t1, t2 in itertools.combinations(range(d0 + 7, d0 + 13), 2):
            for t3, t4 in itertools.combinations(range(d0 + 13, min(39, d0 + 23)), 2):
                act = dense + [t1, t2, t3, t4]
                zeros = [t for t in range(39) if t not in act]
                b = mask_nullspace(W_mat, zeros)
                if b:
                    best_cw = None
                    for m in range(1, 1 << min(len(b), 8)):
                        v = 0
                        for i in range(min(len(b), 8)):
                            if (m >> i) & 1:
                                v ^= b[i]
                        ws = eval_all(W_mat, v)
                        hw_tail = sum(ws[t].bit_count() for t in range(d0 + 10, 39))
                        hw_mid = sum(ws[t].bit_count() for t in range(d0 + 8, 39))
                        hwt = sum(w.bit_count() for w in ws)
                        if best_cw is None or (hw_tail, hw_mid, hwt) < best_cw[:3]:
                            best_cw = (hw_tail, hw_mid, hwt, ws)
                    hits_d.append((best_cw[0], best_cw[1], best_cw[2], len(b), act, best_cw[3]))
        print(f"Dense {dense[0]}..{dense[-1]}: {len(hits_d)} patterns with nullity > 0")
        for hw_tail, hw_mid, hwt, null, act, ws in sorted(hits_d)[:8]:
            wstr = ", ".join(f"W[{t}]=0x{ws[t]:x}({ws[t].bit_count()})" for t in act if ws[t])
            print(f"  act={act} null={null} HW_tail={hw_tail:2d} HW_mid={hw_mid:2d} tot={hwt:3d} | {wstr}")

if __name__ == "__main__":
    main()
