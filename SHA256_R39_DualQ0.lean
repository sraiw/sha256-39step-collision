-- Formal Lean 4 (BitVec 32, zero external dependencies beyond Lean 4 Std)
-- Target toolchain: Lean 4.12+ (uses Std.Tactic.BVDecide).
--
-- Exact certified scope:
--   1. Universal BitVec 32 algebraic rearrangements for Dual-Q0 pinning of W[16], W[17].
--   2. Universal BitVec 32 exact MAJ-CH cancellation lemma (when (a8^a7)=~e12, c6=0).
--   3. Universal BitVec 32 bit-permutation cache-line bijections (perm4_roundtrip,
--      perm5_roundtrip, perm_m1_s1_roundtrip, perm_m1_s2_roundtrip, perm_m1_c7_roundtrip,
--      perm_m2_s1_roundtrip, perm_m2_s2_roundtrip) for k=4/k=5 single-spine, Monster #1
--      Double-Perm & Centroid Nested Stage-1 ([9,19,20,21,22]+14+17), and Monster #2 S1/S2.
--   4. Concrete BitVec 32 full-forward verification of:
--        - TWO real Standard-IV two-block prefix witnesses on |T|=1,504,512 (v=0x0fd4b117 & 0x0fd4f117)
--        - PAIRED real Standard-IV Multi-E11 witnesses on Monster #1 (E12=0x95dfb2a8):
--          ONE M0 -> CV1 = compress39 IV256 M0 generating TWO distinct valid messages
--          (E11=0x38226dd0 vs E11=0xe8226d50) sharing identical (W0, W1, W2, W9, W10, W12..W15)
--          yet distinct (W3..W8, W11), BOTH matching V2's full step-17 state in BOTH branches.
--        - PAIRED real Standard-IV Multi-E11 witnesses on Monster #2 (E12=0x95dbb2a8):
--          ONE M0 -> CV1 generating TWO distinct valid messages (E11=0x38266d50 vs 0xe8266d10).
--   5. Universal BitVec 32 injectivity of s0, s1 and complete all-40-word equality
--      closure theorems for the two specified 40-step zero masks (r40_table23_all_zero,
--      r40_shift1_all_zero), contradicting any nonzero differential on those masks.
--   6. Exact 32-bit modular commutator classification (commutator_exact_bit_classification)
--      proving ONLY b in {29, 30, 31} satisfy both commutator identities, plus explicit
--      b = 31 MSB exact commutation (b31_commutator_zero, b31_second_order_commutator_zero).
--
-- Note: Lean 4.12+ is not installed on the authoring host; this file is written in
-- zero-dependency Lean 4.12+ syntax for external verification. It does NOT formalize
-- Theorem 2 (uniform-CV transfer), Corollary 1 / Proposition 1, SMC estimates,
-- empirical hardware timings, or SAT frontier completeness.

import Std.Tactic.BVDecide

namespace SHA256_R39

abbrev W32 := BitVec 32

def ror32 (x : W32) (n : Nat) : W32 :=
  (x >>> n) ||| (x <<< (32 - n))

def S0 (x : W32) : W32 := ror32 x 2 ^^^ ror32 x 13 ^^^ ror32 x 22
def S1 (x : W32) : W32 := ror32 x 6 ^^^ ror32 x 11 ^^^ ror32 x 25
def s0 (x : W32) : W32 := ror32 x 7 ^^^ ror32 x 18 ^^^ (x >>> 3)
def s1 (x : W32) : W32 := ror32 x 17 ^^^ ror32 x 19 ^^^ (x >>> 10)
def CH (e f g : W32) : W32 := (e &&& f) ^^^ ((~~~e) &&& g)
def MAJ (a b c : W32) : W32 := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
def Q0 (u : W32) : W32 := s0 u - u

/-! ### 1. Dual-Q0 Algebraic Rearrangements (Universal BitVec 32) -/

theorem dual_q0_w16_iff
    (a0 a1 k0 f1 cv6 K1 W14 w9_ref target16 : W32) :
    let W0 := a0 + k0
    let W1 := a1 - f1 - cv6 - K1
    let W9 := w9_ref - a1
    let W16 := s1 W14 + W9 + s0 W1 + W0
    (W16 = target16) ↔
      (Q0 W1 = target16 - s1 W14 - w9_ref - k0 + cv6 + K1 + f1 - a0) := by
  dsimp only [Q0]
  bv_decide

theorem dual_q0_w17_iff
    (a2 c2 W1 W15 w10_const target17 : W32) :
    let W2 := a2 + c2
    let W10 := w10_const - a2
    let W17 := s1 W15 + W10 + s0 W2 + W1
    (W17 = target17) ↔
      (Q0 W2 = target17 - s1 W15 - w10_const - c2 - W1) := by
  dsimp only [Q0]
  bv_decide

/-! ### 2. Exact 32-Bit MAJ-CH Cancellation Lemma (Universal BitVec 32) -/

theorem maj_ch_exact_cancellation
    (a8 a7 e12 e11 a2 : W32)
    (h_mask : (a8 ^^^ a7) = ~~~e12) :
    MAJ a8 a7 a2 - CH e12 e11 a2 = (a8 &&& a7) - (e12 &&& e11) := by
  dsimp only [MAJ, CH]
  bv_decide

/-! ### 3. Bit-Permuted Cache-Line Bijections (Universal BitVec 32) -/

def slot4 (g : W32) : W32 :=
  ((g >>> 14) &&& 3#32) ||| (((g >>> 21) &&& 1#32) <<< 2) ||| (((g >>> 24) &&& 1#32) <<< 3)

def blk4 (g : W32) : W32 :=
  (g &&& 0x3FFF#32) ||| (((g >>> 16) &&& 0x1F#32) <<< 14) |||
  (((g >>> 22) &&& 3#32) <<< 19) ||| ((g >>> 25) <<< 21)

def unperm4 (b s : W32) : W32 :=
  (b &&& 0x3FFF#32) ||| ((s &&& 3#32) <<< 14) ||| (((b >>> 14) &&& 0x1F#32) <<< 16) |||
  (((s >>> 2) &&& 1#32) <<< 21) ||| (((b >>> 19) &&& 3#32) <<< 22) |||
  (((s >>> 3) &&& 1#32) <<< 24) ||| ((b >>> 21) <<< 25)

def slot5 (g : W32) : W32 :=
  ((g >>> 5) &&& 1#32) ||| (((g >>> 14) &&& 3#32) <<< 1) |||
  (((g >>> 21) &&& 1#32) <<< 3) ||| (((g >>> 24) &&& 1#32) <<< 4)

def blk5 (g : W32) : W32 :=
  (g &&& 0x1F#32) ||| (((g >>> 6) &&& 0xFF#32) <<< 5) |||
  (((g >>> 16) &&& 0x1F#32) <<< 13) ||| (((g >>> 22) &&& 3#32) <<< 18) ||| ((g >>> 25) <<< 20)

def unperm5 (b s : W32) : W32 :=
  (b &&& 0x1F#32) ||| ((s &&& 1#32) <<< 5) ||| (((b >>> 5) &&& 0xFF#32) <<< 6) |||
  (((s >>> 1) &&& 3#32) <<< 14) ||| (((b >>> 13) &&& 0x1F#32) <<< 16) |||
  (((s >>> 3) &&& 1#32) <<< 21) ||| (((b >>> 18) &&& 3#32) <<< 22) |||
  (((s >>> 4) &&& 1#32) <<< 24) ||| ((b >>> 20) <<< 25)

theorem perm4_roundtrip (g : W32) : unperm4 (blk4 g) (slot4 g) = g := by
  dsimp only [unperm4, blk4, slot4]
  bv_decide

theorem perm5_roundtrip (g : W32) : unperm5 (blk5 g) (slot5 g) = g := by
  dsimp only [unperm5, blk5, slot5]
  bv_decide

-- Monster #1 Double-Perm Stage-1 ([14,17,20,22,23]) and Stage-2 ([3,29,30,31]) bijections
def slot_m1_s1 (g : W32) : W32 :=
  ((g >>> 14) &&& 1#32) ||| (((g >>> 17) &&& 1#32) <<< 1) |||
  (((g >>> 20) &&& 1#32) <<< 2) ||| (((g >>> 22) &&& 3#32) <<< 3)

def blk_m1_s1 (g : W32) : W32 :=
  (g &&& 0x3FFF#32) ||| (((g >>> 15) &&& 3#32) <<< 14) ||| (((g >>> 18) &&& 3#32) <<< 16) |||
  (((g >>> 21) &&& 1#32) <<< 18) ||| ((g >>> 24) <<< 19)

def unperm_m1_s1 (b s : W32) : W32 :=
  (b &&& 0x3FFF#32) ||| ((s &&& 1#32) <<< 14) ||| (((b >>> 14) &&& 3#32) <<< 15) |||
  (((s >>> 1) &&& 1#32) <<< 17) ||| (((b >>> 16) &&& 3#32) <<< 18) |||
  (((s >>> 2) &&& 1#32) <<< 20) ||| (((b >>> 18) &&& 1#32) <<< 21) |||
  (((s >>> 3) &&& 3#32) <<< 22) ||| ((b >>> 19) <<< 24)

def slot_m1_s2 (g : W32) : W32 :=
  ((g >>> 3) &&& 1#32) ||| ((g >>> 29) <<< 1)

def blk_m1_s2 (g : W32) : W32 :=
  (g &&& 7#32) ||| (((g >>> 4) &&& 0x01FFFFFF#32) <<< 3)

def unperm_m1_s2 (b s : W32) : W32 :=
  (b &&& 7#32) ||| ((s &&& 1#32) <<< 3) ||| (((b >>> 3) &&& 0x01FFFFFF#32) <<< 4) ||| ((s >>> 1) <<< 29)

theorem perm_m1_s1_roundtrip (g : W32) : unperm_m1_s1 (blk_m1_s1 g) (slot_m1_s1 g) = g := by
  dsimp only [unperm_m1_s1, blk_m1_s1, slot_m1_s1]
  bv_decide

theorem perm_m1_s2_roundtrip (g : W32) : unperm_m1_s2 (blk_m1_s2 g) (slot_m1_s2 g) = g := by
  dsimp only [unperm_m1_s2, blk_m1_s2, slot_m1_s2]
  bv_decide

-- Monster #1 Centroid Nested Stage-1 ([9,19,20,21,22] + 14 + 17) & Monster #2 S1/S2 bijections
def perm_m1_c7 (g : W32) : W32 :=
  let lo7 := ((g >>> 9) &&& 1#32) ||| (((g >>> 19) &&& 15#32) <<< 1) |||
             (((g >>> 14) &&& 1#32) <<< 5) ||| (((g >>> 17) &&& 1#32) <<< 6)
  let top25 := (g &&& 0x1FF#32) ||| (((g >>> 10) &&& 15#32) <<< 9) |||
               (((g >>> 15) &&& 3#32) <<< 13) ||| (((g >>> 18) &&& 1#32) <<< 15) |||
               ((g >>> 23) <<< 16)
  (top25 <<< 7) ||| lo7

def unperm_m1_c7 (idx : W32) : W32 :=
  let lo := idx &&& 0x7F#32
  let t := idx >>> 7
  (t &&& 0x1FF#32) ||| ((lo &&& 1#32) <<< 9) ||| (((t >>> 9) &&& 15#32) <<< 10) |||
  (((lo >>> 5) &&& 1#32) <<< 14) ||| (((t >>> 13) &&& 3#32) <<< 15) |||
  (((lo >>> 6) &&& 1#32) <<< 17) ||| (((t >>> 15) &&& 1#32) <<< 18) |||
  (((lo >>> 1) &&& 15#32) <<< 19) ||| ((t >>> 16) <<< 23)

theorem perm_m1_c7_roundtrip (g : W32) : unperm_m1_c7 (perm_m1_c7 g) = g := by
  dsimp only [unperm_m1_c7, perm_m1_c7]
  bv_decide

def perm_m2_s1 (g : W32) : W32 :=
  let lo7 := ((g >>> 5) &&& 1#32) ||| (((g >>> 9) &&& 1#32) <<< 1) |||
             (((g >>> 14) &&& 1#32) <<< 2) ||| (((g >>> 22) &&& 3#32) <<< 3) |||
             (((g >>> 17) &&& 3#32) <<< 5)
  let top25 := (g &&& 0x1F#32) ||| (((g >>> 6) &&& 7#32) <<< 5) |||
               (((g >>> 10) &&& 15#32) <<< 8) ||| (((g >>> 15) &&& 3#32) <<< 12) |||
               (((g >>> 19) &&& 7#32) <<< 14) ||| ((g >>> 24) <<< 17)
  (top25 <<< 7) ||| lo7

def unperm_m2_s1 (idx : W32) : W32 :=
  let lo := idx &&& 0x7F#32
  let t := idx >>> 7
  (t &&& 0x1F#32) ||| ((lo &&& 1#32) <<< 5) ||| (((t >>> 5) &&& 7#32) <<< 6) |||
  (((lo >>> 1) &&& 1#32) <<< 9) ||| (((t >>> 8) &&& 15#32) <<< 10) |||
  (((lo >>> 2) &&& 1#32) <<< 14) ||| (((t >>> 12) &&& 3#32) <<< 15) |||
  (((lo >>> 5) &&& 3#32) <<< 17) ||| (((t >>> 14) &&& 7#32) <<< 19) |||
  (((lo >>> 3) &&& 3#32) <<< 22) ||| ((t >>> 17) <<< 24)

def slot_m2_s2 (g : W32) : W32 :=
  ((g >>> 18) &&& 1#32) ||| ((g >>> 29) <<< 1)

def blk_m2_s2 (g : W32) : W32 :=
  (g &&& 0x3FFFF#32) ||| (((g >>> 19) &&& 0x3FF#32) <<< 18)

def unperm_m2_s2 (b s : W32) : W32 :=
  (b &&& 0x3FFFF#32) ||| ((s &&& 1#32) <<< 18) ||| (((b >>> 18) &&& 0x3FF#32) <<< 19) ||| ((s >>> 1) <<< 29)

theorem perm_m2_s1_roundtrip (g : W32) : unperm_m2_s1 (perm_m2_s1 g) = g := by
  dsimp only [unperm_m2_s1, perm_m2_s1]
  bv_decide

theorem perm_m2_s2_roundtrip (g : W32) : unperm_m2_s2 (blk_m2_s2 g) (slot_m2_s2 g) = g := by
  dsimp only [unperm_m2_s2, blk_m2_s2, slot_m2_s2]
  bv_decide

-- Optimal [19,22,9,20,21]+14+17 Monster #1 Stage-1 bijection (-25% active NEON4 chunks: 3.75/5.62/9.00)
def perm_m1_c7_opt (g : W32) : W32 :=
  let lo7 := ((g >>> 19) &&& 1#32) ||| (((g >>> 22) &&& 1#32) <<< 1) |||
             (((g >>> 9) &&& 1#32) <<< 2) ||| (((g >>> 20) &&& 3#32) <<< 3) |||
             (((g >>> 14) &&& 1#32) <<< 5) ||| (((g >>> 17) &&& 1#32) <<< 6)
  let top25 := (g &&& 0x1FF#32) ||| (((g >>> 10) &&& 15#32) <<< 9) |||
               (((g >>> 15) &&& 3#32) <<< 13) ||| (((g >>> 18) &&& 1#32) <<< 15) |||
               ((g >>> 23) <<< 16)
  (top25 <<< 7) ||| lo7

def unperm_m1_c7_opt (idx : W32) : W32 :=
  let lo := idx &&& 0x7F#32
  let t := idx >>> 7
  (t &&& 0x1FF#32) ||| (((lo >>> 2) &&& 1#32) <<< 9) ||| (((t >>> 9) &&& 15#32) <<< 10) |||
  (((lo >>> 5) &&& 1#32) <<< 14) ||| (((t >>> 13) &&& 3#32) <<< 15) |||
  (((lo >>> 6) &&& 1#32) <<< 17) ||| (((t >>> 15) &&& 1#32) <<< 18) |||
  ((lo &&& 1#32) <<< 19) ||| (((lo >>> 3) &&& 3#32) <<< 20) |||
  (((lo >>> 1) &&& 1#32) <<< 22) ||| ((t >>> 16) <<< 23)

theorem perm_m1_c7_opt_roundtrip (g : W32) : unperm_m1_c7_opt (perm_m1_c7_opt g) = g := by
  dsimp only [unperm_m1_c7_opt, perm_m1_c7_opt]
  bv_decide

-- Monster #2 5-bit Stage-2 Compact30 bijection ([3,18,29,30,31])
def perm_m2_s2_c30 (g : W32) : W32 :=
  let lo5 := ((g >>> 3) &&& 1#32) ||| (((g >>> 18) &&& 1#32) <<< 1) ||| ((g >>> 29) <<< 2)
  let top27 := (g &&& 7#32) ||| (((g >>> 4) &&& 0x3FFF#32) <<< 3) ||| (((g >>> 19) &&& 0x3FF#32) <<< 17)
  (top27 <<< 5) ||| lo5

def unperm_m2_s2_c30 (idx : W32) : W32 :=
  let lo := idx &&& 31#32
  let t := idx >>> 5
  (t &&& 7#32) ||| ((lo &&& 1#32) <<< 3) ||| (((t >>> 3) &&& 0x3FFF#32) <<< 4) |||
  (((lo >>> 1) &&& 1#32) <<< 18) ||| (((t >>> 17) &&& 0x3FF#32) <<< 19) ||| ((lo >>> 2) <<< 29)

theorem perm_m2_s2_c30_roundtrip (g : W32) : unperm_m2_s2_c30 (perm_m2_s2_c30 g) = g := by
  dsimp only [unperm_m2_s2_c30, perm_m2_s2_c30]
  bv_decide

/-! ### 4. Concrete Standard-IV Two-Block Full-Forward Verification (|T|=1,504,512 Champion) -/

def IV256 : Array W32 := #[
  0x6A09E667#32, 0xBB67AE85#32, 0x3C6EF372#32, 0xA54FF53A#32,
  0x510E527F#32, 0x9B05688C#32, 0x1F83D9AB#32, 0x5BE0CD19#32
]

def K39 : Array W32 := #[
  0x428A2F98#32, 0x71374491#32, 0xB5C0FBCF#32, 0xE9B5DBA5#32,
  0x3956C25B#32, 0x59F111F1#32, 0x923F82A4#32, 0xAB1C5ED5#32,
  0xD807AA98#32, 0x12835B01#32, 0x243185BE#32, 0x550C7DC3#32,
  0x72BE5D74#32, 0x80DEB1FE#32, 0x9BDC06A7#32, 0xC19BF174#32,
  0xE49B69C1#32, 0xEFBE4786#32, 0x0FC19DC6#32, 0x240CA1CC#32,
  0x2DE92C6F#32, 0x4A7484AA#32, 0x5CB0A9DC#32, 0x76F988DA#32,
  0x983E5152#32, 0xA831C66D#32, 0xB00327C8#32, 0xBF597FC7#32,
  0xC6E00BF3#32, 0xD5A79147#32, 0x06CA6351#32, 0x14292967#32,
  0x27B70A85#32, 0x2E1B2138#32, 0x4D2C6DFC#32, 0x53380D13#32,
  0x650A7354#32, 0x766A0ABB#32, 0x81C2C92E#32
]

def expandN (w16 : Array W32) (nr : Nat) : Array W32 :=
  (List.range (nr - 16)).foldl (fun W idx =>
    let r := idx + 16
    W.push (s1 W[r - 2]! + W[r - 7]! + s0 W[r - 15]! + W[r - 16]!)
  ) w16

def traceN (cv w16 : Array W32) (nr : Nat) : (Array W32 × Array W32 × Array W32) :=
  let W := expandN w16 nr
  let A0 : Array W32 := #[cv[3]!, cv[2]!, cv[1]!, cv[0]!]
  let E0 : Array W32 := #[cv[7]!, cv[6]!, cv[5]!, cv[4]!]
  let (A, E) := (List.range nr).foldl (fun (acc : Array W32 × Array W32) r =>
    let A := acc.1
    let E := acc.2
    let t1 := E[r]! + S1 E[r+3]! + CH E[r+3]! E[r+2]! E[r+1]! + K39[r]! + W[r]!
    let t2 := S0 A[r+3]! + MAJ A[r+3]! A[r+2]! A[r+1]!
    (A.push (t1 + t2), E.push (A[r]! + t1))
  ) (A0, E0)
  (A, E, W)

def compress39 (cv w16 : Array W32) : Array W32 :=
  let (A, E, _) := traceN cv w16 39
  let out : Array W32 := #[A[42]!, A[41]!, A[40]!, A[39]!, E[42]!, E[41]!, E[40]!, E[39]!]
  Array.ofFn (fun i : Fin 8 => cv[i.val]! + out[i.val]!)

def D8  : W32 := 0x40000000#32
def T8  : W32 := 0x087FF000#32
def D9  : W32 := 0xF7801000#32
def T9  : W32 := 0x03010000#32
def D10 : W32 := 0xC0000000#32
def T10 : W32 := 0x087FF000#32
def D11 : W32 := 0x0601DCD4#32
def D12 : W32 := 0xFFEFE800#32

def TARGET_W16 : W32 := 0xBCA1C321#32
def TARGET_W17 : W32 := 0x71E9BA98#32

def CV_v2 : Array W32 := #[
  0xaa79ff87#32, 0x65c5bb49#32, 0xd0a84bfd#32, 0x90ccc398#32,
  0xfac64fb6#32, 0x4ff7998a#32, 0xb1af5ec5#32, 0xaa1ed4d5#32
]
def MX_v2 : Array W32 := #[
  0x8334d670#32, 0x3813877e#32, 0xf19d46d5#32, 0x77556fc4#32,
  0x902f98c7#32, 0x0500282c#32, 0xa4235533#32, 0x9100e365#32,
  0xa76f5fe2#32, 0x5eb3226d#32, 0xdd603088#32, 0x00a467b3#32,
  0xa95af91e#32, 0xb06304ad#32, 0x43660038#32, 0xd80d950f#32
]
def DL : Array W32 := #[
  0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32,
  D8, D9, D10, D11, D12, 0#32, 0#32, 0#32
]
def addArr (x y : Array W32) : Array W32 :=
  Array.ofFn (fun i : Fin 16 => x[i.val]! + y[i.val]!)

-- Witness 1: Standard-IV two-block prefix hit in primary class v = 0x0fd4b117
def M0_hit1 : Array W32 := #[
  0x20261130#32, 0x00000138#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32,
  0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32
]
def CV1_hit1 : Array W32 := #[
  0x78b45459#32, 0x2de36f2c#32, 0x19c2670e#32, 0xc089c2ee#32,
  0xc707b3bb#32, 0x21e2d900#32, 0x075f917c#32, 0x6cf57f9e#32
]
def M1_hit1 : Array W32 := #[
  0xcbf323f7#32, 0xb7ec0c82#32, 0xbd124546#32, 0x4191d8bd#32,
  0x7b8d4e49#32, 0x5c5c0b9d#32, 0x37f4731e#32, 0x5d49ebbf#32,
  0x29709439#32, 0x0bda0a61#32, 0x4259d646#32, 0x10a067fb#32,
  0x5b69a01f#32, 0x306524bd#32, 0xc3662028#32, 0xd80db51f#32
]

-- Witness 2: Standard-IV two-block prefix hit in secondary same-cache-line class v = 0x0fd4f117
def M0_hit2 : Array W32 := #[
  0x20261131#32, 0x00000330#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32,
  0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32
]
def CV1_hit2 : Array W32 := #[
  0x44d02363#32, 0xffebb01c#32, 0xb58b24fa#32, 0x93687feb#32,
  0xe87875eb#32, 0x4bc3875c#32, 0x18569d6c#32, 0xbd97bef2#32
]
def M1_hit2 : Array W32 := #[
  0xf84c73a6#32, 0xb4d72547#32, 0x3dcf6368#32, 0x25fa9b19#32,
  0xffce95e5#32, 0x26b963e3#32, 0xdfd9465b#32, 0x8563d54b#32,
  0x995c6ca4#32, 0x9f91074d#32, 0x41e0030f#32, 0x10a067fb#32,
  0x5b69a01f#32, 0x306524bd#32, 0xc3662028#32, 0xd80db51f#32
]

def prefixWitnessValid (M0 CV1 M1 : Array W32) : Bool :=
  let (Av0, Ev0, Wv0) := traceN CV_v2 MX_v2 18
  let (Av1, Ev1, Wv1) := traceN CV_v2 (addArr MX_v2 DL) 18
  let (Ah0, Eh0, Wh0) := traceN CV1 M1 18
  let (Ah1, Eh1, Wh1) := traceN CV1 (addArr M1 DL) 18
  (compress39 IV256 M0 == CV1) &&
  (Wh0[16]! == TARGET_W16) &&
  (Wh0[17]! == TARGET_W17) &&
  (s0 (Wh0[8]! + D8) - s0 Wh0[8]! == T8) &&
  (s0 (Wh0[9]! + D9) - s0 Wh0[9]! == T9) &&
  (s0 (Wh0[10]! + D10) - s0 Wh0[10]! == T10) &&
  (s0 Wh1[11]! - s0 Wh0[11]! == s0 Wv1[11]! - s0 Wv0[11]!) &&
  (s0 Wh1[12]! - s0 Wh0[12]! == s0 Wv1[12]! - s0 Wv0[12]!) &&
  (Ah0.extract 14 22 == Av0.extract 14 22) &&
  (Ah1.extract 14 22 == Av1.extract 14 22) &&
  (Eh0.extract 16 22 == Ev0.extract 16 22) &&
  (Eh1.extract 16 22 == Ev1.extract 16 22)

/-- Full-forward two-block Standard-IV certificate for Witness 1 (v = 0x0fd4b117). -/
theorem std_iv_witness_primary_valid :
    prefixWitnessValid M0_hit1 CV1_hit1 M1_hit1 = true := by
  decide

/-- Full-forward two-block Standard-IV certificate for Witness 2 (same-line v = 0x0fd4f117). -/
theorem std_iv_witness_secondary_valid :
    prefixWitnessValid M0_hit2 CV1_hit2 M1_hit2 = true := by
  decide

-- Paired Standard-IV Multi-E11 Witnesses on Monster #1 (E12 = 0x95dfb2a8, g10 = 0xa57acc2b):
-- ONE M0_m1 -> CV1_m1 generates TWO distinct valid messages sharing identical (W0..W2, W9..W10, W12..W15)
def M0_m1 : Array W32 := #[
  0x20261201#32, 0x00000228#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32,
  0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32
]
def CV1_m1 : Array W32 := #[
  0xd0245d82#32, 0x153538cb#32, 0x1a886595#32, 0x8634cc1d#32,
  0x7c205fe4#32, 0x06100854#32, 0xe4635f92#32, 0x07c0f0ac#32
]
def M1_m1_a : Array W32 := #[
  0xb792c1d0#32, 0x8aab6504#32, 0x34eed201#32, 0xefacf666#32,
  0xf18be5c2#32, 0x1b6cd123#32, 0x6f1d7919#32, 0x4e4504f2#32,
  0x02d38430#32, 0x6fec483a#32, 0xcaaff64b#32, 0x00e0673b#32,
  0x5769201f#32, 0x306524bd#32, 0xc3662028#32, 0xd80db51f#32
]
def M1_m1_b : Array W32 := #[
  0xb792c1d0#32, 0x8aab6504#32, 0x34eed201#32, 0x9facf5e6#32,
  0x90e5a92c#32, 0x5f6ac39e#32, 0x4fe6b863#32, 0x5d0ac4e8#32,
  0x9619436a#32, 0x6fec483a#32, 0xcaaff64b#32, 0x50e067bb#32,
  0x5769201f#32, 0x306524bd#32, 0xc3662028#32, 0xd80db51f#32
]

/-- Full-forward paired Standard-IV Multi-E11 certificate: one (M0, CV1, W0, W1, W2, W9, W10)
    produces two distinct valid full-forward V2-matching prefix hits (E11=0x38226dd0 & 0xe8226d50). -/
theorem std_iv_multi_e11_pair_valid :
    (prefixWitnessValid M0_m1 CV1_m1 M1_m1_a &&
     prefixWitnessValid M0_m1 CV1_m1 M1_m1_b &&
     (M1_m1_a.extract 0 3 == M1_m1_b.extract 0 3) &&
     (M1_m1_a.extract 9 11 == M1_m1_b.extract 9 11) &&
     (M1_m1_a[11]! != M1_m1_b[11]!)) = true := by
  decide

-- Paired Standard-IV Multi-E11 Witnesses on Monster #2 (E12 = 0x95dbb2a8, g10 = 0xa57acc2b, v = 0x27f7f117):
def M0_m2 : Array W32 := #[
  0x20261220#32, 0x000001e2#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32,
  0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32
]
def CV1_m2 : Array W32 := #[
  0xa62d94e5#32, 0x128d251b#32, 0xc3d341ff#32, 0x7da194da#32,
  0x7dbd0b76#32, 0x9bbe797c#32, 0xdc757fe0#32, 0x91a69ce9#32
]
def M1_m2_a : Array W32 := #[
  0xdb60b59b#32, 0xc8a3a721#32, 0x44e0cf67#32, 0xf426e94a#32,
  0x1b8b5982#32, 0x2c01dc0c#32, 0x1b10dbb6#32, 0x964e6a07#32,
  0xae3b1f7b#32, 0x59d22bad#32, 0x475ff5c3#32, 0x00e067bb#32,
  0x576d201f#32, 0x306524bd#32, 0xc3662028#32, 0xd80db51f#32
]
def M1_m2_b : Array W32 := #[
  0xdb60b59b#32, 0xc8a3a721#32, 0x44e0cf67#32, 0xa426e90a#32,
  0x06c2bafd#32, 0xc1872541#32, 0xbdc75ebe#32, 0xd718ea3f#32,
  0xa381c122#32, 0x59d22bad#32, 0x475ff5c3#32, 0x50e067fb#32,
  0x576d201f#32, 0x306524bd#32, 0xc3662028#32, 0xd80db51f#32
]

/-- Full-forward paired Standard-IV Multi-E11 certificate for Monster #2 (E12=0x95dbb2a8,
    E11=0x38266d50 & 0xe8266d10). -/
theorem std_iv_monster2_pair_valid :
    (prefixWitnessValid M0_m2 CV1_m2 M1_m2_a &&
     prefixWitnessValid M0_m2 CV1_m2 M1_m2_b &&
     (M1_m2_a.extract 0 3 == M1_m2_b.extract 0 3) &&
     (M1_m2_a.extract 9 11 == M1_m2_b.extract 9 11) &&
     (M1_m2_a[11]! != M1_m2_b[11]!)) = true := by
  decide

/-! ### 5. Complete 40-Step Nonlinear (mod 2^32) Bijectivity-Closure Theorems -/

theorem s0_injective (x y : W32) (h : s0 x = s0 y) : x = y := by
  dsimp only [s0, ror32] at h
  bv_decide

theorem s1_injective (x y : W32) (h : s1 x = s1 y) : x = y := by
  dsimp only [s1, ror32] at h
  bv_decide

def ValidSched40 (W : Nat → W32) : Prop :=
  ∀ r, 16 ≤ r → r < 40 → W r = s1 (W (r - 2)) + W (r - 7) + s0 (W (r - 15)) + W (r - 16)

theorem force_rm16 {W W' : Nat → W32} (hW : ValidSched40 W) (hW' : ValidSched40 W')
    (r : Nat) (h1 : 16 ≤ r) (h2 : r < 40)
    (he : W r = W' r) (hd : W (r - 2) = W' (r - 2))
    (hc : W (r - 7) = W' (r - 7)) (hb : W (r - 15) = W' (r - 15)) :
    W (r - 16) = W' (r - 16) := by
  have h0 := hW r h1 h2; have h0' := hW' r h1 h2
  rw [he, hd, hc, hb] at h0
  have : s1 (W' (r - 2)) + W' (r - 7) + s0 (W' (r - 15)) + W (r - 16) =
         s1 (W' (r - 2)) + W' (r - 7) + s0 (W' (r - 15)) + W' (r - 16) := h0.symm.trans h0'
  bv_decide

theorem force_rm15 {W W' : Nat → W32} (hW : ValidSched40 W) (hW' : ValidSched40 W')
    (r : Nat) (h1 : 16 ≤ r) (h2 : r < 40)
    (he : W r = W' r) (hd : W (r - 2) = W' (r - 2))
    (hc : W (r - 7) = W' (r - 7)) (ha : W (r - 16) = W' (r - 16)) :
    W (r - 15) = W' (r - 15) := by
  have h0 := hW r h1 h2; have h0' := hW' r h1 h2
  rw [he, hd, hc, ha] at h0
  have hs0 : s0 (W (r - 15)) = s0 (W' (r - 15)) := by
    have : s1 (W' (r - 2)) + W' (r - 7) + s0 (W (r - 15)) + W' (r - 16) =
           s1 (W' (r - 2)) + W' (r - 7) + s0 (W' (r - 15)) + W' (r - 16) := h0.symm.trans h0'
    bv_decide
  exact s0_injective _ _ hs0

theorem force_rm7 {W W' : Nat → W32} (hW : ValidSched40 W) (hW' : ValidSched40 W')
    (r : Nat) (h1 : 16 ≤ r) (h2 : r < 40)
    (he : W r = W' r) (hd : W (r - 2) = W' (r - 2))
    (hb : W (r - 15) = W' (r - 15)) (ha : W (r - 16) = W' (r - 16)) :
    W (r - 7) = W' (r - 7) := by
  have h0 := hW r h1 h2; have h0' := hW' r h1 h2
  rw [he, hd, hb, ha] at h0
  have : s1 (W' (r - 2)) + W (r - 7) + s0 (W' (r - 15)) + W' (r - 16) =
         s1 (W' (r - 2)) + W' (r - 7) + s0 (W' (r - 15)) + W' (r - 16) := h0.symm.trans h0'
  bv_decide

theorem force_rm2 {W W' : Nat → W32} (hW : ValidSched40 W) (hW' : ValidSched40 W')
    (r : Nat) (h1 : 16 ≤ r) (h2 : r < 40)
    (he : W r = W' r) (hc : W (r - 7) = W' (r - 7))
    (hb : W (r - 15) = W' (r - 15)) (ha : W (r - 16) = W' (r - 16)) :
    W (r - 2) = W' (r - 2) := by
  have h0 := hW r h1 h2; have h0' := hW' r h1 h2
  rw [he, hc, hb, ha] at h0
  have hs1 : s1 (W (r - 2)) = s1 (W' (r - 2)) := by
    have : s1 (W (r - 2)) + W' (r - 7) + s0 (W' (r - 15)) + W' (r - 16) =
           s1 (W' (r - 2)) + W' (r - 7) + s0 (W' (r - 15)) + W' (r - 16) := h0.symm.trans h0'
    bv_decide
  exact s1_injective _ _ hs1

/-- Complete all-40-word closure for Table 23 + (W[39]=W'[39]):
    forces W r = W' r for ALL r < 40 (contradicting any nonzero differential). -/
theorem r40_table23_all_zero
    (W W' : Nat → W32) (hW : ValidSched40 W) (hW' : ValidSched40 W')
    (hz : ∀ r, r ∈ ([0,1,2,3,4,5,6,7,13,14,15,18,19,20,21,22,23,25,27,28,29,30,31,32,33,34,35,36,37,38,39] : List Nat) → W r = W' r) :
    ∀ r, r < 40 → W r = W' r := by
  have e24 : W 24 = W' 24 := force_rm15 hW hW' 39 (by omega) (by omega) (hz 39 (by decide)) (hz 37 (by decide)) (hz 32 (by decide)) (hz 23 (by decide))
  have e16 : W 16 = W' 16 := force_rm15 hW hW' 31 (by omega) (by omega) (hz 31 (by decide)) (hz 29 (by decide)) e24 (hz 15 (by decide))
  have e17 : W 17 = W' 17 := force_rm15 hW hW' 32 (by omega) (by omega) (hz 32 (by decide)) (hz 30 (by decide)) (hz 25 (by decide)) e16
  have e26 : W 26 = W' 26 := force_rm7  hW hW' 33 (by omega) (by omega) (hz 33 (by decide)) (hz 31 (by decide)) (hz 18 (by decide)) e17
  have e9  : W 9  = W' 9  := force_rm7  hW hW' 16 (by omega) (by omega) e16 (hz 14 (by decide)) (hz 1 (by decide)) (hz 0 (by decide))
  have e10 : W 10 = W' 10 := force_rm7  hW hW' 17 (by omega) (by omega) e17 (hz 15 (by decide)) (hz 2 (by decide)) (hz 1 (by decide))
  have e11 : W 11 = W' 11 := force_rm7  hW hW' 18 (by omega) (by omega) (hz 18 (by decide)) e16 (hz 3 (by decide)) (hz 2 (by decide))
  have e12 : W 12 = W' 12 := force_rm7  hW hW' 19 (by omega) (by omega) (hz 19 (by decide)) e17 (hz 4 (by decide)) (hz 3 (by decide))
  have e8  : W 8  = W' 8  := force_rm15 hW hW' 23 (by omega) (by omega) (hz 23 (by decide)) (hz 21 (by decide)) e16 (hz 7 (by decide))
  intro r hr
  match r with
  | 8 => exact e8
  | 9 => exact e9
  | 10 => exact e10
  | 11 => exact e11
  | 12 => exact e12
  | 16 => exact e16
  | 17 => exact e17
  | 24 => exact e24
  | 26 => exact e26
  | r => exact hz r (by omega)

/-- Complete all-40-word closure for Table 23 shifted +1:
    forces W r = W' r for ALL r < 40 (contradicting any nonzero differential). -/
theorem r40_shift1_all_zero
    (W W' : Nat → W32) (hW : ValidSched40 W) (hW' : ValidSched40 W')
    (hz : ∀ r, r ∈ ([0,1,2,3,4,5,6,7,8,14,15,16,19,20,21,22,23,24,26,28,29,30,31,32,33,34,35,36,37,38,39] : List Nat) → W r = W' r) :
    ∀ r, r < 40 → W r = W' r := by
  have e9  : W 9  = W' 9  := force_rm7  hW hW' 16 (by omega) (by omega) (hz 16 (by decide)) (hz 14 (by decide)) (hz 1 (by decide)) (hz 0 (by decide))
  have e17 : W 17 = W' 17 := force_rm7  hW hW' 24 (by omega) (by omega) (hz 24 (by decide)) (hz 22 (by decide)) e9 (hz 8 (by decide))
  have e25 : W 25 = W' 25 := force_rm7  hW hW' 32 (by omega) (by omega) (hz 32 (by decide)) (hz 30 (by decide)) e17 (hz 16 (by decide))
  have e18 : W 18 = W' 18 := force_rm15 hW hW' 33 (by omega) (by omega) (hz 33 (by decide)) (hz 31 (by decide)) (hz 26 (by decide)) e17
  have e27 : W 27 = W' 27 := force_rm7  hW hW' 34 (by omega) (by omega) (hz 34 (by decide)) (hz 32 (by decide)) (hz 19 (by decide)) e18
  have e10 : W 10 = W' 10 := force_rm7  hW hW' 17 (by omega) (by omega) e17 (hz 15 (by decide)) (hz 2 (by decide)) (hz 1 (by decide))
  have e11 : W 11 = W' 11 := force_rm7  hW hW' 18 (by omega) (by omega) e18 (hz 16 (by decide)) (hz 3 (by decide)) (hz 2 (by decide))
  have e12 : W 12 = W' 12 := force_rm7  hW hW' 19 (by omega) (by omega) (hz 19 (by decide)) e17 (hz 4 (by decide)) (hz 3 (by decide))
  have e13 : W 13 = W' 13 := force_rm7  hW hW' 20 (by omega) (by omega) (hz 20 (by decide)) e18 (hz 5 (by decide)) (hz 4 (by decide))
  intro r hr
  match r with
  | 9 => exact e9
  | 10 => exact e10
  | 11 => exact e11
  | 12 => exact e12
  | 13 => exact e13
  | 17 => exact e17
  | 18 => exact e18
  | 25 => exact e25
  | 27 => exact e27
  | r => exact hz r (by omega)

/-! ### 6. Exact 32-Bit Modular Commutator Classification (b ∈ {29, 30, 31} & b = 31 MSB) -/

/-- Across all 32 single-bit positions b ∈ {0,...,31}, the first-order and second-order
    commutator equations required for 9-active-word 39-step cancellation hold IF AND ONLY IF
    b ∈ {29, 30, 31}. -/
theorem commutator_exact_bit_classification :
    (List.range 32).filter (fun b =>
      let x : W32 := 1#32 <<< b
      (s1 (s0 x) == s0 (s1 x)) &&
      ((s1 (s0 (s0 x)) ^^^ s0 (s1 (s0 x))) == (if b < 31 then 1#32 <<< (b + 1) else 0#32)))
    = [29, 30, 31] := by
  decide

theorem b31_commutator_zero :
    s1 (s0 0x80000000#32) = s0 (s1 0x80000000#32) := by
  decide

theorem b31_second_order_commutator_zero :
    s1 (s0 (s0 0x80000000#32)) = s0 (s1 (s0 0x80000000#32)) := by
  decide

end SHA256_R39
