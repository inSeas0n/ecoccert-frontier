/-
  EcocCert.Spec.VectorSchema — 128 Balanced Golden Parity Vectors (64 Accept + 64 Reject,
  16 per Invariant EC01-EC08) with `ConstellationCore.WireJson` Serialization &
  `ConstellationCore.BugCert.ParityRow` Machine-Checked Self-Parity.
  Strictly Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, 0 sorry).
-/
import Vendor.ConstellationCoreSingle
import EcocCert.Spec.IntervalMargin
import EcocCert.Spec.HardDecoding
import EcocCert.Spec.SoftDecoding
import EcocCert.Spec.CodeMatrix

namespace EcocCert.Spec.VectorSchema

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.RatInterval
open ConstellationCore.WireJson
open ConstellationCore.BugCert
open EcocCert.Spec.IntervalMargin
open EcocCert.Spec.HardDecoding
open EcocCert.Spec.SoftDecoding
open EcocCert.Spec.CodeMatrix

/-- Raw rational pair `(num, den)` for JSON wire parity (converted via zero-axiom `RatQ.mkNorm`). -/
structure RawRat where
  num : Int
  den : Nat
deriving DecidableEq, Repr

/-- Raw interval `([loNum/loDen], [hiNum/hiDen])` for JSON wire parity. -/
structure RawIv where
  lo : RawRat
  hi : RawRat
deriving DecidableEq, Repr

def rawToRatQ (r : RawRat) : RatQ :=
  mkRat r.num r.den

def rawRatValid (r : RawRat) : Bool :=
  decide (0 < r.den)

def parseRawIvs : List RawIv → Option (List QInterval)
  | [] => some []
  | r :: rs =>
    if rawRatValid r.lo && rawRatValid r.hi then
      match mkIntervalOpt (rawToRatQ r.lo) (rawToRatQ r.hi) with
      | none => none
      | some iv =>
        match parseRawIvs rs with
        | none => none
        | some rest => some (iv :: rest)
    else none

/-- Tagged golden-vector payload across all 8 decidable invariants `EC01`-`EC08`. -/
inductive GoldenCase where
  | ec01 (aLo aHi aX bLo bHi bX pad : RawRat)
  | ec02 (dMin t dHy : Nat)
  | ec03 (dMin : Nat) (eps : RawRat) (radii : List RawRat)
  | ec04 (ivs : List RawIv)
  | ec05 (dMin : Nat) (ivs : List RawIv)
  | ec06 (dOnehot dEcoc : Nat)
  | ec07 (sFp epsFp epsPad : RawRat)
  | ec08 (lenL dMin : Nat) (mat : List (List Int))
deriving DecidableEq, Repr

/-- Canonical Golden Vector entry emitted to `artifacts/golden_vectors.json`. -/
structure GoldenVector where
  rowId : Nat
  id : String
  label : String
  invariant : String
  expected : Bool
  payload : GoldenCase
deriving DecidableEq, Repr

/-- Exact Lean reference evaluator for any `GoldenCase`. -/
def evalCase : GoldenCase → Bool
  | .ec01 aLo aHi aX bLo bHi bX pad =>
    rawRatValid aLo && rawRatValid aHi && rawRatValid aX &&
    rawRatValid bLo && rawRatValid bHi && rawRatValid bX && rawRatValid pad &&
    ec01CheckOps (rawToRatQ aLo) (rawToRatQ aHi) (rawToRatQ aX)
                 (rawToRatQ bLo) (rawToRatQ bHi) (rawToRatQ bX) (rawToRatQ pad)
  | .ec02 dMin t dHy =>
    ec02CheckHardCert dMin t dHy
  | .ec03 dMin eps radii =>
    rawRatValid eps &&
    ConstellationCore.CertComb.checkAll rawRatValid radii &&
    ec03CheckOrderStatRadius dMin (rawToRatQ eps) (radii.map rawToRatQ)
  | .ec04 rawIvs =>
    match parseRawIvs rawIvs with
    | none => false
    | some ivs => ec04CheckSoftCert ivs
  | .ec05 dMin rawIvs =>
    match parseRawIvs rawIvs with
    | none => false
    | some ivs => ec05CheckSoftOverHard dMin ivs
  | .ec06 dOnehot dEcoc =>
    ec06CheckOneHotGen dOnehot dEcoc
  | .ec07 sFp epsFp epsPad =>
    rawRatValid sFp && rawRatValid epsFp && rawRatValid epsPad &&
    ec07CheckFpGate (rawToRatQ sFp) (rawToRatQ epsFp) (rawToRatQ epsPad)
  | .ec08 lenL dMin mat =>
    ec08CheckCodeMatrix lenL dMin mat

/-- Project a `GoldenVector` into a `ConstellationCore.BugCert.ParityRow`. -/
def toParityRow (v : GoldenVector) : ParityRow :=
  ⟨v.rowId, evalCase v.payload, v.expected⟩

def toParityRows (vs : List GoldenVector) : List ParityRow :=
  vs.map toParityRow

/-- Count vectors with a given expected Boolean verdict. -/
def countExpected (target : Bool) : List GoldenVector → Nat
  | [] => 0
  | v :: vs => (if v.expected == target then 1 else 0) + countExpected target vs

/-! ### Concise Constructors for Exact Rational & Interval Test Fixtures -/
private def rq (n : Int) (d : Nat) : RawRat := ⟨n, d⟩
private def iv (ln : Int) (ld : Nat) (hn : Int) (hd : Nat) : RawIv := ⟨⟨ln, ld⟩, ⟨hn, hd⟩⟩

/-! ### Bank 1: EC01 `RatInterval` Ops & `RatQ.mkNorm` Containment (8 accept + 8 reject) -/
def bankEC01 : List GoldenVector :=
  [ ⟨  1, "EC01-A01", "ec01_basic_unit_pad",     "EC01", true,  .ec01 (rq 0 1) (rq 2 1) (rq 1 1) (rq (-1) 1) (rq 1 1) (rq 0 1) (rq 1 4)⟩,
    ⟨  2, "EC01-A02", "ec01_zero_pad_exact",     "EC01", true,  .ec01 (rq 1 2) (rq 3 2) (rq 1 1) (rq 1 3) (rq 2 3) (rq 1 2) (rq 0 1)⟩,
    ⟨  3, "EC01-A03", "ec01_unreduced_mknorm",   "EC01", true,  .ec01 (rq 2 4) (rq 6 4) (rq 4 4) (rq (-4) 8) (rq 4 8) (rq 0 8) (rq 2 10)⟩,
    ⟨  4, "EC01-A04", "ec01_point_singleton",    "EC01", true,  .ec01 (rq 3 5) (rq 3 5) (rq 3 5) (rq (-2) 7) (rq (-2) 7) (rq (-2) 7) (rq 1 100)⟩,
    ⟨  5, "EC01-A05", "ec01_negative_domain",    "EC01", true,  .ec01 (rq (-5) 2) (rq (-1) 2) (rq (-3) 2) (rq (-4) 3) (rq (-1) 3) (rq (-2) 3) (rq 1 8)⟩,
    ⟨  6, "EC01-A06", "ec01_boundary_lo_hit",    "EC01", true,  .ec01 (rq (-1) 4) (rq 3 4) (rq (-1) 4) (rq 1 5) (rq 4 5) (rq 1 5) (rq 1 16)⟩,
    ⟨  7, "EC01-A07", "ec01_boundary_hi_hit",    "EC01", true,  .ec01 (rq 1 7) (rq 5 7) (rq 5 7) (rq (-3) 5) (rq 2 5) (rq 2 5) (rq 3 10)⟩,
    ⟨  8, "EC01-A08", "ec01_large_denom_norm",   "EC01", true,  .ec01 (rq 100 1000) (rq 900 1000) (rq 500 1000) (rq (-250) 1000) (rq 250 1000) (rq 0 1000) (rq 5 1000)⟩,
    ⟨  9, "EC01-R01", "ec01_w1_neg_pad",         "EC01", false, .ec01 (rq 1 1) (rq 2 1) (rq 3 2) (rq 0 1) (rq 1 1) (rq 1 2) (rq (-3) 4)⟩,
    ⟨ 10, "EC01-R02", "ec01_neg_tiny_pad",       "EC01", false, .ec01 (rq 0 1) (rq 1 1) (rq 1 2) (rq 0 1) (rq 1 1) (rq 1 2) (rq (-1) 1000)⟩,
    ⟨ 11, "EC01-R03", "ec01_ax_below_alo",       "EC01", false, .ec01 (rq 1 2) (rq 3 2) (rq 1 4) (rq 0 1) (rq 1 1) (rq 1 2) (rq 1 10)⟩,
    ⟨ 12, "EC01-R04", "ec01_ax_above_ahi",       "EC01", false, .ec01 (rq 0 1) (rq 1 1) (rq 5 4) (rq 0 1) (rq 1 1) (rq 1 2) (rq 1 10)⟩,
    ⟨ 13, "EC01-R05", "ec01_bx_below_blo",       "EC01", false, .ec01 (rq 0 1) (rq 1 1) (rq 1 2) (rq 1 2) (rq 3 2) (rq 1 3) (rq 1 10)⟩,
    ⟨ 14, "EC01-R06", "ec01_bx_above_bhi",       "EC01", false, .ec01 (rq 0 1) (rq 1 1) (rq 1 2) (rq (-1) 2) (rq 1 2) (rq 2 3) (rq 1 10)⟩,
    ⟨ 15, "EC01-R07", "ec01_inverted_a_iv",      "EC01", false, .ec01 (rq 2 1) (rq 1 1) (rq 3 2) (rq 0 1) (rq 1 1) (rq 1 2) (rq 0 1)⟩,
    ⟨ 16, "EC01-R08", "ec01_zero_den_reject",    "EC01", false, .ec01 (rq 0 1) (rq 1 1) (rq 1 2) (rq 0 1) (rq 1 1) (rq 1 2) (rq 1 0)⟩ ]

/-! ### Bank 2: EC02 Hard-Decoding Hamming Error-Correction (8 accept + 8 reject) -/
def bankEC02 : List GoldenVector :=
  [ ⟨ 17, "EC02-A01", "ec02_d3_t1_flips0",       "EC02", true,  .ec02 3 1 0⟩,
    ⟨ 18, "EC02-A02", "ec02_d3_t1_flips1",       "EC02", true,  .ec02 3 1 1⟩,
    ⟨ 19, "EC02-A03", "ec02_d4_t1_flips1",       "EC02", true,  .ec02 4 1 1⟩,
    ⟨ 20, "EC02-A04", "ec02_d5_t2_flips2",       "EC02", true,  .ec02 5 2 2⟩,
    ⟨ 21, "EC02-A05", "ec02_d7_t3_flips2",       "EC02", true,  .ec02 7 3 2⟩,
    ⟨ 22, "EC02-A06", "ec02_d8_t3_flips3",       "EC02", true,  .ec02 8 3 3⟩,
    ⟨ 23, "EC02-A07", "ec02_d15_t7_flips7",      "EC02", true,  .ec02 15 7 7⟩,
    ⟨ 24, "EC02-A08", "ec02_onehot_d2_t0_f0",    "EC02", true,  .ec02 2 0 0⟩,
    ⟨ 25, "EC02-R01", "ec02_w2_tie_d4_t2",       "EC02", false, .ec02 4 2 2⟩,
    ⟨ 26, "EC02-R02", "ec02_tie_d2_t1",          "EC02", false, .ec02 2 1 1⟩,
    ⟨ 27, "EC02-R03", "ec02_tie_d6_t3",          "EC02", false, .ec02 6 3 3⟩,
    ⟨ 28, "EC02-R04", "ec02_flips_exceed_t",     "EC02", false, .ec02 5 2 3⟩,
    ⟨ 29, "EC02-R05", "ec02_d3_flips2",          "EC02", false, .ec02 3 1 2⟩,
    ⟨ 30, "EC02-R06", "ec02_dmin_zero",          "EC02", false, .ec02 0 0 0⟩,
    ⟨ 31, "EC02-R07", "ec02_onehot_1flip",       "EC02", false, .ec02 2 0 1⟩,
    ⟨ 32, "EC02-R08", "ec02_d8_t4_tie",          "EC02", false, .ec02 8 4 0⟩ ]

/-! ### Bank 3: EC03 Order-Statistic Certified Radius `R_hard = r_{(t+1)}` (8 accept + 8 reject) -/
private def r5a : List RawRat := [rq 1 10, rq 2 10, rq 5 10, rq 8 10, rq 9 10]
private def r7a : List RawRat := [rq 1 20, rq 3 20, rq 6 20, rq 9 20, rq 12 20, rq 15 20, rq 18 20]
private def r4u : List RawRat := [rq 5 10, rq 2 10, rq 7 10, rq 9 10]

def bankEC03 : List GoldenVector :=
  [ ⟨ 33, "EC03-A01", "ec03_d3_t1_below_r2",     "EC03", true,  .ec03 3 (rq 15 100) r5a⟩,
    ⟨ 34, "EC03-A02", "ec03_d4_t1_zero_eps",     "EC03", true,  .ec03 4 (rq 0 1) r5a⟩,
    ⟨ 35, "EC03-A03", "ec03_d5_t2_below_r3",     "EC03", true,  .ec03 5 (rq 49 100) r5a⟩,
    ⟨ 36, "EC03-A04", "ec03_d7_t3_below_r4",     "EC03", true,  .ec03 7 (rq 8 20) r7a⟩,
    ⟨ 37, "EC03-A05", "ec03_d8_t3_below_r4",     "EC03", true,  .ec03 8 (rq 5 20) r7a⟩,
    ⟨ 38, "EC03-A06", "ec03_d2_t0_below_r1",     "EC03", true,  .ec03 2 (rq 1 20) r5a⟩,
    ⟨ 39, "EC03-A07", "ec03_d9_t4_below_r5",     "EC03", true,  .ec03 9 (rq 11 20) r7a⟩,
    ⟨ 40, "EC03-A08", "ec03_tied_sorted_radii",  "EC03", true,  .ec03 5 (rq 2 10) [rq 1 10, rq 1 10, rq 3 10, rq 3 10]⟩,
    ⟨ 41, "EC03-R01", "ec03_w3_above_r3",        "EC03", false, .ec03 5 (rq 6 10) r5a⟩,
    ⟨ 42, "EC03-R02", "ec03_exact_eq_r3",        "EC03", false, .ec03 5 (rq 5 10) r5a⟩,
    ⟨ 43, "EC03-R03", "ec03_unsorted_radii",     "EC03", false, .ec03 3 (rq 1 10) r4u⟩,
    ⟨ 44, "EC03-R04", "ec03_neg_eps",            "EC03", false, .ec03 3 (rq (-1) 10) r5a⟩,
    ⟨ 45, "EC03-R05", "ec03_short_radii_len",    "EC03", false, .ec03 11 (rq 1 10) r5a⟩,
    ⟨ 46, "EC03-R06", "ec03_dmin_zero",          "EC03", false, .ec03 0 (rq 1 20) r5a⟩,
    ⟨ 47, "EC03-R07", "ec03_empty_radii",        "EC03", false, .ec03 3 (rq 0 1) []⟩,
    ⟨ 48, "EC03-R08", "ec03_eq_r2_d4",           "EC03", false, .ec03 4 (rq 2 10) r5a⟩ ]

/-! ### Bank 4: EC04 Exact `RatInterval` Soft-Decoding Margin (8 accept + 8 reject) -/
def bankEC04 : List GoldenVector :=
  [ ⟨ 49, "EC04-A01", "ec04_all_pos_3bits",      "EC04", true,  .ec04 [iv 1 5 4 5, iv 1 5 4 5, iv 1 5 4 5]⟩,
    ⟨ 50, "EC04-A02", "ec04_one_weak_comp",      "EC04", true,  .ec04 [iv 4 5 1 1, iv (-1) 5 1 5, iv 1 5 3 5]⟩,
    ⟨ 51, "EC04-A03", "ec04_tiny_pos_lo",        "EC04", true,  .ec04 [iv 1 1000 1 10, iv 0 1 1 10]⟩,
    ⟨ 52, "EC04-A04", "ec04_single_pos_iv",      "EC04", true,  .ec04 [iv 1 2 1 1]⟩,
    ⟨ 53, "EC04-A05", "ec04_hadamard4_disagree", "EC04", true,  .ec04 [iv 3 4 1 1, iv 3 4 1 1, iv (-1) 2 0 1, iv (-1) 2 0 1]⟩,
    ⟨ 54, "EC04-A06", "ec04_asymmetric_strong",  "EC04", true,  .ec04 [iv 9 10 1 1, iv (-2) 5 0 1, iv (-2) 5 0 1]⟩,
    ⟨ 55, "EC04-A07", "ec04_exact_point_pos",    "EC04", true,  .ec04 [iv 1 3 1 3, iv 1 3 1 3, iv (-1) 3 (-1) 3]⟩,
    ⟨ 56, "EC04-A08", "ec04_unreduced_pos",      "EC04", true,  .ec04 [iv 4 8 6 8, iv (-2) 8 2 8]⟩,
    ⟨ 57, "EC04-R01", "ec04_w4_neg_lo_pos_hi",   "EC04", false, .ec04 [iv (-4) 5 1 5, iv 1 5 4 5, iv 1 5 4 5]⟩,
    ⟨ 58, "EC04-R02", "ec04_exact_zero_lo",      "EC04", false, .ec04 [iv 1 2 1 1, iv (-1) 2 1 2]⟩,
    ⟨ 59, "EC04-R03", "ec04_all_neg",            "EC04", false, .ec04 [iv (-1) 2 (-1) 4, iv (-1) 3 (-1) 6]⟩,
    ⟨ 60, "EC04-R04", "ec04_empty_sum_zero",     "EC04", false, .ec04 []⟩,
    ⟨ 61, "EC04-R05", "ec04_tiny_neg_lo",        "EC04", false, .ec04 [iv 99 100 1 1, iv (-1) 1 0 1]⟩,
    ⟨ 62, "EC04-R06", "ec04_inverted_iv_reject", "EC04", false, .ec04 [iv 4 5 1 5, iv 1 2 1 1]⟩,
    ⟨ 63, "EC04-R07", "ec04_zero_lo_single",     "EC04", false, .ec04 [iv 0 1 1 1]⟩,
    ⟨ 64, "EC04-R08", "ec04_zero_den_reject",    "EC04", false, .ec04 [iv 1 0 1 1]⟩ ]

/-! ### Bank 5: EC05 Soft-Over-Hard Dominance (`weak > t` yet `softLo > 0`, 8 accept + 8 reject) -/
def bankEC05 : List GoldenVector :=
  [ ⟨ 65, "EC05-A01", "ec05_w5_d3_2weak_pos",    "EC05", true,  .ec05 3 [iv 9 10 1 1, iv (-1) 5 0 1, iv (-1) 5 0 1]⟩,
    ⟨ 66, "EC05-A02", "ec05_d4_2weak_pos",       "EC05", true,  .ec05 4 [iv 9 10 1 1, iv 9 10 1 1, iv (-1) 2 0 1, iv (-1) 2 0 1]⟩,
    ⟨ 67, "EC05-A03", "ec05_d5_3weak_pos",       "EC05", true,  .ec05 5 [iv 1 1 1 1, iv 1 1 1 1, iv (-1) 2 0 1, iv (-1) 2 0 1, iv (-1) 2 0 1]⟩,
    ⟨ 68, "EC05-A04", "ec05_d2_1weak_pos",       "EC05", true,  .ec05 2 [iv 3 4 1 1, iv (-1) 4 0 1]⟩,
    ⟨ 69, "EC05-A05", "ec05_d3_zero_lo_weak",    "EC05", true,  .ec05 3 [iv 1 2 1 1, iv 0 1 1 2, iv 0 1 1 2]⟩,
    ⟨ 70, "EC05-A06", "ec05_d4_3weak_1strong",   "EC05", true,  .ec05 4 [iv 1 1 1 1, iv (-1) 5 0 1, iv (-1) 5 0 1, iv (-1) 5 0 1]⟩,
    ⟨ 71, "EC05-A07", "ec05_d6_3weak_2strong",   "EC05", true,  .ec05 6 [iv 9 10 1 1, iv 9 10 1 1, iv (-1) 3 0 1, iv (-1) 3 0 1, iv (-1) 3 0 1]⟩,
    ⟨ 72, "EC05-A08", "ec05_d7_4weak_3strong",   "EC05", true,  .ec05 7 [iv 1 1 1 1, iv 1 1 1 1, iv 1 1 1 1, iv (-1) 2 0 1, iv (-1) 2 0 1, iv (-1) 2 0 1, iv (-1) 2 0 1]⟩,
    ⟨ 73, "EC05-R01", "ec05_hard_already_ok",    "EC05", false, .ec05 3 [iv 9 10 1 1, iv 4 5 1 1, iv (-1) 5 0 1]⟩,
    ⟨ 74, "EC05-R02", "ec05_no_weak_bits",       "EC05", false, .ec05 4 [iv 1 2 1 1, iv 1 2 1 1, iv 1 2 1 1, iv 1 2 1 1]⟩,
    ⟨ 75, "EC05-R03", "ec05_soft_fails_neg",     "EC05", false, .ec05 3 [iv 1 5 1 2, iv (-1) 2 0 1, iv (-1) 2 0 1]⟩,
    ⟨ 76, "EC05-R04", "ec05_soft_exact_zero",    "EC05", false, .ec05 3 [iv 2 5 1 1, iv (-1) 5 0 1, iv (-1) 5 0 1]⟩,
    ⟨ 77, "EC05-R05", "ec05_d5_only_2weak",      "EC05", false, .ec05 5 [iv 9 10 1 1, iv 9 10 1 1, iv 9 10 1 1, iv (-1) 5 0 1, iv (-1) 5 0 1]⟩,
    ⟨ 78, "EC05-R06", "ec05_empty_ivs",          "EC05", false, .ec05 3 []⟩,
    ⟨ 79, "EC05-R07", "ec05_inverted_iv",        "EC05", false, .ec05 3 [iv 1 1 9 10, iv (-1) 5 0 1, iv (-1) 5 0 1]⟩,
    ⟨ 80, "EC05-R08", "ec05_d7_only_3weak",      "EC05", false, .ec05 7 [iv 1 1 1 1, iv 1 1 1 1, iv 1 1 1 1, iv 1 1 1 1, iv (-1) 4 0 1, iv (-1) 4 0 1, iv (-1) 4 0 1]⟩ ]

/-! ### Bank 6: EC06 Strict Generalization of One-Hot (8 accept + 8 reject) -/
def bankEC06 : List GoldenVector :=
  [ ⟨ 81, "EC06-A01", "ec06_bch_d3",             "EC06", true,  .ec06 2 3⟩,
    ⟨ 82, "EC06-A02", "ec06_hadamard_d4",        "EC06", true,  .ec06 2 4⟩,
    ⟨ 83, "EC06-A03", "ec06_bch_d5",             "EC06", true,  .ec06 2 5⟩,
    ⟨ 84, "EC06-A04", "ec06_reedmuller_d6",      "EC06", true,  .ec06 2 6⟩,
    ⟨ 85, "EC06-A05", "ec06_golay_d7",           "EC06", true,  .ec06 2 7⟩,
    ⟨ 86, "EC06-A06", "ec06_hadamard16_d8",      "EC06", true,  .ec06 2 8⟩,
    ⟨ 87, "EC06-A07", "ec06_hadamard32_d16",     "EC06", true,  .ec06 2 16⟩,
    ⟨ 88, "EC06-A08", "ec06_large_ecoc_d31",     "EC06", true,  .ec06 2 31⟩,
    ⟨ 89, "EC06-R01", "ec06_ecoc_eq_onehot",     "EC06", false, .ec06 2 2⟩,
    ⟨ 90, "EC06-R02", "ec06_ecoc_d1",            "EC06", false, .ec06 2 1⟩,
    ⟨ 91, "EC06-R03", "ec06_ecoc_d0",            "EC06", false, .ec06 2 0⟩,
    ⟨ 92, "EC06-R04", "ec06_wrong_onehot_d3",    "EC06", false, .ec06 3 4⟩,
    ⟨ 93, "EC06-R05", "ec06_wrong_onehot_d1",    "EC06", false, .ec06 1 4⟩,
    ⟨ 94, "EC06-R06", "ec06_wrong_onehot_d0",    "EC06", false, .ec06 0 4⟩,
    ⟨ 95, "EC06-R07", "ec06_wrong_onehot_d4",    "EC06", false, .ec06 4 8⟩,
    ⟨ 96, "EC06-R08", "ec06_both_zero",          "EC06", false, .ec06 0 0⟩ ]

/-! ### Bank 7: EC07 Outward IEEE-754 `RatInterval.widenPad` Gate (8 accept + 8 reject) -/
def bankEC07 : List GoldenVector :=
  [ ⟨ 97, "EC07-A01", "ec07_clear_margin",       "EC07", true,  .ec07 (rq 1 2) (rq 1 1000) (rq 1 1000)⟩,
    ⟨ 98, "EC07-A02", "ec07_extra_pad_headroom", "EC07", true,  .ec07 (rq 1 10) (rq 1 10000) (rq 1 100)⟩,
    ⟨ 99, "EC07-A03", "ec07_zero_fp_err",        "EC07", true,  .ec07 (rq 1 100) (rq 0 1) (rq 1 1000)⟩,
    ⟨100, "EC07-A04", "ec07_exact_zero_both",    "EC07", true,  .ec07 (rq 1 1000000) (rq 0 1) (rq 0 1)⟩,
    ⟨101, "EC07-A05", "ec07_tight_1e6_pass",     "EC07", true,  .ec07 (rq 1001 1000000) (rq 1 1000) (rq 1 1000)⟩,
    ⟨102, "EC07-A06", "ec07_large_margin",       "EC07", true,  .ec07 (rq 5 1) (rq 1 100) (rq 1 10)⟩,
    ⟨103, "EC07-A07", "ec07_unreduced_pass",     "EC07", true,  .ec07 (rq 6 10) (rq 2 20) (rq 4 20)⟩,
    ⟨104, "EC07-A08", "ec07_ulp_like_scale",     "EC07", true,  .ec07 (rq 2 1000000) (rq 1 1000000) (rq 1 1000000)⟩,
    ⟨105, "EC07-R01", "ec07_w7_unpadded_trap",   "EC07", false, .ec07 (rq 1 2000) (rq 1 1000) (rq 1 1000)⟩,
    ⟨106, "EC07-R02", "ec07_exact_boundary_eq",  "EC07", false, .ec07 (rq 1 1000) (rq 1 1000) (rq 1 1000)⟩,
    ⟨107, "EC07-R03", "ec07_pad_lt_epsfp",       "EC07", false, .ec07 (rq 1 2) (rq 1 100) (rq 1 1000)⟩,
    ⟨108, "EC07-R04", "ec07_neg_epsfp",          "EC07", false, .ec07 (rq 1 2) (rq (-1) 1000) (rq 1 1000)⟩,
    ⟨109, "EC07-R05", "ec07_neg_sfp",            "EC07", false, .ec07 (rq (-1) 10) (rq 1 1000) (rq 1 1000)⟩,
    ⟨110, "EC07-R06", "ec07_zero_sfp",           "EC07", false, .ec07 (rq 0 1) (rq 0 1) (rq 0 1)⟩,
    ⟨111, "EC07-R07", "ec07_pad_swallows_sfp",   "EC07", false, .ec07 (rq 1 50) (rq 1 1000) (rq 1 20)⟩,
    ⟨112, "EC07-R08", "ec07_zero_den_reject",    "EC07", false, .ec07 (rq 1 2) (rq 1 100) (rq 1 0)⟩ ]

/-! ### Bank 8: EC08 Bipolar Code Matrix & Pairwise Separation (8 accept + 8 reject) -/
private def antipodal2 : List (List Int) := [[1, 1], [-1, -1]]
private def rep3 : List (List Int) := [[1, 1, 1], [-1, -1, -1]]
private def simplex3 : List (List Int) := [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]
private def dupMat : List (List Int) := [[1, -1, 1], [1, -1, 1]]
private def closeMat : List (List Int) := [[1, 1, 1, 1], [1, 1, 1, -1]]
private def nonBipolarMat : List (List Int) := [[1, 0, -1], [-1, 0, 1]]
private def raggedMat : List (List Int) := [[1, -1, 1], [-1, 1]]
private def singleRowMat : List (List Int) := [[1, -1, 1]]

def bankEC08 : List GoldenVector :=
  [ ⟨113, "EC08-A01", "ec08_hadamard7_d4",       "EC08", true,  .ec08 7 4 hadamard7Matrix⟩,
    ⟨114, "EC08-A02", "ec08_hadamard8_d4",       "EC08", true,  .ec08 8 4 hadamard8Matrix⟩,
    ⟨115, "EC08-A03", "ec08_bch743_d3",          "EC08", true,  .ec08 7 3 bch743Matrix⟩,
    ⟨116, "EC08-A04", "ec08_onehot4_d2",         "EC08", true,  .ec08 4 2 oneHot4Matrix⟩,
    ⟨117, "EC08-A05", "ec08_antipodal2_d2",      "EC08", true,  .ec08 2 2 antipodal2⟩,
    ⟨118, "EC08-A06", "ec08_rep3_d3",            "EC08", true,  .ec08 3 3 rep3⟩,
    ⟨119, "EC08-A07", "ec08_simplex3_d2",        "EC08", true,  .ec08 3 2 simplex3⟩,
    ⟨120, "EC08-A08", "ec08_hadamard7_d3_sub",   "EC08", true,  .ec08 7 3 hadamard7Matrix⟩,
    ⟨121, "EC08-R01", "ec08_w8_duplicate_rows",  "EC08", false, .ec08 3 2 dupMat⟩,
    ⟨122, "EC08-R02", "ec08_dist1_too_close",    "EC08", false, .ec08 4 2 closeMat⟩,
    ⟨123, "EC08-R03", "ec08_non_bipolar_zero",   "EC08", false, .ec08 3 2 nonBipolarMat⟩,
    ⟨124, "EC08-R04", "ec08_ragged_row_len",     "EC08", false, .ec08 3 2 raggedMat⟩,
    ⟨125, "EC08-R05", "ec08_single_class_mat",   "EC08", false, .ec08 3 2 singleRowMat⟩,
    ⟨126, "EC08-R06", "ec08_dmin_too_high_h7",   "EC08", false, .ec08 7 5 hadamard7Matrix⟩,
    ⟨127, "EC08-R07", "ec08_dmin_one_reject",    "EC08", false, .ec08 4 1 oneHot4Matrix⟩,
    ⟨128, "EC08-R08", "ec08_onehot4_claims_d3",  "EC08", false, .ec08 4 3 oneHot4Matrix⟩ ]

/-- All 128 balanced golden vectors (`64` accept + `64` reject). -/
def allGoldenVectors : List GoldenVector :=
  bankEC01 ++ bankEC02 ++ bankEC03 ++ bankEC04 ++
  bankEC05 ++ bankEC06 ++ bankEC07 ++ bankEC08

/-! ### Zero-Axiom Chunked Length, Balance & Self-Parity Proofs (`[]`, 0 `Classical.choice`) -/
private theorem len_append (xs ys : List GoldenVector) :
    (xs ++ ys).length = xs.length + ys.length := List.length_append

private theorem countExpected_append (t : Bool) (xs ys : List GoldenVector) :
    countExpected t (xs ++ ys) = countExpected t xs + countExpected t ys := by
  induction xs with
  | nil =>
    show countExpected t ys = 0 + countExpected t ys
    rw [Nat.zero_add]
  | cons v vs ih =>
    show (if v.expected == t then 1 else 0) + countExpected t (vs ++ ys) =
         ((if v.expected == t then 1 else 0) + countExpected t vs) + countExpected t ys
    rw [ih, Nat.add_assoc]

private theorem allParityMatch_append (xs ys : List GoldenVector)
    (hx : allParityMatch (toParityRows xs) = true)
    (hy : allParityMatch (toParityRows ys) = true) :
    allParityMatch (toParityRows (xs ++ ys)) = true := by
  induction xs with
  | nil => exact hy
  | cons v vs ih =>
    show (parityRowOk (toParityRow v) && allParityMatch (toParityRows (vs ++ ys))) = true
    rw [ConstellationCore.CertComb.bool_and_left hx, ih (ConstellationCore.CertComb.bool_and_right hx)]
    rfl

private theorem bankEC01_ok : bankEC01.length = 16 ∧ countExpected true bankEC01 = 8 ∧
    countExpected false bankEC01 = 8 ∧ allParityMatch (toParityRows bankEC01) = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem bankEC02_ok : bankEC02.length = 16 ∧ countExpected true bankEC02 = 8 ∧
    countExpected false bankEC02 = 8 ∧ allParityMatch (toParityRows bankEC02) = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem bankEC03_ok : bankEC03.length = 16 ∧ countExpected true bankEC03 = 8 ∧
    countExpected false bankEC03 = 8 ∧ allParityMatch (toParityRows bankEC03) = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem bankEC04_ok : bankEC04.length = 16 ∧ countExpected true bankEC04 = 8 ∧
    countExpected false bankEC04 = 8 ∧ allParityMatch (toParityRows bankEC04) = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem bankEC05_ok : bankEC05.length = 16 ∧ countExpected true bankEC05 = 8 ∧
    countExpected false bankEC05 = 8 ∧ allParityMatch (toParityRows bankEC05) = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem bankEC06_ok : bankEC06.length = 16 ∧ countExpected true bankEC06 = 8 ∧
    countExpected false bankEC06 = 8 ∧ allParityMatch (toParityRows bankEC06) = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem bankEC07_ok : bankEC07.length = 16 ∧ countExpected true bankEC07 = 8 ∧
    countExpected false bankEC07 = 8 ∧ allParityMatch (toParityRows bankEC07) = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem bankEC08_ok : bankEC08.length = 16 ∧ countExpected true bankEC08 = 8 ∧
    countExpected false bankEC08 = 8 ∧ allParityMatch (toParityRows bankEC08) = true := ⟨rfl, rfl, rfl, rfl⟩

theorem golden_vectors_count : allGoldenVectors.length = 128 := by
  unfold allGoldenVectors
  rw [len_append, len_append, len_append, len_append, len_append, len_append, len_append,
      bankEC01_ok.1, bankEC02_ok.1, bankEC03_ok.1, bankEC04_ok.1,
      bankEC05_ok.1, bankEC06_ok.1, bankEC07_ok.1, bankEC08_ok.1]

theorem golden_vectors_balanced :
    countExpected true allGoldenVectors = 64 ∧ countExpected false allGoldenVectors = 64 := by
  unfold allGoldenVectors
  constructor
  · rw [countExpected_append, countExpected_append, countExpected_append, countExpected_append,
        countExpected_append, countExpected_append, countExpected_append,
        bankEC01_ok.2.1, bankEC02_ok.2.1, bankEC03_ok.2.1, bankEC04_ok.2.1,
        bankEC05_ok.2.1, bankEC06_ok.2.1, bankEC07_ok.2.1, bankEC08_ok.2.1]
  · rw [countExpected_append, countExpected_append, countExpected_append, countExpected_append,
        countExpected_append, countExpected_append, countExpected_append,
        bankEC01_ok.2.2.1, bankEC02_ok.2.2.1, bankEC03_ok.2.2.1, bankEC04_ok.2.2.1,
        bankEC05_ok.2.2.1, bankEC06_ok.2.2.1, bankEC07_ok.2.2.1, bankEC08_ok.2.2.1]

theorem golden_vectors_self_parity :
    allParityMatch (toParityRows allGoldenVectors) = true := by
  unfold allGoldenVectors
  exact allParityMatch_append _ _
    (allParityMatch_append _ _
      (allParityMatch_append _ _
        (allParityMatch_append _ _
          (allParityMatch_append _ _
            (allParityMatch_append _ _
              (allParityMatch_append _ _ bankEC01_ok.2.2.2 bankEC02_ok.2.2.2)
              bankEC03_ok.2.2.2)
            bankEC04_ok.2.2.2)
          bankEC05_ok.2.2.2)
        bankEC06_ok.2.2.2)
      bankEC07_ok.2.2.2)
    bankEC08_ok.2.2.2

theorem golden_vectors_parity_count :
    countParityMatches (toParityRows allGoldenVectors) = 128 := by
  rw [countParityMatches_eq_length_of_allMatch _ golden_vectors_self_parity]
  unfold toParityRows
  rw [List.length_map, golden_vectors_count]

/-! ### Deterministic LF-Clean JSON Emitter via `ConstellationCore.WireJson` -/
private def rawRatJson (r : RawRat) : String :=
  jArr [jInt r.num, jNat r.den]

private def rawIvJson (r : RawIv) : String :=
  jArr [rawRatJson r.lo, rawRatJson r.hi]

private def intListJson (xs : List Int) : String :=
  jArr (xs.map jInt)

private def paramsJson : GoldenCase → String
  | .ec01 aLo aHi aX bLo bHi bX pad =>
    jObj [
      jField "invariant" (jStr "EC01"),
      jField "a_lo" (rawRatJson aLo), jField "a_hi" (rawRatJson aHi), jField "a_x" (rawRatJson aX),
      jField "b_lo" (rawRatJson bLo), jField "b_hi" (rawRatJson bHi), jField "b_x" (rawRatJson bX),
      jField "pad" (rawRatJson pad)
    ]
  | .ec02 dMin t dHy =>
    jObj [
      jField "invariant" (jStr "EC02"),
      jField "d_min" (jNat dMin), jField "t" (jNat t), jField "d_hy" (jNat dHy)
    ]
  | .ec03 dMin eps radii =>
    jObj [
      jField "invariant" (jStr "EC03"),
      jField "d_min" (jNat dMin),
      jField "eps" (rawRatJson eps),
      jField "radii" (jArr (radii.map rawRatJson))
    ]
  | .ec04 ivs =>
    jObj [
      jField "invariant" (jStr "EC04"),
      jField "ivs" (jArr (ivs.map rawIvJson))
    ]
  | .ec05 dMin ivs =>
    jObj [
      jField "invariant" (jStr "EC05"),
      jField "d_min" (jNat dMin),
      jField "ivs" (jArr (ivs.map rawIvJson))
    ]
  | .ec06 dOnehot dEcoc =>
    jObj [
      jField "invariant" (jStr "EC06"),
      jField "d_onehot" (jNat dOnehot),
      jField "d_ecoc" (jNat dEcoc)
    ]
  | .ec07 sFp epsFp epsPad =>
    jObj [
      jField "invariant" (jStr "EC07"),
      jField "s_fp" (rawRatJson sFp),
      jField "eps_fp" (rawRatJson epsFp),
      jField "eps_pad" (rawRatJson epsPad)
    ]
  | .ec08 lenL dMin mat =>
    jObj [
      jField "invariant" (jStr "EC08"),
      jField "len_l" (jNat lenL),
      jField "d_min" (jNat dMin),
      jField "matrix" (jArr (mat.map intListJson))
    ]

/-- Emit a single vector row using canonical `ConstellationCore.WireJson.jRow`. -/
def vectorToJson (v : GoldenVector) : String :=
  jRow v.id v.label v.expected (paramsJson v.payload)

/-- Emit the complete 128-vector JSON array using `ConstellationCore.WireJson.renderJsonArray`. -/
def renderAllVectors : String :=
  renderJsonArray (allGoldenVectors.map vectorToJson)

end EcocCert.Spec.VectorSchema
