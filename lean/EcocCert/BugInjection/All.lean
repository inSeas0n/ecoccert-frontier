/-
  EcocCert.BugInjection.All — Constructive Universal Clean Safety, Adversarial Mutant
  Disproofs & Non-Vacuity Separations for all 8 Weakened Mutants (W1-W8) via
  `ConstellationCore.BugCert`.
  Every slot proves BOTH `∀ x, wKCleanSafe x = true` (clean universally enforces the
  guarded soundness invariant) AND `¬ (∀ x, wKBuggySafe x = true)` (buggy refuted at
  `wKWitness`) together with `wKCleanSafe ≠ wKBuggySafe`.
  Strictly Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, 0 sorry).
-/
import Vendor.ConstellationCoreSingle
import EcocCert.Spec.IntervalMargin
import EcocCert.Spec.HardDecoding
import EcocCert.Spec.SoftDecoding
import EcocCert.Spec.CodeMatrix

namespace EcocCert.BugInjection

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.RatInterval
open ConstellationCore.CertComb
open ConstellationCore.PairwiseWitness
open ConstellationCore.BugCert
open EcocCert.Spec.IntervalMargin
open EcocCert.Spec.HardDecoding
open EcocCert.Spec.SoftDecoding
open EcocCert.Spec.CodeMatrix

/-- Helper: `RatQ.lt a b` precludes `RatQ.le b a` (0 `Classical.choice`). -/
private theorem ratq_ble_false_of_blt {a b : RatQ} (h : RatQ.bltRat a b = true) :
    RatQ.bleRat b a = false := by
  have hlt : RatQ.lt a b := (RatQ.bltRat_iff a b).mp h
  exact bool_eq_false_of_not_true fun hleB =>
    Int.not_le.mpr hlt ((RatQ.bleRat_iff b a).mp hleB)

/-- Helper: `RatQ.le a b` precludes `RatQ.lt b a` (0 `Classical.choice`). -/
private theorem ratq_blt_false_of_ble {a b : RatQ} (h : RatQ.bleRat a b = true) :
    RatQ.bltRat b a = false := by
  have hle : RatQ.le a b := (RatQ.bleRat_iff a b).mp h
  exact bool_eq_false_of_not_true fun hltB =>
    Int.not_lt.mpr hle ((RatQ.bltRat_iff b a).mp hltB)

/-- Helper: `a ≤ b` precludes `0 < a - b` (0 `Classical.choice`). -/
private theorem ratq_sub_pos_false_of_ble {a b : RatQ} (h : RatQ.bleRat a b = true) :
    RatQ.bltRat RatQ.zero (RatQ.sub a b) = false := by
  have hle : RatQ.le a b := (RatQ.bleRat_iff a b).mp h
  have hsub : RatQ.le (RatQ.sub a b) RatQ.zero := by
    show (a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * (1 : Int) ≤
         (0 : Int) * ((a.den * b.den : Nat) : Int)
    rw [Int.mul_one, Int.zero_mul, Int.neg_mul]
    have hadd := Int.add_le_add_right hle (-(b.num * (a.den : Int)))
    rw [Int.add_right_neg] at hadd
    exact hadd
  exact ratq_blt_false_of_ble ((RatQ.bleRat_iff (RatQ.sub a b) RatQ.zero).mpr hsub)

/-! ### W1: Inward negative padding (`pad < 0`) MUST be rejected by `ec01CheckOps` -/
def w1CleanSafe (pad : RatQ) : Bool :=
  if RatQ.bltRat pad RatQ.zero then
    !(ec01CheckOps ⟨1, 1, by decide⟩ ⟨2, 1, by decide⟩ ⟨3, 2, by decide⟩
                   ⟨0, 1, by decide⟩ ⟨1, 1, by decide⟩ ⟨1, 2, by decide⟩ pad)
  else true

def w1BuggySafe (pad : RatQ) : Bool :=
  if RatQ.bltRat pad RatQ.zero then
    !(ec01CheckOpsBuggy ⟨1, 1, by decide⟩ ⟨2, 1, by decide⟩ ⟨3, 2, by decide⟩
                        ⟨0, 1, by decide⟩ ⟨1, 1, by decide⟩ ⟨1, 2, by decide⟩ pad)
  else true

def w1Witness : RatQ := ⟨-3, 4, by decide⟩

theorem w1_clean_forall_safe : ∀ p, w1CleanSafe p = true := by
  intro p
  unfold w1CleanSafe
  cases hneg : RatQ.bltRat p RatQ.zero with
  | false => rfl
  | true =>
    unfold ec01CheckOps
    rw [ratq_ble_false_of_blt hneg]
    rfl

private theorem w1_clean_safe : w1CleanSafe w1Witness = true := rfl
private theorem w1_buggy_unsafe : w1BuggySafe w1Witness = false := rfl
theorem w1_nonvacuous : w1CleanSafe ≠ w1BuggySafe :=
  clean_ne_buggy_of_bool_witness w1CleanSafe w1BuggySafe w1Witness w1_clean_safe w1_buggy_unsafe
theorem w1_buggy_disproved : ¬ (∀ p, w1BuggySafe p = true) :=
  disproof_forall_bool w1BuggySafe w1Witness w1_buggy_unsafe

/-! ### W2: Hard-decoding tie / over-budget (`4 ≤ 2 * t`) MUST be rejected by `ec02CheckHardCert` -/
def w2CleanSafe (t : Nat) : Bool :=
  if decide (4 ≤ 2 * t) then !(ec02CheckHardCert 4 t t) else true

def w2BuggySafe (t : Nat) : Bool :=
  if decide (4 ≤ 2 * t) then !(ec02CheckHardCertBuggy 4 t t) else true

def w2Witness : Nat := 2

theorem w2_clean_forall_safe : ∀ t, w2CleanSafe t = true := by
  intro t
  unfold w2CleanSafe
  cases hge : decide (4 ≤ 2 * t) with
  | false => rfl
  | true =>
    have h4 : 4 ≤ 2 * t := decide_eq_true_iff.mp hge
    have hltFalse : decide (2 * t < 4) = false :=
      bool_eq_false_of_not_true fun hlt => Nat.not_lt_of_ge h4 (decide_eq_true_iff.mp hlt)
    unfold ec02CheckHardCert
    rw [hltFalse]
    rfl

private theorem w2_clean_safe : w2CleanSafe w2Witness = true := rfl
private theorem w2_buggy_unsafe : w2BuggySafe w2Witness = false := rfl
theorem w2_nonvacuous : w2CleanSafe ≠ w2BuggySafe :=
  clean_ne_buggy_of_bool_witness w2CleanSafe w2BuggySafe w2Witness w2_clean_safe w2_buggy_unsafe
theorem w2_buggy_disproved : ¬ (∀ t, w2BuggySafe t = true) :=
  disproof_forall_bool w2BuggySafe w2Witness w2_buggy_unsafe

/-! ### W3: Perturbation at or above `r_3 = 3/10` (`r_3 ≤ eps`) MUST be rejected for `dMin = 5` -/
def w3Radii : List RatQ :=
  [⟨1, 10, by decide⟩, ⟨2, 10, by decide⟩, ⟨3, 10, by decide⟩,
   ⟨8, 10, by decide⟩, ⟨9, 10, by decide⟩]

def w3CleanSafe (eps : RatQ) : Bool :=
  if RatQ.bleRat (nthRadius (hardFlipBudget 5) w3Radii) eps then
    !(ec03CheckOrderStatRadius 5 eps w3Radii)
  else true

def w3BuggySafe (eps : RatQ) : Bool :=
  if RatQ.bleRat (nthRadius (hardFlipBudget 5) w3Radii) eps then
    !(ec03CheckOrderStatRadiusBuggy 5 eps w3Radii)
  else true

def w3Witness : RatQ := ⟨4, 10, by decide⟩

theorem w3_clean_forall_safe : ∀ eps, w3CleanSafe eps = true := by
  intro eps
  unfold w3CleanSafe
  cases hge : RatQ.bleRat (nthRadius (hardFlipBudget 5) w3Radii) eps with
  | false => rfl
  | true =>
    show (!(decide (1 ≤ 5) && isSortedRatQ w3Radii &&
            decide (hardFlipBudget 5 < w3Radii.length) &&
            RatQ.bleRat RatQ.zero eps &&
            RatQ.bltRat eps (nthRadius (hardFlipBudget 5) w3Radii))) = true
    rw [ratq_blt_false_of_ble hge]
    cases RatQ.bleRat RatQ.zero eps <;> rfl

private theorem w3_clean_safe : w3CleanSafe w3Witness = true := rfl
private theorem w3_buggy_unsafe : w3BuggySafe w3Witness = false := rfl
theorem w3_nonvacuous : w3CleanSafe ≠ w3BuggySafe :=
  clean_ne_buggy_of_bool_witness w3CleanSafe w3BuggySafe w3Witness w3_clean_safe w3_buggy_unsafe
theorem w3_buggy_disproved : ¬ (∀ eps, w3BuggySafe eps = true) :=
  disproof_forall_bool w3BuggySafe w3Witness w3_buggy_unsafe

/-! ### W4: Non-positive soft lower bound (`softLo ≤ 0`) MUST be rejected by `ec04CheckSoftCert` -/
def w4Witness : List QInterval :=
  [⟨⟨-4, 5, by decide⟩, ⟨1, 5, by decide⟩, by decide⟩,
   ⟨⟨1, 5, by decide⟩, ⟨4, 5, by decide⟩, by decide⟩,
   ⟨⟨1, 5, by decide⟩, ⟨4, 5, by decide⟩, by decide⟩]

def w4CleanSafe (ivs : List QInterval) : Bool :=
  if RatQ.bleRat (softMarginInterval ivs).lo RatQ.zero then
    !(ec04CheckSoftCert ivs)
  else true

def w4BuggySafe (ivs : List QInterval) : Bool :=
  if RatQ.bleRat (softMarginInterval ivs).lo RatQ.zero then
    !(ec04CheckSoftCertBuggy ivs)
  else true

theorem w4_clean_forall_safe : ∀ ivs, w4CleanSafe ivs = true := by
  intro ivs
  unfold w4CleanSafe
  cases hle : RatQ.bleRat (softMarginInterval ivs).lo RatQ.zero with
  | false => rfl
  | true =>
    unfold ec04CheckSoftCert
    rw [ratq_blt_false_of_ble hle]
    rfl

private theorem w4_clean_safe : w4CleanSafe w4Witness = true := rfl
private theorem w4_buggy_unsafe : w4BuggySafe w4Witness = false := rfl
theorem w4_nonvacuous : w4CleanSafe ≠ w4BuggySafe :=
  clean_ne_buggy_of_bool_witness w4CleanSafe w4BuggySafe w4Witness w4_clean_safe w4_buggy_unsafe
theorem w4_buggy_disproved : ¬ (∀ ivs, w4BuggySafe ivs = true) :=
  disproof_forall_bool w4BuggySafe w4Witness w4_buggy_unsafe

/-! ### W5: Whenever `ec05CheckSoftOverHard 3 ivs = true`, soft decoding certifies while hard-only fails -/
def w5Witness : List QInterval :=
  [⟨⟨9, 10, by decide⟩, ⟨1, 1, by decide⟩, by decide⟩,
   ⟨⟨-1, 5, by decide⟩, ⟨0, 1, by decide⟩, by decide⟩,
   ⟨⟨-1, 5, by decide⟩, ⟨0, 1, by decide⟩, by decide⟩]

def w5CleanSafe (ivs : List QInterval) : Bool :=
  if ec05CheckSoftOverHard 3 ivs then ec04CheckSoftCert ivs else true

def w5BuggySafe (ivs : List QInterval) : Bool :=
  if ec05CheckSoftOverHard 3 ivs then ec05HardOnlyCert 3 ivs else true

theorem w5_clean_forall_safe : ∀ ivs, w5CleanSafe ivs = true := by
  intro ivs
  unfold w5CleanSafe
  cases hdom : ec05CheckSoftOverHard 3 ivs with
  | false => rfl
  | true =>
    unfold ec05CheckSoftOverHard at hdom
    exact bool_and_right hdom

private theorem w5_clean_safe : w5CleanSafe w5Witness = true := rfl
private theorem w5_buggy_unsafe : w5BuggySafe w5Witness = false := rfl
theorem w5_nonvacuous : w5CleanSafe ≠ w5BuggySafe :=
  clean_ne_buggy_of_bool_witness w5CleanSafe w5BuggySafe w5Witness w5_clean_safe w5_buggy_unsafe
theorem w5_buggy_disproved : ¬ (∀ ivs, w5BuggySafe ivs = true) :=
  disproof_forall_bool w5BuggySafe w5Witness w5_buggy_unsafe

/-! ### W6: One-Hot (`dMin = 2`) MUST reject any positive flip count (`1 ≤ t`) -/
def w6CleanSafe (t : Nat) : Bool :=
  if decide (1 ≤ t) then !(decide (t ≤ hardFlipBudget 2)) else true

def w6BuggySafe (t : Nat) : Bool :=
  if decide (1 ≤ t) then !(ec06CheckOneHotBuggy 2 t) else true

def w6Witness : Nat := 1

theorem w6_clean_forall_safe : ∀ t, w6CleanSafe t = true := by
  intro t
  unfold w6CleanSafe
  cases hge : decide (1 ≤ t) with
  | false => rfl
  | true =>
    have h1 : 1 ≤ t := decide_eq_true_iff.mp hge
    have hleFalse : decide (t ≤ hardFlipBudget 2) = false :=
      bool_eq_false_of_not_true fun hle =>
        Nat.not_succ_le_zero 0 (Nat.le_trans h1 (decide_eq_true_iff.mp hle))
    rw [hleFalse]
    rfl

private theorem w6_clean_safe : w6CleanSafe w6Witness = true := rfl
private theorem w6_buggy_unsafe : w6BuggySafe w6Witness = false := rfl
theorem w6_nonvacuous : w6CleanSafe ≠ w6BuggySafe :=
  clean_ne_buggy_of_bool_witness w6CleanSafe w6BuggySafe w6Witness w6_clean_safe w6_buggy_unsafe
theorem w6_buggy_disproved : ¬ (∀ t, w6BuggySafe t = true) :=
  disproof_forall_bool w6BuggySafe w6Witness w6_buggy_unsafe

/-! ### W7: Unpadded FP mirage (`sFp ≤ epsPad = 1/1000`) MUST be rejected by `ec07CheckFpGate` -/
def w7CleanSafe (sFp : RatQ) : Bool :=
  if RatQ.bleRat sFp ⟨1, 1000, by decide⟩ then
    !(ec07CheckFpGate sFp ⟨1, 1000, by decide⟩ ⟨1, 1000, by decide⟩)
  else true

def w7BuggySafe (sFp : RatQ) : Bool :=
  if RatQ.bleRat sFp ⟨1, 1000, by decide⟩ then
    !(ec07CheckFpGateBuggy sFp ⟨1, 1000, by decide⟩ ⟨1, 1000, by decide⟩)
  else true

def w7Witness : RatQ := ⟨1, 2000, by decide⟩

theorem w7_clean_forall_safe : ∀ s, w7CleanSafe s = true := by
  intro s
  unfold w7CleanSafe
  cases hle : RatQ.bleRat s ⟨1, 1000, by decide⟩ with
  | false => rfl
  | true =>
    unfold ec07CheckFpGate
    rw [ratq_sub_pos_false_of_ble hle]
    rfl

private theorem w7_clean_safe : w7CleanSafe w7Witness = true := rfl
private theorem w7_buggy_unsafe : w7BuggySafe w7Witness = false := rfl
theorem w7_nonvacuous : w7CleanSafe ≠ w7BuggySafe :=
  clean_ne_buggy_of_bool_witness w7CleanSafe w7BuggySafe w7Witness w7_clean_safe w7_buggy_unsafe
theorem w7_buggy_disproved : ¬ (∀ s, w7BuggySafe s = true) :=
  disproof_forall_bool w7BuggySafe w7Witness w7_buggy_unsafe

/-! ### W8: Matrix violating pairwise separation (`d_H < 2`) MUST be rejected by `ec08CheckCodeMatrix` -/
def w8Witness : List (List Int) :=
  [[1, -1, 1], [1, -1, 1]]

def w8CleanSafe (m : List (List Int)) : Bool :=
  if !(checkAllNatPairs (codewordPairDistOk 2) m) then
    !(ec08CheckCodeMatrix 3 2 m)
  else true

def w8BuggySafe (m : List (List Int)) : Bool :=
  if !(checkAllNatPairs (codewordPairDistOk 2) m) then
    !(ec08CheckCodeMatrixBuggy 3 2 m)
  else true

theorem w8_clean_forall_safe : ∀ m, w8CleanSafe m = true := by
  intro m
  unfold w8CleanSafe
  cases hpair : checkAllNatPairs (codewordPairDistOk 2) m with
  | true => rfl
  | false =>
    unfold ec08CheckCodeMatrix
    rw [hpair]
    cases decide (2 ≤ m.length) <;> cases checkAll (isValidWordLen 3) m <;> rfl

private theorem w8_clean_safe : w8CleanSafe w8Witness = true := rfl
private theorem w8_buggy_unsafe : w8BuggySafe w8Witness = false := rfl
theorem w8_nonvacuous : w8CleanSafe ≠ w8BuggySafe :=
  clean_ne_buggy_of_bool_witness w8CleanSafe w8BuggySafe w8Witness w8_clean_safe w8_buggy_unsafe
theorem w8_buggy_disproved : ¬ (∀ m, w8BuggySafe m = true) :=
  disproof_forall_bool w8BuggySafe w8Witness w8_buggy_unsafe

/-! ### Aggregate 8/8 Universal Clean-Safety, Disproof & `BugCert.SlotSummary` Bundles -/
def mkSlotSummary (slotId : Nat) (cleanOk buggyRejected : Bool) : SlotSummary :=
  ⟨slotId,
   [ if cleanOk then ClauseResult.pass else ClauseResult.fail (slotId * 10 + 1),
     if buggyRejected then ClauseResult.pass else ClauseResult.fail (slotId * 10 + 2) ]⟩

def ecBugSlotSummaries : List SlotSummary :=
  [ mkSlotSummary 1 (w1CleanSafe w1Witness) (!(w1BuggySafe w1Witness)),
    mkSlotSummary 2 (w2CleanSafe w2Witness) (!(w2BuggySafe w2Witness)),
    mkSlotSummary 3 (w3CleanSafe w3Witness) (!(w3BuggySafe w3Witness)),
    mkSlotSummary 4 (w4CleanSafe w4Witness) (!(w4BuggySafe w4Witness)),
    mkSlotSummary 5 (w5CleanSafe w5Witness) (!(w5BuggySafe w5Witness)),
    mkSlotSummary 6 (w6CleanSafe w6Witness) (!(w6BuggySafe w6Witness)),
    mkSlotSummary 7 (w7CleanSafe w7Witness) (!(w7BuggySafe w7Witness)),
    mkSlotSummary 8 (w8CleanSafe w8Witness) (!(w8BuggySafe w8Witness)) ]

theorem ec_all_eight_bug_slots_verified :
    allSlotsPass ecBugSlotSummaries = true := rfl

theorem ec_all_eight_clean_universally_safe :
    (∀ p, w1CleanSafe p = true) ∧
    (∀ t, w2CleanSafe t = true) ∧
    (∀ eps, w3CleanSafe eps = true) ∧
    (∀ ivs, w4CleanSafe ivs = true) ∧
    (∀ ivs, w5CleanSafe ivs = true) ∧
    (∀ t, w6CleanSafe t = true) ∧
    (∀ s, w7CleanSafe s = true) ∧
    (∀ m, w8CleanSafe m = true) :=
  ⟨w1_clean_forall_safe, w2_clean_forall_safe, w3_clean_forall_safe, w4_clean_forall_safe,
   w5_clean_forall_safe, w6_clean_forall_safe, w7_clean_forall_safe, w8_clean_forall_safe⟩

theorem ec_all_eight_mutants_disproved :
    (¬ ∀ p, w1BuggySafe p = true) ∧
    (¬ ∀ t, w2BuggySafe t = true) ∧
    (¬ ∀ eps, w3BuggySafe eps = true) ∧
    (¬ ∀ ivs, w4BuggySafe ivs = true) ∧
    (¬ ∀ ivs, w5BuggySafe ivs = true) ∧
    (¬ ∀ t, w6BuggySafe t = true) ∧
    (¬ ∀ s, w7BuggySafe s = true) ∧
    (¬ ∀ m, w8BuggySafe m = true) :=
  ⟨w1_buggy_disproved, w2_buggy_disproved, w3_buggy_disproved, w4_buggy_disproved,
   w5_buggy_disproved, w6_buggy_disproved, w7_buggy_disproved, w8_buggy_disproved⟩

end EcocCert.BugInjection
