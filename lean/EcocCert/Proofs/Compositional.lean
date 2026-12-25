/-
  EcocCert.Proofs.Compositional — Pillar P5 Compositional End-to-End ECOC Safety,
  Anti-Goodhart Dual-TCB Dominance (EC09, EC10), `ConstellationCore.LinAlg` Bipolar
  Score-Margin Identity, `CertComb` & `PairwiseWitness` Composition, and Master Crown.
  Strictly Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import EcocCert.Spec.SecuritySpec
import EcocCert.Spec.VectorSchema
import EcocCert.Proofs.IntervalMargin
import EcocCert.Proofs.HardDecoding
import EcocCert.Proofs.SoftDecoding
import EcocCert.Proofs.CodeMatrix
import EcocCert.BugInjection.All

namespace EcocCert.Proofs.Compositional

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.RatInterval
open ConstellationCore.LinAlg
open ConstellationCore.CertComb
open ConstellationCore.PairwiseWitness
open ConstellationCore.BugCert
open EcocCert.Spec
open EcocCert.Spec.IntervalMargin
open EcocCert.Spec.HardDecoding
open EcocCert.Spec.SoftDecoding
open EcocCert.Spec.CodeMatrix
open EcocCert.Spec.VectorSchema
open EcocCert.Proofs.IntervalMargin
open EcocCert.Proofs.HardDecoding
open EcocCert.Proofs.SoftDecoding
open EcocCert.Proofs.CodeMatrix
open EcocCert.BugInjection

/-- Pinned vendored `ConstellationCoreSingle.lean` v1.7.0 stripped code-LOC count (`4,806` code LOC; `5,968` raw lines). -/
def VENDOR_CORE_V170_CODE_LOC : Nat := 4806

/-- Coordinatewise difference terms `(wY_j - wC_j) * s_j` linking `LinAlg.dotIntList` to ECOC-SD. -/
def diffProdList : List Int → List Int → List Int → List Int
  | [], _, _ => []
  | y :: ys, cs, ss =>
    match cs with
    | [] => []
    | c :: cs' =>
      match ss with
      | [] => []
      | s :: ss' => ((y - c) * s) :: diffProdList ys cs' ss'

/-- Pillar P5 + `ConstellationCore.LinAlg` Bridge: Exact algebraic identity proving that
    the integer soft-decoding score margin `<wY, s> - <wC, s>` computed via `LinAlg.dotIntList`
    equals `LinAlg.sumInt (diffProdList wY wC s)` (every agreeing coordinate cancels to `0`,
    and every bipolar disagreeing coordinate contributes `2 * wY_j * s_j`). -/
theorem p5_linalg_dot_margin_bridge :
    ∀ (wY wC s : List Int),
      wY.length = wC.length → wC.length = s.length →
      dotIntList wY s - dotIntList wC s = sumInt (diffProdList wY wC s)
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, h, _ => False.elim (Nat.noConfusion h)
  | _ :: _, [], _, h, _ => False.elim (Nat.noConfusion h)
  | _ :: _, _ :: _, [], _, h => False.elim (Nat.noConfusion h)
  | y :: ys, c :: cs, x :: xs, h1, h2 => by
    have ih := p5_linalg_dot_margin_bridge ys cs xs (Nat.succ.inj h1) (Nat.succ.inj h2)
    show (y * x + dotIntList ys xs) - (c * x + dotIntList cs xs) =
         (y - c) * x + sumInt (diffProdList ys cs xs)
    rw [← ih]
    rw [Int.sub_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.neg_add, Int.add_assoc,
        Int.add_left_comm (dotIntList ys xs) (-(c * x)),
        ← Int.add_assoc, ← Int.add_assoc, Int.add_assoc (y * x + -(c * x))]

/-- Bipolar factor-of-2 coordinate identity: for `y, c ∈ {-1, +1}`, agreeing coordinates cancel to `0`
    and disagreeing coordinates satisfy `(y - c) * s = 2 * (y * s)`. -/
theorem p5_bipolar_diff_term_eq (y c s : Int)
    (hy : y = -1 ∨ y = 1) (hc : c = -1 ∨ c = 1) :
    (y - c) * s = if decide (y = c) then 0 else 2 * (y * s) := by
  cases hy with
  | inl hyN =>
    subst hyN
    cases hc with
    | inl hcN =>
      subst hcN
      show (-1 - (-1)) * s = 0
      rw [Int.sub_self, Int.zero_mul]
    | inr hcP =>
      subst hcP
      show (-1 - 1) * s = 2 * (-1 * s)
      rw [← Int.mul_assoc]
      rfl
  | inr hyP =>
    subst hyP
    cases hc with
    | inl hcN =>
      subst hcN
      show (1 - (-1)) * s = 2 * (1 * s)
      rw [Int.one_mul]
      rfl
    | inr hcP =>
      subst hcP
      show (1 - 1) * s = 0
      rw [Int.sub_self, Int.zero_mul]

/-- EC09 Theorem: Compositional 4-pillar end-to-end ECOC certified robustness (`P1 ∧ P2 ∧ P3 ∧ P4`). -/
theorem ec09_compositional_4pillar_ecoc_cert
    (ivA ivB : QInterval) (x y pad sTrue sFp epsFp epsPad : RatQ)
    (hx : RatInterval.contains ivA x) (hy : RatInterval.contains ivB y)
    (hpad : RatQ.le RatQ.zero pad)
    (hepsFp : RatQ.le RatQ.zero epsFp) (hpadGe : RatQ.le epsFp epsPad)
    (hTrueIn : RatInterval.contains (fpOutwardInterval sFp epsFp hepsFp) sTrue)
    (hPos : RatQ.lt RatQ.zero (RatQ.sub sFp epsPad))
    (dMin dOnehot dHc : Nat) (eps : RatQ) (sortedRadii : List RatQ)
    (hEc03 : ec03CheckOrderStatRadius dMin eps sortedRadii = true)
    (hOnehot : dOnehot = 2) (hEcocGe3 : 3 ≤ dMin)
    (htri : dMin ≤ maxFlipsAtRadius eps sortedRadii + dHc)
    (dMinSoft : Nat) (softIvs : List QInterval) (softScores : List RatQ)
    (hBox : allContained softIvs softScores)
    (hDom : ec05CheckSoftOverHard dMinSoft softIvs = true) :
    Ec09CompositionalSafeSpec
      (Ec01IntervalEnclosureSpec
        (RatInterval.contains (RatInterval.add ivA ivB) (RatQ.add x y))
        (RatInterval.contains (RatInterval.neg ivA) (RatQ.neg x))
        (RatInterval.contains (RatInterval.sub ivA ivB) (RatQ.sub x y))
        (RatInterval.contains (RatInterval.widenPad ivA pad hpad) x)
        (RatQ.le RatQ.zero (RatInterval.width (RatInterval.widenPad ivA pad hpad))) ∧
       Ec07OutwardFpWidenSpec sTrue.num)
      (maxFlipsAtRadius eps sortedRadii < dHc ∧
       Ec03OrderStatRadiusSpec (maxFlipsAtRadius eps sortedRadii) (hardFlipBudget dMin) ∧
       ((dOnehot - 1) / 2 = 0 ∧ 1 ≤ (dMin - 1) / 2))
      (Ec04SoftMarginSpec (sumRatQList softScores).num ∧
       Ec05SoftOverHardSpec (countWeakLowerBits softIvs) ((dMinSoft - 1) / 2)
         (sumRatQList softScores).num)
      (ec08CheckCodeMatrix 7 4 hadamard7Matrix = true ∧
       ec08CheckCodeMatrix 8 4 hadamard8Matrix = true ∧
       ec08CheckCodeMatrix 7 3 bch743Matrix = true ∧
       ec08CheckCodeMatrix 4 2 oneHot4Matrix = true) :=
  ⟨p1_all_safe ivA ivB x y pad sTrue sFp epsFp epsPad hx hy hpad hepsFp hpadGe hTrueIn hPos,
   p2_all_safe dMin dOnehot dHc eps sortedRadii hEc03 hOnehot hEcocGe3 htri,
   p3_all_safe dMinSoft softIvs softScores hBox hDom,
   p4_all_safe⟩

/-- EC10 Theorem: Anti-Goodhart Dual-TCB Dominance (`<= 5.0%` project-owned strictly implies
    `<= 5.0%` inclusive of the 4,806-LOC vendored `ConstellationCoreSingle.lean` v1.7.0 canon). -/
theorem ec10_anti_goodhart_dual_tcb_v170 (tier1 ownedTotal : Nat) :
    Ec10DualTcbDominanceSpec tier1 ownedTotal VENDOR_CORE_V170_CODE_LOC := by
  intro hOwned
  exact Nat.le_trans hOwned (Nat.le_add_right ownedTotal VENDOR_CORE_V170_CODE_LOC)

/-- Concrete Anti-Goodhart Separation Witness: inflating the denominator with `VENDOR_CORE_V170_CODE_LOC`
    would let a bloated `200 / 2000 = 10%` project-owned Tier-1 pass an inclusive `< 5%` gate
    (`4000 <= 6806`), proving why project-owned `<= 5.0%` is strictly stronger. -/
theorem ec10_dual_tcb_gaming_witness :
    200 * 20 ≤ 2000 + VENDOR_CORE_V170_CODE_LOC ∧ ¬ (200 * 20 ≤ 2000) := by
  decide

/-- Pillar P5 `CertComb.checkAllZip` soundness applied to paired per-bit interval/score lists. -/
theorem p5_certcomb_4pillar_zip_sound (ivs : List QInterval) (ss : List RatQ)
    (h : checkAllZip RatInterval.checkContains ivs ss = true) :
    ivs.length = ss.length ∧
    ∀ (i : Nat) (hi : i < ivs.length) (hs : i < ss.length),
      RatInterval.contains ivs[i] ss[i] := by
  have hz := checkAllZip_sound RatInterval.checkContains ivs ss h
  refine ⟨hz.1, ?_⟩
  intro i hi hs
  exact RatInterval.checkContains_sound ivs[i] ss[i] (hz.2 i hi hs)

/-- Pillar P5 `PairwiseWitness.checkAllNatPairs` soundness verifying all 8 bug slots `W1`-`W8`
    have strictly distinct slot IDs `[1, 2, 3, 4, 5, 6, 7, 8]`. -/
def ecBugSlotIds : List Nat := ecBugSlotSummaries.map SlotSummary.slotId

theorem p5_pairwise_witness_disjoint_w1_w8 :
    ∀ (i j : Nat) (hi : i < ecBugSlotIds.length) (hj : j < ecBugSlotIds.length),
      i < j → ecBugSlotIds[i] ≠ ecBugSlotIds[j] := by
  have hcheck : checkAllNatPairs (fun a b => decide (a ≠ b)) ecBugSlotIds = true := rfl
  intro i j hi hj hij
  exact decide_eq_true_iff.mp
    (checkAllNatPairs_sound (fun a b => decide (a ≠ b)) ecBugSlotIds hcheck i j hi hj hij)

/-- Master Crown Theorem uniting Pillars P1-P5, 8/8 Constructive `BugCert` Mutant Disproofs,
    128/128 Balanced Golden-Vector Parity, and EC10 Anti-Goodhart Dual-TCB Dominance. -/
theorem p5_ecoc_master_crown (tier1 ownedTotal : Nat) (hTcb : tier1 * 20 ≤ ownedTotal) :
    (ec08CheckCodeMatrix 7 4 hadamard7Matrix = true ∧
     ec08CheckCodeMatrix 8 4 hadamard8Matrix = true ∧
     ec08CheckCodeMatrix 7 3 bch743Matrix = true ∧
     ec08CheckCodeMatrix 4 2 oneHot4Matrix = true) ∧
    (ec05CheckSoftOverHard 3 w5Intervals = true ∧ ec05HardOnlyCert 3 w5Intervals = false) ∧
    allSlotsPass ecBugSlotSummaries = true ∧
    allGoldenVectors.length = 128 ∧
    allParityMatch (toParityRows allGoldenVectors) = true ∧
    tier1 * 20 ≤ ownedTotal + VENDOR_CORE_V170_CODE_LOC :=
  ⟨p4_all_safe,
   ec05_concrete_soft_beats_hard,
   ec_all_eight_bug_slots_verified,
   golden_vectors_count,
   golden_vectors_self_parity,
   ec10_anti_goodhart_dual_tcb_v170 tier1 ownedTotal hTcb⟩

end EcocCert.Proofs.Compositional
