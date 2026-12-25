/-
  EcocCert.Proofs.HardDecoding — Pillar P2 Proofs: Hamming Triangle Inequality,
  ECOC-HD Error-Correction Certificate (EC02), Order-Statistic Radius R_hard = r_{(t+1)}
  (EC03), and Strict Generalization of One-Hot (EC06).
  Strictly Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import EcocCert.Spec.SecuritySpec
import EcocCert.Spec.HardDecoding
import EcocCert.Proofs.IntervalMargin

namespace EcocCert.Proofs.HardDecoding

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open EcocCert.Spec
open EcocCert.Spec.HardDecoding
open EcocCert.Proofs.IntervalMargin

/-- Helper: bit Hamming indicator triangle inequality. -/
private theorem bit_diff_triangle (a b c : Int) :
    (if decide (a = c) then 0 else 1) ≤
    (if decide (a = b) then 0 else 1) + (if decide (b = c) then 0 else 1) := by
  cases h1 : decide (a = b) with
  | false =>
    cases h2 : decide (a = c) with
    | true => exact Nat.zero_le _
    | false =>
      show 1 ≤ 1 + (if decide (b = c) then 0 else 1)
      exact Nat.le_add_right 1 _
  | true =>
    have hab : a = b := decide_eq_true_iff.mp h1
    subst hab
    cases h2 : decide (a = c) with
    | true => exact Nat.zero_le _
    | false =>
      show 1 ≤ 0 + 1
      exact Nat.le_refl 1

/-- Constructive Hamming distance triangle inequality for equal-length bipolar codewords. -/
theorem hammingDist_triangle :
    ∀ (u v w : List Int), u.length = v.length → v.length = w.length →
      hammingDist u w ≤ hammingDist u v + hammingDist v w
  | [], [], [], _, _ => Nat.le_refl 0
  | [], _ :: _, _, h, _ => False.elim (Nat.noConfusion h)
  | _ :: _, [], _, h, _ => False.elim (Nat.noConfusion h)
  | _ :: _, _ :: _, [], _, h => False.elim (Nat.noConfusion h)
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    have ih := hammingDist_triangle as bs cs
      (Nat.succ.inj h1) (Nat.succ.inj h2)
    have hbit := bit_diff_triangle a b c
    show (if decide (a = c) then 0 else 1) + hammingDist as cs ≤
         ((if decide (a = b) then 0 else 1) + hammingDist as bs) +
         ((if decide (b = c) then 0 else 1) + hammingDist bs cs)
    have hsum := Nat.add_le_add hbit ih
    have hrearr :
        ((if decide (a = b) then 0 else 1) + (if decide (b = c) then 0 else 1)) +
          (hammingDist as bs + hammingDist bs cs) =
        ((if decide (a = b) then 0 else 1) + hammingDist as bs) +
          ((if decide (b = c) then 0 else 1) + hammingDist bs cs) := by
      rw [Nat.add_assoc, Nat.add_left_comm (if decide (b = c) then 0 else 1) (hammingDist as bs),
          ← Nat.add_assoc, ← Nat.add_assoc]
    rw [hrearr] at hsum
    exact hsum

/-- EC02 Theorem: Hard-decoding Hamming error-correction guarantee (`2*t < dMin` + `dHy ≤ t`
    + triangle inequality `dMin ≤ dHy + dHc` strictly implies `dHy < dHc`). -/
theorem ec02_hard_decoding_hamming_cert (dMin t dHy dHc : Nat) :
    Ec02HardHammingSpec dMin t dHy dHc := by
  intro _ h2t hle htri
  have h2hy : 2 * dHy ≤ 2 * t := Nat.mul_le_mul_left 2 hle
  have h2hy_lt : dHy + dHy < dMin := by
    have hmul2 : dHy + dHy = 2 * dHy := by
      have h1 : 2 * dHy = dHy + (dHy + 0) := by
        rw [Nat.succ_mul, Nat.succ_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      rw [h1, Nat.add_zero]
    rw [hmul2]
    exact Nat.lt_of_le_of_lt h2hy h2t
  have hlt_sum : dHy + dHy < dHy + dHc := Nat.lt_of_lt_of_le h2hy_lt htri
  exact Nat.lt_of_add_lt_add_left hlt_sum

/-- Decidable `ec02CheckHardCert` soundness theorem. -/
theorem ec02_hard_cert_bool_sound (dMin t dHy dHc : Nat)
    (h : ec02CheckHardCert dMin t dHy = true) (htri : dMin ≤ dHy + dHc) :
    dHy < dHc := by
  have h12 := bool_and_left h
  have hdHy : dHy ≤ t := decide_eq_true_iff.mp (bool_and_right h)
  have hdMin : 1 ≤ dMin := decide_eq_true_iff.mp (bool_and_left h12)
  have h2t : 2 * t < dMin := decide_eq_true_iff.mp (bool_and_right h12)
  exact ec02_hard_decoding_hamming_cert dMin t dHy dHc hdMin h2t hdHy htri

/-- Helper: If `isSortedRatQ (r :: rs) = true` and `eps < r`, then `maxFlipsAtRadius eps (r :: rs) = 0`. -/
private theorem maxFlips_zero_of_lt_head (eps : RatQ) :
    ∀ (r : RatQ) (rs : List RatQ),
      isSortedRatQ (r :: rs) = true → RatQ.lt eps r → maxFlipsAtRadius eps (r :: rs) = 0
  | r, [], _, hlt => by
    show (if RatQ.bltRat eps r then 0 else 1) + 0 = 0
    rw [(RatQ.bltRat_iff eps r).mpr hlt]
    rfl
  | r, r2 :: rs', hsort, hlt => by
    have hr12 : RatQ.le r r2 := (RatQ.bleRat_iff r r2).mp (bool_and_left hsort)
    have hsort' : isSortedRatQ (r2 :: rs') = true := bool_and_right hsort
    have hlt2 : RatQ.lt eps r2 := ratq_lt_of_lt_of_le hlt hr12
    have ih := maxFlips_zero_of_lt_head eps r2 rs' hsort' hlt2
    show (if RatQ.bltRat eps r then 0 else 1) + maxFlipsAtRadius eps (r2 :: rs') = 0
    rw [(RatQ.bltRat_iff eps r).mpr hlt, ih]
    rfl

/-- Helper: Tail of a sorted list is sorted. -/
private theorem isSortedRatQ_tail :
    ∀ (r : RatQ) (rs : List RatQ), isSortedRatQ (r :: rs) = true → isSortedRatQ rs = true
  | _, [], _ => rfl
  | _, _ :: _, h => bool_and_right h

/-- Core inductive order-statistic flip bound: on any sorted list `rs`, if `t < rs.length`
    and `eps < nthRadius t rs`, then `maxFlipsAtRadius eps rs ≤ t`. -/
theorem maxFlips_le_of_sorted_lt_nth (eps : RatQ) :
    ∀ (t : Nat) (rs : List RatQ),
      isSortedRatQ rs = true → t < rs.length → RatQ.lt eps (nthRadius t rs) →
      maxFlipsAtRadius eps rs ≤ t
  | _, [], _, hlen, _ => False.elim (Nat.not_lt_zero _ hlen)
  | 0, r :: rs, hsort, _, hlt => by
    have hz := maxFlips_zero_of_lt_head eps r rs hsort hlt
    rw [hz]
    exact Nat.le_refl 0
  | t + 1, r :: rs, hsort, hlen, hlt => by
    have ih := maxFlips_le_of_sorted_lt_nth eps t rs
      (isSortedRatQ_tail r rs hsort) (Nat.lt_of_succ_lt_succ hlen) hlt
    show (if RatQ.bltRat eps r then 0 else 1) + maxFlipsAtRadius eps rs ≤ t + 1
    cases RatQ.bltRat eps r with
    | true =>
      show 0 + maxFlipsAtRadius eps rs ≤ t + 1
      rw [Nat.zero_add]
      exact Nat.le_trans ih (Nat.le_succ t)
    | false =>
      show 1 + maxFlipsAtRadius eps rs ≤ t + 1
      rw [Nat.add_comm]
      exact Nat.add_le_add_right ih 1

/-- EC03 Theorem: Order-statistic certified radius `R_hard = r_{(t+1)}` bounds flipped bits `≤ t`. -/
theorem ec03_order_stat_radius_bound (dMin : Nat) (eps : RatQ) (sortedRadii : List RatQ)
    (h : ec03CheckOrderStatRadius dMin eps sortedRadii = true) :
    Ec03OrderStatRadiusSpec (maxFlipsAtRadius eps sortedRadii) (hardFlipBudget dMin) := by
  have h1234 := bool_and_left h
  have hlt : RatQ.lt eps (nthRadius (hardFlipBudget dMin) sortedRadii) :=
    (RatQ.bltRat_iff eps (nthRadius (hardFlipBudget dMin) sortedRadii)).mp (bool_and_right h)
  have h123 := bool_and_left h1234
  have h12 := bool_and_left h123
  have hlen : hardFlipBudget dMin < sortedRadii.length :=
    decide_eq_true_iff.mp (bool_and_right h123)
  have hsort : isSortedRatQ sortedRadii = true := bool_and_right h12
  exact maxFlips_le_of_sorted_lt_nth eps (hardFlipBudget dMin) sortedRadii hsort hlen hlt

/-- Helper: `2 * ((dMin - 1) / 2) < dMin` for every `1 ≤ dMin`. -/
theorem two_mul_hardFlipBudget_lt (dMin : Nat) (hd : 1 ≤ dMin) :
    2 * hardFlipBudget dMin < dMin := by
  cases dMin with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hd)
  | succ k =>
    show 2 * (k / 2) < k + 1
    exact Nat.lt_succ_of_le (Nat.mul_div_le k 2)

/-- EC06 Theorem: ECOC with `dMin >= 3` strictly generalizes One-Hot (`dOnehot = 2 -> t = 0` vs `t >= 1`). -/
theorem ec06_ecoc_strictly_generalizes_onehot (dOnehot dEcoc : Nat) :
    Ec06OneHotGenSpec dOnehot dEcoc := by
  intro hoh hec
  refine ⟨?_, ?_⟩
  · subst hoh
    rfl
  · have h2 : 2 ≤ dEcoc - 1 := Nat.le_sub_of_add_le hec
    have hdiv : 2 / 2 ≤ (dEcoc - 1) / 2 := Nat.div_le_div_right h2
    exact hdiv

/-- Pillar P2 Aggregate Safety Theorem. -/
theorem p2_all_safe (dMin dOnehot dHc : Nat) (eps : RatQ) (sortedRadii : List RatQ)
    (hEc03 : ec03CheckOrderStatRadius dMin eps sortedRadii = true)
    (hOnehot : dOnehot = 2) (hEcocGe3 : 3 ≤ dMin)
    (htri : dMin ≤ maxFlipsAtRadius eps sortedRadii + dHc) :
    maxFlipsAtRadius eps sortedRadii < dHc ∧
    Ec03OrderStatRadiusSpec (maxFlipsAtRadius eps sortedRadii) (hardFlipBudget dMin) ∧
    ((dOnehot - 1) / 2 = 0 ∧ 1 ≤ (dMin - 1) / 2) := by
  have hflips := ec03_order_stat_radius_bound dMin eps sortedRadii hEc03
  have hd1 : 1 ≤ dMin := Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (Nat.le_succ 2) hEcocGe3)
  have h2t := two_mul_hardFlipBudget_lt dMin hd1
  have hlt := ec02_hard_decoding_hamming_cert dMin (hardFlipBudget dMin)
    (maxFlipsAtRadius eps sortedRadii) dHc hd1 h2t hflips htri
  exact ⟨hlt, hflips, ec06_ecoc_strictly_generalizes_onehot dOnehot dMin hOnehot hEcocGe3⟩

end EcocCert.Proofs.HardDecoding
