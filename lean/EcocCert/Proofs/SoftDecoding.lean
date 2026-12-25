/-
  EcocCert.Proofs.SoftDecoding — Pillar P3 Proofs: ECOC-SD Exact `RatInterval`
  Soft-Decoding Margin Certification (EC04) & Soft-Over-Hard Dominance (EC05).
  Strictly Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import EcocCert.Spec.SecuritySpec
import EcocCert.Spec.SoftDecoding
import EcocCert.Proofs.IntervalMargin

namespace EcocCert.Proofs.SoftDecoding

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.RatInterval
open ConstellationCore.CertComb
open EcocCert.Spec
open EcocCert.Spec.SoftDecoding
open EcocCert.Proofs.IntervalMargin

/-- Inductive containment of per-coordinate intervals across a list of scores (single-argument recursion, 0 Classical.choice). -/
def allContained : List QInterval → List RatQ → Prop
  | [], ss =>
    match ss with
    | [] => True
    | _ :: _ => False
  | iv :: ivs, ss =>
    match ss with
    | [] => False
    | s :: ss' => RatInterval.contains iv s ∧ allContained ivs ss'

/-- Inductive soundness of `sumIntervals` via Pillar 13 `RatInterval.add_contains`. -/
theorem sumIntervals_contains_sum :
    ∀ (ivs : List QInterval) (ss : List RatQ),
      allContained ivs ss →
      RatInterval.contains (sumIntervals ivs) (sumRatQList ss)
  | [], [] => fun _ => RatInterval.singleton_contains RatQ.zero
  | [], _ :: _ => fun h => False.elim h
  | _ :: _, [] => fun h => False.elim h
  | _ :: ivs, _ :: ss => fun ⟨hhead, htail⟩ =>
    RatInterval.add_contains hhead (sumIntervals_contains_sum ivs ss htail)

/-- Orientation by bipolar codeword bit preserves Pillar 13 `RatInterval.contains`. -/
theorem orientInterval_contains (bit : Int) (iv : QInterval) (s : RatQ)
    (h : RatInterval.contains iv s) :
    RatInterval.contains (orientInterval bit iv) (orientScore bit s) := by
  unfold orientInterval orientScore
  cases decide (bit = 1) with
  | true => exact h
  | false => exact RatInterval.neg_contains h

/-- `disagreeIntervals` preserves `allContained` across every disagreeing coordinate pair. -/
theorem disagreeIntervals_contained :
    ∀ (ys cs : List Int) (ivs : List QInterval) (ss : List RatQ),
      allContained ivs ss →
      allContained (disagreeIntervals ys cs ivs) (disagreeScores ys cs ss)
  | [], _, _, _ => fun _ => trivial
  | y :: ys, cs, ivs, ss =>
    match cs with
    | [] => fun _ => trivial
    | c :: cs' =>
      match ivs with
      | [] =>
        match ss with
        | [] => fun _ => trivial
        | _ :: _ => fun h => False.elim h
      | iv :: ivs' =>
        match ss with
        | [] => fun h => False.elim h
        | s :: ss' => fun ⟨hhead, htail⟩ => by
          show allContained
            (if decide (y = c) then disagreeIntervals ys cs' ivs'
             else orientInterval y iv :: disagreeIntervals ys cs' ivs')
            (if decide (y = c) then disagreeScores ys cs' ss'
             else orientScore y s :: disagreeScores ys cs' ss')
          cases decide (y = c) with
          | true => exact disagreeIntervals_contained ys cs' ivs' ss' htail
          | false =>
            exact ⟨orientInterval_contains y iv s hhead,
                   disagreeIntervals_contained ys cs' ivs' ss' htail⟩

/-- Helper: positive integer implies `-z < z`. -/
private theorem neg_lt_self_of_pos {z : Int} (h : (0 : Int) < z) : -z < z := by
  have hneg : -z < 0 := by
    have h0 := Int.neg_lt_neg h
    exact h0
  exact Int.lt_trans hneg h

/-- EC04 Flagship Theorem: Whenever the `RatInterval` lower bound of `softMarginInterval ivs`
    is strictly positive, the true oriented score sum `m = sumRatQList ss` satisfies
    `0 < m.num ∧ -m.num < m.num` (certifying `<M_y, s> > <M_c, s>` across the entire interval box). -/
theorem ec04_soft_decoding_ratinterval_margin
    (ivs : List QInterval) (ss : List RatQ)
    (hBox : allContained ivs ss)
    (hLoPos : RatQ.lt RatQ.zero (softMarginInterval ivs).lo) :
    Ec04SoftMarginSpec (sumRatQList ss).num := by
  have hIn : RatInterval.contains (softMarginInterval ivs) (sumRatQList ss) :=
    sumIntervals_contains_sum ivs ss hBox
  have hZeroLt : RatQ.lt RatQ.zero (sumRatQList ss) :=
    ratq_lt_of_lt_of_le hLoPos hIn.1
  have hPos : (0 : Int) < (sumRatQList ss).num :=
    (ratq_zero_lt_iff_num_pos (sumRatQList ss)).mp hZeroLt
  exact ⟨hPos, neg_lt_self_of_pos hPos⟩

/-- Decidable `ec04CheckSoftCert` soundness theorem. -/
theorem ec04_soft_cert_bool_sound
    (ivs : List QInterval) (ss : List RatQ)
    (hBox : allContained ivs ss)
    (hCheck : ec04CheckSoftCert ivs = true) :
    Ec04SoftMarginSpec (sumRatQList ss).num :=
  ec04_soft_decoding_ratinterval_margin ivs ss hBox
    ((RatQ.bltRat_iff RatQ.zero (softMarginInterval ivs).lo).mp hCheck)

/-- EC04 End-to-End Pairwise Disagreeing-Coordinate Theorem over full codewords `wY, wC`. -/
theorem ec04_pairwise_codeword_soft_cert
    (wY wC : List Int) (ivs : List QInterval) (ss : List RatQ)
    (hBox : allContained ivs ss)
    (hCheck : ec04CheckSoftCert (disagreeIntervals wY wC ivs) = true) :
    Ec04SoftMarginSpec (sumRatQList (disagreeScores wY wC ss)).num :=
  ec04_soft_cert_bool_sound
    (disagreeIntervals wY wC ivs)
    (disagreeScores wY wC ss)
    (disagreeIntervals_contained wY wC ivs ss hBox)
    hCheck

/-- EC05 Theorem: Whenever `ec05CheckSoftOverHard dMin ivs = true` and `ss ∈ ivs`,
    more than `floor((dMin - 1) / 2)` bits have non-positive lower bounds (breaking hard decoding)
    yet the exact soft margin stays strictly positive. -/
theorem ec05_soft_dominates_hard_weak_flips
    (dMin : Nat) (ivs : List QInterval) (ss : List RatQ)
    (hBox : allContained ivs ss)
    (hDom : ec05CheckSoftOverHard dMin ivs = true) :
    Ec05SoftOverHardSpec (countWeakLowerBits ivs) ((dMin - 1) / 2) (sumRatQList ss).num := by
  have hFlips : (dMin - 1) / 2 < countWeakLowerBits ivs :=
    decide_eq_true_iff.mp (bool_and_left hDom)
  have hSoft := ec04_soft_cert_bool_sound ivs ss hBox (bool_and_right hDom)
  exact ⟨hFlips, hSoft.1⟩

/-- Concrete witness `W5` proving soft-over-hard dominance (`dMin = 3 -> t = 1`, `2` flipped weak bits
    at `[-1/5, 0]`, `1` strong bit at `[9/10, 1]`, soft lower bound `= 1/2 > 0`). -/
def w5StrongIv : QInterval := ⟨⟨9, 10, by decide⟩, ⟨1, 1, by decide⟩, by decide⟩
def w5WeakIv : QInterval := ⟨⟨-1, 5, by decide⟩, ⟨0, 1, by decide⟩, by decide⟩
def w5Intervals : List QInterval := [w5StrongIv, w5WeakIv, w5WeakIv]

theorem ec05_concrete_soft_beats_hard :
    ec05CheckSoftOverHard 3 w5Intervals = true ∧ ec05HardOnlyCert 3 w5Intervals = false :=
  ⟨rfl, rfl⟩

/-- Pillar P3 Aggregate Safety Theorem. -/
theorem p3_all_safe
    (dMin : Nat) (ivs : List QInterval) (ss : List RatQ)
    (hBox : allContained ivs ss)
    (hDom : ec05CheckSoftOverHard dMin ivs = true) :
    Ec04SoftMarginSpec (sumRatQList ss).num ∧
    Ec05SoftOverHardSpec (countWeakLowerBits ivs) ((dMin - 1) / 2) (sumRatQList ss).num :=
  ⟨ec04_soft_cert_bool_sound ivs ss hBox (bool_and_right hDom),
   ec05_soft_dominates_hard_weak_flips dMin ivs ss hBox hDom⟩

end EcocCert.Proofs.SoftDecoding
