/-
  EcocCert.Proofs.IntervalMargin — Pillar P1 Proofs: Flagship ConstellationCore v1.7.0
  Pillar 13 `RatInterval` + zero-axiom `RatQ.mkNorm` Outward FP Rounding Soundness (EC01, EC07).
  Strictly Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import EcocCert.Spec.SecuritySpec
import EcocCert.Spec.IntervalMargin

namespace EcocCert.Proofs.IntervalMargin

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.RatInterval
open ConstellationCore.CertComb
open EcocCert.Spec
open EcocCert.Spec.IntervalMargin

/-- Helper: `RatQ.lt a b` and `RatQ.le b c` imply `RatQ.lt a c` (0 Classical.choice). -/
theorem ratq_lt_of_lt_of_le {a b c : RatQ} (hab : RatQ.lt a b) (hbc : RatQ.le b c) :
    RatQ.lt a c := by
  have h1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right hab (RatQ.den_int_pos c)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    RatQ.int_mul_le_mul_of_nonneg_right hbc (RatQ.den_int_nonneg a)
  have hswap1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  rw [hswap1] at h1
  have h3 : a.num * (b.den : Int) * (c.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.lt_of_lt_of_le h1 h2
  have hswapL : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hswapR : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  rw [hswapL, hswapR] at h3
  exact RatQ.int_lt_of_mul_lt_mul_right h3 (RatQ.den_int_pos b)

/-- Helper: `RatQ.le a b` and `RatQ.lt b c` imply `RatQ.lt a c` (0 Classical.choice). -/
theorem ratq_lt_of_le_of_lt {a b c : RatQ} (hab : RatQ.le a b) (hbc : RatQ.lt b c) :
    RatQ.lt a c := by
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    RatQ.int_mul_le_mul_of_nonneg_right hab (RatQ.den_int_nonneg c)
  have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc (RatQ.den_int_pos a)
  have hswap1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  rw [hswap1] at h1
  have h3 : a.num * (b.den : Int) * (c.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.lt_of_le_of_lt h1 h2
  have hswapL : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hswapR : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  rw [hswapL, hswapR] at h3
  exact RatQ.int_lt_of_mul_lt_mul_right h3 (RatQ.den_int_pos b)

/-- Helper: `RatQ.lt RatQ.zero x` implies `0 < x.num`. -/
theorem ratq_zero_lt_iff_num_pos (x : RatQ) : RatQ.lt RatQ.zero x ↔ (0 : Int) < x.num := by
  show (0 : Int) * (x.den : Int) < x.num * (1 : Int) ↔ (0 : Int) < x.num
  rw [Int.zero_mul, Int.mul_one]

/-- EC01 Flagship Theorem: Pillar 13 `RatInterval` operations (`add`, `neg`, `sub`, `widenPad`)
    preserve containment and non-negative width universally. -/
theorem ec01_ratinterval_ops_sound
    (ivA ivB : QInterval) (x y pad : RatQ)
    (hx : RatInterval.contains ivA x) (hy : RatInterval.contains ivB y)
    (hpad : RatQ.le RatQ.zero pad) :
    Ec01IntervalEnclosureSpec
      (RatInterval.contains (RatInterval.add ivA ivB) (RatQ.add x y))
      (RatInterval.contains (RatInterval.neg ivA) (RatQ.neg x))
      (RatInterval.contains (RatInterval.sub ivA ivB) (RatQ.sub x y))
      (RatInterval.contains (RatInterval.widenPad ivA pad hpad) x)
      (RatQ.le RatQ.zero (RatInterval.width (RatInterval.widenPad ivA pad hpad))) :=
  ⟨RatInterval.add_contains hx hy,
   RatInterval.neg_contains hx,
   RatInterval.sub_contains hx hy,
   RatInterval.widenPad_contains ivA pad hpad hx,
   RatInterval.width_nonneg (RatInterval.widenPad ivA pad hpad)⟩

/-- Zero-axiom `RatQ.mkNorm` preserves `RatInterval.contains` across equivalent fractions. -/
theorem ec01_mknorm_preserves_contains (iv : QInterval) (n : Int) (d : Nat) (hd : 0 < d)
    (h : RatInterval.contains iv ⟨n, d, hd⟩) :
    RatInterval.contains iv (mkRat n d) := by
  have heqv : RatQ.eqv (mkRat n d) ⟨n, d, hd⟩ := RatQ.mkNorm_eqv n d hd
  exact ⟨RatQ.le_trans h.1 (RatQ.le_of_eqv (RatQ.eqv_symm heqv)),
         RatQ.le_trans (RatQ.le_of_eqv heqv) h.2⟩

/-- Decidable `ec01CheckOps` soundness lifting into Pillar 13 `RatInterval` enclosures. -/
theorem ec01_check_ops_bool_sound
    (aLo aHi aX bLo bHi bX pad : RatQ)
    (h : ec01CheckOps aLo aHi aX bLo bHi bX pad = true) :
    ∃ (ivA ivB : QInterval) (hpad : RatQ.le RatQ.zero pad),
      RatInterval.contains (RatInterval.add ivA ivB) (RatQ.add aX bX) ∧
      RatInterval.contains (RatInterval.widenPad ivA pad hpad) aX := by
  have h1234 := bool_and_left h
  have hpad : RatQ.le RatQ.zero pad := (RatQ.bleRat_iff RatQ.zero pad).mp (bool_and_right h)
  have h123 := bool_and_left h1234
  have hbHi : RatQ.le bX bHi := (RatQ.bleRat_iff bX bHi).mp (bool_and_right h1234)
  have h12 := bool_and_left h123
  have hbLo : RatQ.le bLo bX := (RatQ.bleRat_iff bLo bX).mp (bool_and_right h123)
  have haLo : RatQ.le aLo aX := (RatQ.bleRat_iff aLo aX).mp (bool_and_left h12)
  have haHi : RatQ.le aX aHi := (RatQ.bleRat_iff aX aHi).mp (bool_and_right h12)
  refine ⟨⟨aLo, aHi, RatQ.le_trans haLo haHi⟩, ⟨bLo, bHi, RatQ.le_trans hbLo hbHi⟩, hpad, ?_, ?_⟩
  · exact RatInterval.add_contains ⟨haLo, haHi⟩ ⟨hbLo, hbHi⟩
  · exact RatInterval.widenPad_contains ⟨aLo, aHi, RatQ.le_trans haLo haHi⟩ pad hpad ⟨haLo, haHi⟩

/-- EC07 Theorem: Outward IEEE-754 interval rounding via `RatInterval.widenPad` guarantees
    that whenever `epsFp ≤ epsPad`, `sTrue ∈ [sFp - epsFp, sFp + epsFp]`, and `0 < sFp - epsPad`,
    the true exact score `sTrue` is strictly positive (`0` false positives). -/
theorem ec07_outward_fp_widenpad_sound
    (sTrue sFp epsFp epsPad : RatQ)
    (hepsFp : RatQ.le RatQ.zero epsFp)
    (hpadGe : RatQ.le epsFp epsPad)
    (hTrueIn : RatInterval.contains (fpOutwardInterval sFp epsFp hepsFp) sTrue)
    (hPos : RatQ.lt RatQ.zero (RatQ.sub sFp epsPad)) :
    Ec07OutwardFpWidenSpec sTrue.num := by
  have hpadPos : RatQ.le RatQ.zero epsPad := RatQ.le_trans hepsFp hpadGe
  have hLoMono : RatQ.le (RatQ.sub sFp epsPad) (RatQ.sub sFp epsFp) :=
    RatQ.add_le_add (RatQ.le_refl sFp) (RatQ.neg_le_neg hpadGe)
  have hHiMono : RatQ.le (RatQ.add sFp epsFp) (RatQ.add sFp epsPad) :=
    RatQ.add_le_add (RatQ.le_refl sFp) hpadGe
  have hSub : RatInterval.subset (fpOutwardInterval sFp epsFp hepsFp)
                                 (fpOutwardInterval sFp epsPad hpadPos) :=
    ⟨hLoMono, hHiMono⟩
  have hInWide : RatInterval.contains (fpOutwardInterval sFp epsPad hpadPos) sTrue :=
    RatInterval.contains_of_subset hSub hTrueIn
  have hZeroLtTrue : RatQ.lt RatQ.zero sTrue :=
    ratq_lt_of_lt_of_le hPos hInWide.1
  exact (ratq_zero_lt_iff_num_pos sTrue).mp hZeroLtTrue

/-- Decidable `ec07CheckFpGate` soundness theorem. -/
theorem ec07_fp_gate_bool_sound
    (sTrue sFp epsFp epsPad : RatQ)
    (hGate : ec07CheckFpGate sFp epsFp epsPad = true)
    (hTrueLo : RatQ.le (RatQ.sub sFp epsFp) sTrue)
    (hTrueHi : RatQ.le sTrue (RatQ.add sFp epsFp)) :
    Ec07OutwardFpWidenSpec sTrue.num := by
  have h12 := bool_and_left hGate
  have hPos : RatQ.lt RatQ.zero (RatQ.sub sFp epsPad) :=
    (RatQ.bltRat_iff RatQ.zero (RatQ.sub sFp epsPad)).mp (bool_and_right hGate)
  have hepsFp : RatQ.le RatQ.zero epsFp :=
    (RatQ.bleRat_iff RatQ.zero epsFp).mp (bool_and_left h12)
  have hpadGe : RatQ.le epsFp epsPad :=
    (RatQ.bleRat_iff epsFp epsPad).mp (bool_and_right h12)
  exact ec07_outward_fp_widenpad_sound sTrue sFp epsFp epsPad hepsFp hpadGe
    ⟨hTrueLo, hTrueHi⟩ hPos

/-- Pillar P1 Aggregate Safety Theorem. -/
theorem p1_all_safe
    (ivA ivB : QInterval) (x y pad sTrue sFp epsFp epsPad : RatQ)
    (hx : RatInterval.contains ivA x) (hy : RatInterval.contains ivB y)
    (hpad : RatQ.le RatQ.zero pad)
    (hepsFp : RatQ.le RatQ.zero epsFp) (hpadGe : RatQ.le epsFp epsPad)
    (hTrueIn : RatInterval.contains (fpOutwardInterval sFp epsFp hepsFp) sTrue)
    (hPos : RatQ.lt RatQ.zero (RatQ.sub sFp epsPad)) :
    Ec01IntervalEnclosureSpec
      (RatInterval.contains (RatInterval.add ivA ivB) (RatQ.add x y))
      (RatInterval.contains (RatInterval.neg ivA) (RatQ.neg x))
      (RatInterval.contains (RatInterval.sub ivA ivB) (RatQ.sub x y))
      (RatInterval.contains (RatInterval.widenPad ivA pad hpad) x)
      (RatQ.le RatQ.zero (RatInterval.width (RatInterval.widenPad ivA pad hpad))) ∧
    Ec07OutwardFpWidenSpec sTrue.num :=
  ⟨ec01_ratinterval_ops_sound ivA ivB x y pad hx hy hpad,
   ec07_outward_fp_widenpad_sound sTrue sFp epsFp epsPad hepsFp hpadGe hTrueIn hPos⟩

end EcocCert.Proofs.IntervalMargin
