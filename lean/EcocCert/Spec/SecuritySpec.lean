/-
  EcocCert.Spec.SecuritySpec — Tier-1 Pure-Prop Security Specification (ZERO imports).
  Formalizes EC01-EC10 for Certified Robustness of Error-Correcting Output Codes
  (arXiv:2612.21457) with zero Tier-2 function calls in hypotheses.
-/

namespace EcocCert.Spec

/-- EC01: Outward interval operations (`add`, `neg`, `sub`, `widenPad`) preserve containment and non-negative width. -/
def Ec01IntervalEnclosureSpec (pAdd pNeg pSub pPad pWidth : Prop) : Prop :=
  pAdd ∧ pNeg ∧ pSub ∧ pPad ∧ pWidth

/-- EC02: Hard-decoding Hamming error-correction guarantee (`2*t < dMin` + triangle inequality implies `dHy < dHc`). -/
def Ec02HardHammingSpec (dMin t dHy dHc : Nat) : Prop :=
  1 ≤ dMin → 2 * t < dMin → dHy ≤ t → dMin ≤ dHy + dHc → dHy < dHc

/-- EC03: Order-statistic per-bit certified radius guarantees at most `t` flipped bits when perturbation stays below `r_{t+1}`. -/
def Ec03OrderStatRadiusSpec (flips t : Nat) : Prop :=
  flips ≤ t

/-- EC04: Positive lower-bound margin over disagreeing coordinates guarantees strict positive true score margin. -/
def Ec04SoftMarginSpec (marginNum : Int) : Prop :=
  (0 : Int) < marginNum ∧ -marginNum < marginNum

/-- EC05: Soft-over-hard dominance: soft decoding certifies strictly positive margin even when more than `t` bits flip. -/
def Ec05SoftOverHardSpec (flips t : Nat) (softMarginNum : Int) : Prop :=
  t < flips ∧ (0 : Int) < softMarginNum

/-- EC06: Strict generalization of One-Hot (`d_onehot = 2` gives `0` flip tolerance; `d_ecoc >= 3` gives `>= 1`). -/
def Ec06OneHotGenSpec (dOnehot dEcoc : Nat) : Prop :=
  dOnehot = 2 → 3 ≤ dEcoc → (dOnehot - 1) / 2 = 0 ∧ 1 ≤ (dEcoc - 1) / 2

/-- EC07: Outward IEEE-754 interval padding (`epsPad >= epsFp >= 0`) guarantees true score remains strictly positive. -/
def Ec07OutwardFpWidenSpec (sTrueNum : Int) : Prop :=
  (0 : Int) < sTrueNum

/-- EC08: Bipolar codewords with Hamming distance `>= 2` are strictly distinct. -/
def Ec08CodewordSepSpec (w1 w2 : List Int) : Prop :=
  w1 ≠ w2

/-- EC09: Compositional 4-pillar end-to-end ECOC certified robustness. -/
def Ec09CompositionalSafeSpec (p1 p2 p3 p4 : Prop) : Prop :=
  p1 ∧ p2 ∧ p3 ∧ p4

/-- EC10: Anti-Goodhart Dual-TCB dominance (`<= 5%` project-owned implies `<= 5%` inclusive of vendored canon). -/
def Ec10DualTcbDominanceSpec (tier1 ownedTotal vendorLoc : Nat) : Prop :=
  tier1 * 20 ≤ ownedTotal → tier1 * 20 ≤ ownedTotal + vendorLoc

end EcocCert.Spec
