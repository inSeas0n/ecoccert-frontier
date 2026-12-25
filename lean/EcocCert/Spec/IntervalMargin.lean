/-
  EcocCert.Spec.IntervalMargin — Tier-2 Pillar P1: Flagship ConstellationCore v1.7.0
  Pillar 13 `RatInterval` + zero-axiom `RatQ.mkNorm` Outward FP Interval Models (EC01, EC07).
-/
import Vendor.ConstellationCoreSingle

namespace EcocCert.Spec.IntervalMargin

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.RatInterval

/-- Normalized exact rational constructor delegating to zero-axiom `ConstellationCore.RatQ.mkNorm`. -/
def mkRat (n : Int) (d : Nat) : RatQ :=
  RatQ.mkNorm n d

/-- Constructive `QInterval` builder returning `Option QInterval` when `lo ≤ hi`. -/
def mkIntervalOpt (lo hi : RatQ) : Option QInterval :=
  if h : RatQ.le lo hi then some ⟨lo, hi, h⟩ else none

/-- Decidable EC01 check: verifies valid endpoints, membership `aX ∈ [aLo, aHi]`, `bX ∈ [bLo, bHi]`, and `0 ≤ pad`. -/
def ec01CheckOps (aLo aHi aX bLo bHi bX pad : RatQ) : Bool :=
  RatQ.bleRat aLo aX && RatQ.bleRat aX aHi &&
  RatQ.bleRat bLo bX && RatQ.bleRat bX bHi &&
  RatQ.bleRat RatQ.zero pad

/-- Buggy EC01 mutant (W1): omits `0 ≤ pad`, allowing inward negative padding that invalidates enclosures. -/
def ec01CheckOpsBuggy (aLo aHi aX bLo bHi bX _pad : RatQ) : Bool :=
  RatQ.bleRat aLo aX && RatQ.bleRat aX aHi &&
  RatQ.bleRat bLo bX && RatQ.bleRat bX bHi

/-- Outward floating-point error interval `[sFp - epsPad, sFp + epsPad]` via `RatInterval.widenPad`. -/
def fpOutwardInterval (sFp epsPad : RatQ) (hpad : RatQ.le RatQ.zero epsPad) : QInterval :=
  RatInterval.widenPad (RatInterval.singleton sFp) epsPad hpad

/-- Decidable EC07 outward IEEE-754 certification gate: requires `0 ≤ epsFp ≤ epsPad` and `0 < sFp - epsPad`. -/
def ec07CheckFpGate (sFp epsFp epsPad : RatQ) : Bool :=
  RatQ.bleRat RatQ.zero epsFp &&
  RatQ.bleRat epsFp epsPad &&
  RatQ.bltRat RatQ.zero (RatQ.sub sFp epsPad)

/-- Buggy EC07 mutant (W7): omits outward `epsPad` widening and trusts raw `0 < sFp`. -/
def ec07CheckFpGateBuggy (sFp epsFp _epsPad : RatQ) : Bool :=
  RatQ.bleRat RatQ.zero epsFp &&
  RatQ.bltRat RatQ.zero sFp

end EcocCert.Spec.IntervalMargin
