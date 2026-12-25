/-
  EcocCert.Spec.SoftDecoding — Tier-2 Pillar P3: ECOC-SD Exact `RatInterval` Pairwise
  Soft-Decoding Margin Certification & Soft-Over-Hard Dominance (EC04, EC05).
-/
import Vendor.ConstellationCoreSingle

namespace EcocCert.Spec.SoftDecoding

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.RatInterval

/-- Sum a list of exact `RatInterval.QInterval` enclosures via `RatInterval.add`. -/
def sumIntervals : List QInterval → QInterval
  | [] => RatInterval.singleton RatQ.zero
  | iv :: ivs => RatInterval.add iv (sumIntervals ivs)

/-- Sum a list of exact `RatQ` scalars via `RatQ.add`. -/
def sumRatQList : List RatQ → RatQ
  | [] => RatQ.zero
  | x :: xs => RatQ.add x (sumRatQList xs)

/-- Orient a score interval by target codeword bit (`+1` keeps `iv`, `-1` negates via `RatInterval.neg`). -/
def orientInterval (bit : Int) (iv : QInterval) : QInterval :=
  if decide (bit = 1) then iv else RatInterval.neg iv

/-- Orient a scalar score by target codeword bit (`+1` keeps `s`, `-1` negates via `RatQ.neg`). -/
def orientScore (bit : Int) (s : RatQ) : RatQ :=
  if decide (bit = 1) then s else RatQ.neg s

/-- Extract oriented intervals on the disagreeing coordinates `S_{y,c} = {j : wY_j ≠ wC_j}`. -/
def disagreeIntervals : List Int → List Int → List QInterval → List QInterval
  | [], _, _ => []
  | y :: ys, cs, ivs =>
    match cs with
    | [] => []
    | c :: cs' =>
      match ivs with
      | [] => []
      | iv :: ivs' =>
        if decide (y = c) then disagreeIntervals ys cs' ivs'
        else orientInterval y iv :: disagreeIntervals ys cs' ivs'

/-- Extract oriented scalar scores on the disagreeing coordinates `S_{y,c}`. -/
def disagreeScores : List Int → List Int → List RatQ → List RatQ
  | [], _, _ => []
  | y :: ys, cs, ss =>
    match cs with
    | [] => []
    | c :: cs' =>
      match ss with
      | [] => []
      | s :: ss' =>
        if decide (y = c) then disagreeScores ys cs' ss'
        else orientScore y s :: disagreeScores ys cs' ss'

/-- Exact soft-decoding interval enclosure over a list of oriented per-bit intervals. -/
def softMarginInterval (ivs : List QInterval) : QInterval :=
  sumIntervals ivs

/-- Decidable EC04 soft-decoding gate: certified iff `0 < (softMarginInterval ivs).lo`. -/
def ec04CheckSoftCert (ivs : List QInterval) : Bool :=
  RatQ.bltRat RatQ.zero (softMarginInterval ivs).lo

/-- Buggy EC04 mutant (W4): checks upper bound `0 < (softMarginInterval ivs).hi` instead of lower bound. -/
def ec04CheckSoftCertBuggy (ivs : List QInterval) : Bool :=
  RatQ.bltRat RatQ.zero (softMarginInterval ivs).hi

/-- Count oriented bits whose lower bound is non-positive (weak/flipped coordinates). -/
def countWeakLowerBits : List QInterval → Nat
  | [] => 0
  | iv :: ivs => (if RatQ.bleRat iv.lo RatQ.zero then 1 else 0) + countWeakLowerBits ivs

/-- Decidable EC05 soft-over-hard dominance gate: soft cert passes even when weak/flipped bits `> t`. -/
def ec05CheckSoftOverHard (dMin : Nat) (ivs : List QInterval) : Bool :=
  decide ((dMin - 1) / 2 < countWeakLowerBits ivs) && ec04CheckSoftCert ivs

/-- Hard-only ECOC decoder certificate (W5 baseline): certifies iff weak/flipped bits `≤ floor((dMin - 1) / 2)`. -/
def ec05HardOnlyCert (dMin : Nat) (ivs : List QInterval) : Bool :=
  decide (countWeakLowerBits ivs ≤ (dMin - 1) / 2)

end EcocCert.Spec.SoftDecoding
