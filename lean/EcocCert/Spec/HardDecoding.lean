/-
  EcocCert.Spec.HardDecoding — Tier-2 Pillar P2: ECOC-HD Hamming Error Correction,
  Order-Statistic Per-Bit Certified Radius R_hard = r_{(t+1)}, and One-Hot Generalization
  (EC02, EC03, EC06).
-/
import Vendor.ConstellationCoreSingle

namespace EcocCert.Spec.HardDecoding

open ConstellationCore
open ConstellationCore.RatQ

/-- Exact Hamming distance between two bipolar codeword lists (single-argument recursion). -/
def hammingDist : List Int → List Int → Nat
  | [], _ => 0
  | x :: xs, ys =>
    match ys with
    | [] => 0
    | y :: ys' => (if decide (x = y) then 0 else 1) + hammingDist xs ys'

/-- Maximum bit-flip correction budget `t = floor((d_min - 1) / 2)`. -/
def hardFlipBudget (dMin : Nat) : Nat :=
  (dMin - 1) / 2

/-- Decidable EC02 hard-decoding certificate check: `1 ≤ dMin`, `2 * t < dMin`, and `dHy ≤ t`. -/
def ec02CheckHardCert (dMin t dHy : Nat) : Bool :=
  decide (1 ≤ dMin) && decide (2 * t < dMin) && decide (dHy ≤ t)

/-- Buggy EC02 mutant (W2): uses weak `2 * t ≤ dMin`, admitting ties `dHy = dHc = dMin / 2`. -/
def ec02CheckHardCertBuggy (dMin t dHy : Nat) : Bool :=
  decide (1 ≤ dMin) && decide (2 * t ≤ dMin) && decide (dHy ≤ t)

/-- Decidable non-decreasing sortedness predicate on a list of per-bit certified radii. -/
def isSortedRatQ : List RatQ → Bool
  | [] => true
  | x :: xs =>
    match xs with
    | [] => true
    | y :: ys => RatQ.bleRat x y && isSortedRatQ (y :: ys)

/-- Worst-case number of bits that can flip at perturbation radius `eps` (bits with `r_j ≤ eps`). -/
def maxFlipsAtRadius (eps : RatQ) : List RatQ → Nat
  | [] => 0
  | r :: rs => (if RatQ.bltRat eps r then 0 else 1) + maxFlipsAtRadius eps rs

/-- Extract the `(k)`-th radius (0-indexed) from a list of radii, or `RatQ.zero` if out of range. -/
def nthRadius : Nat → List RatQ → RatQ
  | _, [] => RatQ.zero
  | 0, r :: _ => r
  | k + 1, _ :: rs => nthRadius k rs

/-- Certified ECOC-HD radius `R_hard = r_{(t+1)}` (0-indexed position `t` in sorted per-bit radii). -/
def certifiedHardRadius (dMin : Nat) (sortedRadii : List RatQ) : RatQ :=
  nthRadius (hardFlipBudget dMin) sortedRadii

/-- Decidable EC03 order-statistic certificate: `isSorted`, `t < len`, `0 ≤ eps < r_{(t+1)}`. -/
def ec03CheckOrderStatRadius (dMin : Nat) (eps : RatQ) (sortedRadii : List RatQ) : Bool :=
  let t := hardFlipBudget dMin
  decide (1 ≤ dMin) &&
  isSortedRatQ sortedRadii &&
  decide (t < sortedRadii.length) &&
  RatQ.bleRat RatQ.zero eps &&
  RatQ.bltRat eps (nthRadius t sortedRadii)

/-- Buggy EC03 mutant (W3): checks `eps < r_{(t+2)}` instead of `eps < r_{(t+1)}`, allowing `t+1` flips. -/
def ec03CheckOrderStatRadiusBuggy (dMin : Nat) (eps : RatQ) (sortedRadii : List RatQ) : Bool :=
  let t := hardFlipBudget dMin
  decide (1 ≤ dMin) &&
  isSortedRatQ sortedRadii &&
  decide (t + 1 < sortedRadii.length) &&
  RatQ.bleRat RatQ.zero eps &&
  RatQ.bltRat eps (nthRadius (t + 1) sortedRadii)

/-- Decidable EC06 comparison: verifies `dOnehot = 2` (`t = 0`) vs `3 ≤ dEcoc` (`t ≥ 1`). -/
def ec06CheckOneHotGen (dOnehot dEcoc : Nat) : Bool :=
  decide (dOnehot = 2) && decide (3 ≤ dEcoc) &&
  decide (hardFlipBudget dOnehot = 0) && decide (1 ≤ hardFlipBudget dEcoc)

/-- Buggy EC06 mutant (W6): erroneously claims `d_min / 2` bit-flip tolerance (allowing 1 flip on One-Hot). -/
def ec06BuggyBudget (dMin : Nat) : Nat :=
  dMin / 2

def ec06CheckOneHotBuggy (dOnehot tFlips : Nat) : Bool :=
  decide (tFlips ≤ ec06BuggyBudget dOnehot)

end EcocCert.Spec.HardDecoding
