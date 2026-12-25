/-
  Challenge — Palomar Minimal-Import Headline Challenge Contract for `#94 EcocCert-Frontier`.
  Every anonymous `example` mirrors a headline theorem from `EcocCert.Proofs.*`,
  `EcocCert.Spec.VectorSchema`, and `EcocCert.BugInjection.All`, pinned 1:1 to
  `comparator.json` and `comparator/ecoc.json` (34 headline theorems across P1-P5 & W1-W8).
-/
import EcocCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.RatInterval
open ConstellationCore.LinAlg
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
open EcocCert.Proofs.Compositional
open EcocCert.BugInjection

/-- Challenge 1 (EC01): Pillar 13 `RatInterval` operations preserve containment & non-negative width. -/
example (ivA ivB : QInterval) (x y pad : RatQ)
    (hx : RatInterval.contains ivA x) (hy : RatInterval.contains ivB y)
    (hpad : RatQ.le RatQ.zero pad) :
    Ec01IntervalEnclosureSpec
      (RatInterval.contains (RatInterval.add ivA ivB) (RatQ.add x y))
      (RatInterval.contains (RatInterval.neg ivA) (RatQ.neg x))
      (RatInterval.contains (RatInterval.sub ivA ivB) (RatQ.sub x y))
      (RatInterval.contains (RatInterval.widenPad ivA pad hpad) x)
      (RatQ.le RatQ.zero (RatInterval.width (RatInterval.widenPad ivA pad hpad))) :=
  ec01_ratinterval_ops_sound ivA ivB x y pad hx hy hpad

/-- Challenge 2 (EC02): ECOC-HD Hamming error correction (`2*t < dMin` + triangle inequality). -/
example (dMin t dHy dHc : Nat) : Ec02HardHammingSpec dMin t dHy dHc :=
  ec02_hard_decoding_hamming_cert dMin t dHy dHc

/-- Challenge 3 (EC03): ECOC-HD order-statistic radius `R_hard = r_{(t+1)}` bounds flips `<= t`. -/
example (dMin : Nat) (eps : RatQ) (sortedRadii : List RatQ)
    (h : ec03CheckOrderStatRadius dMin eps sortedRadii = true) :
    Ec03OrderStatRadiusSpec (maxFlipsAtRadius eps sortedRadii) (hardFlipBudget dMin) :=
  ec03_order_stat_radius_bound dMin eps sortedRadii h

/-- Challenge 4 (EC04): ECOC-SD exact `RatInterval` soft margin certification. -/
example (ivs : List QInterval) (ss : List RatQ)
    (hBox : allContained ivs ss)
    (hLoPos : RatQ.lt RatQ.zero (softMarginInterval ivs).lo) :
    Ec04SoftMarginSpec (sumRatQList ss).num :=
  ec04_soft_decoding_ratinterval_margin ivs ss hBox hLoPos

/-- Challenge 5 (EC05): Soft-over-hard dominance on weak flipped coordinates. -/
example (dMin : Nat) (ivs : List QInterval) (ss : List RatQ)
    (hBox : allContained ivs ss)
    (hDom : ec05CheckSoftOverHard dMin ivs = true) :
    Ec05SoftOverHardSpec (countWeakLowerBits ivs) ((dMin - 1) / 2) (sumRatQList ss).num :=
  ec05_soft_dominates_hard_weak_flips dMin ivs ss hBox hDom

/-- Challenge 6 (EC06): Strict generalization of One-Hot (`d = 2 -> t = 0` vs `d >= 3 -> t >= 1`). -/
example (dOnehot dEcoc : Nat) : Ec06OneHotGenSpec dOnehot dEcoc :=
  ec06_ecoc_strictly_generalizes_onehot dOnehot dEcoc

/-- Challenge 7 (EC07): Outward IEEE-754 interval padding guarantees `0 < sTrue`. -/
example (sTrue sFp epsFp epsPad : RatQ)
    (hepsFp : RatQ.le RatQ.zero epsFp) (hpadGe : RatQ.le epsFp epsPad)
    (hTrueIn : RatInterval.contains (fpOutwardInterval sFp epsFp hepsFp) sTrue)
    (hPos : RatQ.lt RatQ.zero (RatQ.sub sFp epsPad)) :
    Ec07OutwardFpWidenSpec sTrue.num :=
  ec07_outward_fp_widenpad_sound sTrue sFp epsFp epsPad hepsFp hpadGe hTrueIn hPos

/-- Challenge 8 (EC08): Bipolar code matrix pairwise Hamming separation (`dMin >= 2`). -/
example (lenL dMin : Nat) (mat : List (List Int))
    (h : ec08CheckCodeMatrix lenL dMin mat = true) :
    2 ≤ dMin ∧
    (∀ w, w ∈ mat → isValidWordLen lenL w = true) ∧
    (∀ (i j : Nat) (hi : i < mat.length) (hj : j < mat.length),
      i < j → dMin ≤ hammingDist mat[i] mat[j] ∧ Ec08CodewordSepSpec mat[i] mat[j]) :=
  ec08_code_matrix_pairwise_sound lenL dMin mat h

/-- Challenge 9 (EC09 + LinAlg): Bipolar inner-product score margin identity. -/
example (wY wC s : List Int) (h1 : wY.length = wC.length) (h2 : wC.length = s.length) :
    dotIntList wY s - dotIntList wC s = sumInt (diffProdList wY wC s) :=
  p5_linalg_dot_margin_bridge wY wC s h1 h2

/-- Challenge 10 (EC10 + Master Crown): 8/8 BugCert disproofs + 128/128 parity + Dual-TCB dominance. -/
example (tier1 ownedTotal : Nat) (hTcb : tier1 * 20 ≤ ownedTotal) :
    (ec08CheckCodeMatrix 7 4 hadamard7Matrix = true ∧
     ec08CheckCodeMatrix 8 4 hadamard8Matrix = true ∧
     ec08CheckCodeMatrix 7 3 bch743Matrix = true ∧
     ec08CheckCodeMatrix 4 2 oneHot4Matrix = true) ∧
    (ec05CheckSoftOverHard 3 w5Intervals = true ∧ ec05HardOnlyCert 3 w5Intervals = false) ∧
    allSlotsPass ecBugSlotSummaries = true ∧
    allGoldenVectors.length = 128 ∧
    allParityMatch (toParityRows allGoldenVectors) = true ∧
    tier1 * 20 ≤ ownedTotal + VENDOR_CORE_V170_CODE_LOC :=
  p5_ecoc_master_crown tier1 ownedTotal hTcb

-- 34 Palomar Headline Axiom Pins (1:1 with comparator.json & comparator/ecoc.json)
/-- info: 'EcocCert.Proofs.IntervalMargin.ec01_ratinterval_ops_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.IntervalMargin.ec01_ratinterval_ops_sound

/-- info: 'EcocCert.Proofs.IntervalMargin.ec01_mknorm_preserves_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.IntervalMargin.ec01_mknorm_preserves_contains

/-- info: 'EcocCert.Proofs.IntervalMargin.ec01_check_ops_bool_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.IntervalMargin.ec01_check_ops_bool_sound

/-- info: 'EcocCert.Proofs.IntervalMargin.ec07_outward_fp_widenpad_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.IntervalMargin.ec07_outward_fp_widenpad_sound

/-- info: 'EcocCert.Proofs.IntervalMargin.ec07_fp_gate_bool_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.IntervalMargin.ec07_fp_gate_bool_sound

/-- info: 'EcocCert.Proofs.IntervalMargin.p1_all_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.IntervalMargin.p1_all_safe

/-- info: 'EcocCert.Proofs.HardDecoding.hammingDist_triangle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.HardDecoding.hammingDist_triangle

/-- info: 'EcocCert.Proofs.HardDecoding.ec02_hard_decoding_hamming_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.HardDecoding.ec02_hard_decoding_hamming_cert

/-- info: 'EcocCert.Proofs.HardDecoding.ec03_order_stat_radius_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.HardDecoding.ec03_order_stat_radius_bound

/-- info: 'EcocCert.Proofs.HardDecoding.ec06_ecoc_strictly_generalizes_onehot' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.HardDecoding.ec06_ecoc_strictly_generalizes_onehot

/-- info: 'EcocCert.Proofs.HardDecoding.p2_all_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.HardDecoding.p2_all_safe

/-- info: 'EcocCert.Proofs.SoftDecoding.ec04_soft_decoding_ratinterval_margin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.SoftDecoding.ec04_soft_decoding_ratinterval_margin

/-- info: 'EcocCert.Proofs.SoftDecoding.ec04_pairwise_codeword_soft_cert' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.SoftDecoding.ec04_pairwise_codeword_soft_cert

/-- info: 'EcocCert.Proofs.SoftDecoding.ec05_soft_dominates_hard_weak_flips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.SoftDecoding.ec05_soft_dominates_hard_weak_flips

/-- info: 'EcocCert.Proofs.SoftDecoding.p3_all_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.SoftDecoding.p3_all_safe

/-- info: 'EcocCert.Proofs.CodeMatrix.ec08_codeword_separation_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.CodeMatrix.ec08_codeword_separation_valid

/-- info: 'EcocCert.Proofs.CodeMatrix.ec08_code_matrix_pairwise_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.CodeMatrix.ec08_code_matrix_pairwise_sound

/-- info: 'EcocCert.Proofs.CodeMatrix.p4_all_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.CodeMatrix.p4_all_safe

/-- info: 'EcocCert.Proofs.Compositional.p5_linalg_dot_margin_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.Compositional.p5_linalg_dot_margin_bridge

/-- info: 'EcocCert.Proofs.Compositional.p5_bipolar_diff_term_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.Compositional.p5_bipolar_diff_term_eq

/-- info: 'EcocCert.Proofs.Compositional.ec09_compositional_4pillar_ecoc_cert' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.Compositional.ec09_compositional_4pillar_ecoc_cert

/-- info: 'EcocCert.Proofs.Compositional.ec10_anti_goodhart_dual_tcb_v170' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.Compositional.ec10_anti_goodhart_dual_tcb_v170

/-- info: 'EcocCert.Proofs.Compositional.ec10_dual_tcb_gaming_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.Compositional.ec10_dual_tcb_gaming_witness

/-- info: 'EcocCert.Proofs.Compositional.p5_ecoc_master_crown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.Compositional.p5_ecoc_master_crown

/-- info: 'EcocCert.Spec.VectorSchema.golden_vectors_self_parity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Spec.VectorSchema.golden_vectors_self_parity

/-- info: 'EcocCert.BugInjection.ec_all_eight_clean_universally_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.ec_all_eight_clean_universally_safe

/-- info: 'EcocCert.BugInjection.w1_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w1_buggy_disproved

/-- info: 'EcocCert.BugInjection.w2_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w2_buggy_disproved

/-- info: 'EcocCert.BugInjection.w3_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w3_buggy_disproved

/-- info: 'EcocCert.BugInjection.w4_buggy_disproved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w4_buggy_disproved

/-- info: 'EcocCert.BugInjection.w5_buggy_disproved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w5_buggy_disproved

/-- info: 'EcocCert.BugInjection.w6_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w6_buggy_disproved

/-- info: 'EcocCert.BugInjection.w7_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w7_buggy_disproved

/-- info: 'EcocCert.BugInjection.w8_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w8_buggy_disproved
