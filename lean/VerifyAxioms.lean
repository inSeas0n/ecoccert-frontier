/-
  VerifyAxioms — Machine-checked kernel axiom audit for `#94 EcocCert-Frontier`.
  Every public theorem is verified with exact `#guard_msgs (whitespace := lax) in #print axioms`:
  strictly `<= {propext}` (0 `sorryAx`, 0 `Classical.choice`, 0 `Quot.sound`, 0 `Lean.ofReduceBool`).
-/
import EcocCert

-- Pillar P1: Interval Margin & Outward IEEE-754 Rounding (EC01, EC07)
/-- info: 'EcocCert.Proofs.IntervalMargin.ratq_lt_of_lt_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.IntervalMargin.ratq_lt_of_lt_of_le

/-- info: 'EcocCert.Proofs.IntervalMargin.ratq_lt_of_le_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.IntervalMargin.ratq_lt_of_le_of_lt

/-- info: 'EcocCert.Proofs.IntervalMargin.ratq_zero_lt_iff_num_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.IntervalMargin.ratq_zero_lt_iff_num_pos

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

-- Pillar P2: ECOC-HD Hamming, Order-Statistic Radius & One-Hot Generalization (EC02, EC03, EC06)
/-- info: 'EcocCert.Proofs.HardDecoding.hammingDist_triangle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.HardDecoding.hammingDist_triangle

/-- info: 'EcocCert.Proofs.HardDecoding.ec02_hard_decoding_hamming_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.HardDecoding.ec02_hard_decoding_hamming_cert

/-- info: 'EcocCert.Proofs.HardDecoding.ec02_hard_cert_bool_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.HardDecoding.ec02_hard_cert_bool_sound

/-- info: 'EcocCert.Proofs.HardDecoding.maxFlips_le_of_sorted_lt_nth' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.HardDecoding.maxFlips_le_of_sorted_lt_nth

/-- info: 'EcocCert.Proofs.HardDecoding.ec03_order_stat_radius_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.HardDecoding.ec03_order_stat_radius_bound

/-- info: 'EcocCert.Proofs.HardDecoding.two_mul_hardFlipBudget_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.HardDecoding.two_mul_hardFlipBudget_lt

/-- info: 'EcocCert.Proofs.HardDecoding.ec06_ecoc_strictly_generalizes_onehot' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.HardDecoding.ec06_ecoc_strictly_generalizes_onehot

/-- info: 'EcocCert.Proofs.HardDecoding.p2_all_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.HardDecoding.p2_all_safe

-- Pillar P3: ECOC-SD Exact RatInterval Soft Margin & Dominance (EC04, EC05)
/-- info: 'EcocCert.Proofs.SoftDecoding.sumIntervals_contains_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.SoftDecoding.sumIntervals_contains_sum

/-- info: 'EcocCert.Proofs.SoftDecoding.orientInterval_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.SoftDecoding.orientInterval_contains

/-- info: 'EcocCert.Proofs.SoftDecoding.disagreeIntervals_contained' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.SoftDecoding.disagreeIntervals_contained

/-- info: 'EcocCert.Proofs.SoftDecoding.ec04_soft_decoding_ratinterval_margin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.SoftDecoding.ec04_soft_decoding_ratinterval_margin

/-- info: 'EcocCert.Proofs.SoftDecoding.ec04_soft_cert_bool_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.SoftDecoding.ec04_soft_cert_bool_sound

/-- info: 'EcocCert.Proofs.SoftDecoding.ec04_pairwise_codeword_soft_cert' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.SoftDecoding.ec04_pairwise_codeword_soft_cert

/-- info: 'EcocCert.Proofs.SoftDecoding.ec05_soft_dominates_hard_weak_flips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.SoftDecoding.ec05_soft_dominates_hard_weak_flips

/-- info: 'EcocCert.Proofs.SoftDecoding.ec05_concrete_soft_beats_hard' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.SoftDecoding.ec05_concrete_soft_beats_hard

/-- info: 'EcocCert.Proofs.SoftDecoding.p3_all_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.SoftDecoding.p3_all_safe

-- Pillar P4: Code Matrix Separation & Concrete Codebooks (EC08)
/-- info: 'EcocCert.Proofs.CodeMatrix.hammingDist_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.CodeMatrix.hammingDist_self

/-- info: 'EcocCert.Proofs.CodeMatrix.ec08_codeword_separation_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.CodeMatrix.ec08_codeword_separation_valid

/-- info: 'EcocCert.Proofs.CodeMatrix.ec08_code_matrix_pairwise_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.CodeMatrix.ec08_code_matrix_pairwise_sound

/-- info: 'EcocCert.Proofs.CodeMatrix.hadamard7_dmin4_valid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.CodeMatrix.hadamard7_dmin4_valid

/-- info: 'EcocCert.Proofs.CodeMatrix.hadamard8_dmin4_valid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.CodeMatrix.hadamard8_dmin4_valid

/-- info: 'EcocCert.Proofs.CodeMatrix.bch743_dmin3_valid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.CodeMatrix.bch743_dmin3_valid

/-- info: 'EcocCert.Proofs.CodeMatrix.onehot4_dmin2_valid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.CodeMatrix.onehot4_dmin2_valid

/-- info: 'EcocCert.Proofs.CodeMatrix.p4_all_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.CodeMatrix.p4_all_safe

-- Pillar P5: Compositional Safety, LinAlg Bridge, Anti-Goodhart Dual-TCB & Master Crown (EC09, EC10)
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

/-- info: 'EcocCert.Proofs.Compositional.p5_certcomb_4pillar_zip_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.Compositional.p5_certcomb_4pillar_zip_sound

/-- info: 'EcocCert.Proofs.Compositional.p5_pairwise_witness_disjoint_w1_w8' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.Compositional.p5_pairwise_witness_disjoint_w1_w8

/-- info: 'EcocCert.Proofs.Compositional.p5_ecoc_master_crown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Proofs.Compositional.p5_ecoc_master_crown

-- Golden Vector Schema: 128 Balanced Vectors & Self-Parity (propext-only, 0 Classical.choice, 0 Quot.sound)
/-- info: 'EcocCert.Spec.VectorSchema.golden_vectors_count' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Spec.VectorSchema.golden_vectors_count

/-- info: 'EcocCert.Spec.VectorSchema.golden_vectors_balanced' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Spec.VectorSchema.golden_vectors_balanced

/-- info: 'EcocCert.Spec.VectorSchema.golden_vectors_self_parity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Spec.VectorSchema.golden_vectors_self_parity

/-- info: 'EcocCert.Spec.VectorSchema.golden_vectors_parity_count' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.Spec.VectorSchema.golden_vectors_parity_count

-- Bug Injection W1-W8 Universal Clean Safety, Constructive Disproofs & Non-Vacuity Separations
/-- info: 'EcocCert.BugInjection.w1_clean_forall_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w1_clean_forall_safe

/-- info: 'EcocCert.BugInjection.w1_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w1_nonvacuous

/-- info: 'EcocCert.BugInjection.w1_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w1_buggy_disproved

/-- info: 'EcocCert.BugInjection.w2_clean_forall_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w2_clean_forall_safe

/-- info: 'EcocCert.BugInjection.w2_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w2_nonvacuous

/-- info: 'EcocCert.BugInjection.w2_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w2_buggy_disproved

/-- info: 'EcocCert.BugInjection.w3_clean_forall_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w3_clean_forall_safe

/-- info: 'EcocCert.BugInjection.w3_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w3_nonvacuous

/-- info: 'EcocCert.BugInjection.w3_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w3_buggy_disproved

/-- info: 'EcocCert.BugInjection.w4_clean_forall_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w4_clean_forall_safe

/-- info: 'EcocCert.BugInjection.w4_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w4_nonvacuous

/-- info: 'EcocCert.BugInjection.w4_buggy_disproved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w4_buggy_disproved

/-- info: 'EcocCert.BugInjection.w5_clean_forall_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w5_clean_forall_safe

/-- info: 'EcocCert.BugInjection.w5_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w5_nonvacuous

/-- info: 'EcocCert.BugInjection.w5_buggy_disproved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w5_buggy_disproved

/-- info: 'EcocCert.BugInjection.w6_clean_forall_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w6_clean_forall_safe

/-- info: 'EcocCert.BugInjection.w6_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w6_nonvacuous

/-- info: 'EcocCert.BugInjection.w6_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w6_buggy_disproved

/-- info: 'EcocCert.BugInjection.w7_clean_forall_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w7_clean_forall_safe

/-- info: 'EcocCert.BugInjection.w7_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w7_nonvacuous

/-- info: 'EcocCert.BugInjection.w7_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w7_buggy_disproved

/-- info: 'EcocCert.BugInjection.w8_clean_forall_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w8_clean_forall_safe

/-- info: 'EcocCert.BugInjection.w8_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w8_nonvacuous

/-- info: 'EcocCert.BugInjection.w8_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.w8_buggy_disproved

/-- info: 'EcocCert.BugInjection.ec_all_eight_bug_slots_verified' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.ec_all_eight_bug_slots_verified

/-- info: 'EcocCert.BugInjection.ec_all_eight_clean_universally_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.ec_all_eight_clean_universally_safe

/-- info: 'EcocCert.BugInjection.ec_all_eight_mutants_disproved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EcocCert.BugInjection.ec_all_eight_mutants_disproved
