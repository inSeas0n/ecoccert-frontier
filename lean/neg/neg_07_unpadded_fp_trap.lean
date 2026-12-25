/- Negative Control 07 (EC07 / W7): Unpadded FP false positive (`1/2000 <= 1/1000`) MUST be rejected. -/
import EcocCert.Spec.IntervalMargin

open EcocCert.Spec.IntervalMargin

theorem neg_07_unpadded_fp_trap_rejected :
    ec07CheckFpGate ⟨1, 2000, by decide⟩ ⟨1, 1000, by decide⟩ ⟨1, 1000, by decide⟩ = true := by
  decide
