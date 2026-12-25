/- Negative Control 01 (EC01 / W1): Negative inward padding `-3/4` MUST be rejected by `ec01CheckOps`. -/
import EcocCert.Spec.IntervalMargin

open EcocCert.Spec.IntervalMargin

theorem neg_01_inward_padding_rejected :
    ec01CheckOps ⟨1, 1, by decide⟩ ⟨2, 1, by decide⟩ ⟨3, 2, by decide⟩
                 ⟨0, 1, by decide⟩ ⟨1, 1, by decide⟩ ⟨1, 2, by decide⟩
                 ⟨-3, 4, by decide⟩ = true := by
  decide
