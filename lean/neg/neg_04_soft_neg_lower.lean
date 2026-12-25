/- Negative Control 04 (EC04 / W4): Negative soft lower bound (`-2/5 < 0`) MUST be rejected. -/
import EcocCert.Spec.SoftDecoding

open ConstellationCore.RatInterval
open EcocCert.Spec.SoftDecoding

def neg04Ivs : List QInterval :=
  [⟨⟨-4, 5, by decide⟩, ⟨1, 5, by decide⟩, by decide⟩,
   ⟨⟨1, 5, by decide⟩, ⟨4, 5, by decide⟩, by decide⟩,
   ⟨⟨1, 5, by decide⟩, ⟨4, 5, by decide⟩, by decide⟩]

theorem neg_04_soft_neg_lower_rejected :
    ec04CheckSoftCert neg04Ivs = true := by
  decide
