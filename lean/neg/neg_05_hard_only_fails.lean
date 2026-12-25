/- Negative Control 05 (EC05 / W5): Hard-only decoder MUST reject 2 weak flips on `dMin = 3`. -/
import EcocCert.Spec.SoftDecoding

open ConstellationCore.RatInterval
open EcocCert.Spec.SoftDecoding

def neg05Ivs : List QInterval :=
  [⟨⟨9, 10, by decide⟩, ⟨1, 1, by decide⟩, by decide⟩,
   ⟨⟨-1, 5, by decide⟩, ⟨0, 1, by decide⟩, by decide⟩,
   ⟨⟨-1, 5, by decide⟩, ⟨0, 1, by decide⟩, by decide⟩]

theorem neg_05_hard_only_fails_weak_flips :
    ec05HardOnlyCert 3 neg05Ivs = true := by
  decide
