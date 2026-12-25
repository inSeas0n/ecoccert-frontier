/- Negative Control 03 (EC03 / W3): Perturbation `eps = 4/10 > r_3 = 3/10` MUST be rejected. -/
import EcocCert.Spec.HardDecoding

open ConstellationCore
open EcocCert.Spec.HardDecoding

def neg03Radii : List RatQ :=
  [⟨1, 10, by decide⟩, ⟨2, 10, by decide⟩, ⟨3, 10, by decide⟩,
   ⟨8, 10, by decide⟩, ⟨9, 10, by decide⟩]

theorem neg_03_order_stat_exceeded_rejected :
    ec03CheckOrderStatRadius 5 ⟨4, 10, by decide⟩ neg03Radii = true := by
  decide
