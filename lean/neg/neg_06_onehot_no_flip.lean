/- Negative Control 06 (EC06 / W6): One-Hot (`d = 2`) MUST NOT claim `d_ecoc = 2` generalizes it. -/
import EcocCert.Spec.HardDecoding

open EcocCert.Spec.HardDecoding

theorem neg_06_onehot_cannot_flip_rejected :
    ec06CheckOneHotGen 2 2 = true := by
  decide
