/- Negative Control 02 (EC02 / W2): Tie boundary `t = dMin / 2` (`dMin = 4, t = 2`) MUST be rejected. -/
import EcocCert.Spec.HardDecoding

open EcocCert.Spec.HardDecoding

theorem neg_02_hard_tie_rejected :
    ec02CheckHardCert 4 2 2 = true := by
  decide
