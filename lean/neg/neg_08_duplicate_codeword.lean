/- Negative Control 08 (EC08 / W8): Duplicate codewords (`dMin = 0`) MUST be rejected. -/
import EcocCert.Spec.CodeMatrix

open EcocCert.Spec.CodeMatrix

theorem neg_08_duplicate_codeword_rejected :
    ec08CheckCodeMatrix 3 2 [[1, -1, 1], [1, -1, 1]] = true := by
  decide
