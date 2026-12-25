/-
  EcocCert — Root module for `#94 EcocCert-Frontier` (v1.0.0).
  Formalizing Certified Robustness for Error-Correcting Output Codes (arXiv:2612.21457)
  on Pure-Init Lean 4.37.0 + ConstellationCore v1.7.0 (Pillar 13 RatInterval).
-/
import EcocCert.Spec.SecuritySpec
import EcocCert.Spec.IntervalMargin
import EcocCert.Spec.HardDecoding
import EcocCert.Spec.SoftDecoding
import EcocCert.Spec.CodeMatrix
import EcocCert.Spec.VectorSchema
import EcocCert.Proofs.IntervalMargin
import EcocCert.Proofs.HardDecoding
import EcocCert.Proofs.SoftDecoding
import EcocCert.Proofs.CodeMatrix
import EcocCert.Proofs.Compositional
import EcocCert.BugInjection.All
