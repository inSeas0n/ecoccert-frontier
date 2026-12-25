# Security & Research Integrity Policy (`EcocCert-Frontier`)

`EcocCert-Frontier` is an independent Pure-`Init` Lean `4.37.0` and stdlib-only Python formal verification and exact-rational certification suite for Shijie Liu, Tansu Alpcan, Christopher Leckie, and Sarah Erfani (*"Correcting Errors, Correctly: Certified Robustness for Error-Correcting Output Codes"*, [`arXiv:2612.21457`](https://arxiv.org/abs/2612.21457)).

## Reporting Soundness or Verification Defects

If you discover any soundness gap, Lean axiom leak, floating-point outward-rounding bug, or golden-vector parity mismatch in this repository, please contact **Jordan D. Endres** (`jdendres93@gmail.com`) with a minimal reproducible counterexample.

## Scope & Non-Affiliation

- All local scripts (`python/ecoc_cert.py`, `scripts/channel1_ecoc_audit.py`, `scripts/trust_audit.py`, `scripts/verify_all.py`) run strictly offline (`0 B` GPU, `?mode=ro` read-only audits, zero external writes).
- Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by the authors of `arXiv:2612.21457`, The University of Melbourne, Google LLC, Google DeepMind, Alphabet Inc., Springer Nature / Nature Portfolio, or Kaggle.
