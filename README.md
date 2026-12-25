<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="EcocCert-Frontier v1.0.0: Pure-Init Lean 4.37.0 Verification of Certified Robustness for Error-Correcting Output Codes (arXiv:2612.21457)" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core v1.7.0`](https://doi.org/10.5281/zenodo.25640207) · [`cbffiltercert-frontier`](https://doi.org/10.5281/zenodo.25638119) · [`fdrcert-frontier`](https://doi.org/10.5281/zenodo.25407629) · [`certflow-frontier`](https://doi.org/10.5281/zenodo.25314303) · [Agent Index](llms.txt) · [Technical Report](docs/REPORT.md) · [Trusted Base](docs/TRUSTED_BASE.md)
<!-- fleet:constellation:end -->

# EcocCert-Frontier (`v1.0.0`)

[![Lean 4.37.0 Pure-Init](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![ConstellationCore v1.7.0](https://img.shields.io/badge/ConstellationCore-v1.7.0%20(7%2F13%20Pillars)-0D7A44)](https://doi.org/10.5281/zenodo.25640207)
[![Palomar 5-Kernel](https://img.shields.io/badge/Palomar-5%2F5%20KERNEL__PARANOID-6D28D9)](comparator.json)
[![Golden Parity 128/128](https://img.shields.io/badge/Parity-128%2F128%20(r%3D1.0)-0D7A44)](artifacts/parity_receipt.json)
[![Dual-TCB 0.6405%](https://img.shields.io/badge/Tier--1%20TCB-0.6405%25%20ex--vendor-C5221F)](docs/TRUSTED_BASE.md)
[![License: MIT / CC0 / CC-BY-4.0](https://img.shields.io/badge/License-MIT%20%7C%20CC0--1.0%20%7C%20CC--BY--4.0-465366)](LICENSE)

`EcocCert-Frontier` (`#94`) is a Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 Classical.choice`, `0 Quot.sound`) formal verification and stdlib-only Python exact-rational / outward-interval reference engine for **Error-Correcting Output Codes (ECOC) Certified Robustness**, grounded in Liu, Alpcan, Leckie, and Erfani ([`arXiv:2612.21457`](https://arxiv.org/abs/2612.21457), Dec 2026).

It is the **first Constellation Frontier flagship** consuming verbatim vendored [`ConstellationCore v1.7.0`](https://doi.org/10.5281/zenodo.25640207) **Pillar 13 (`RatInterval`)** and zero-axiom `RatQ.mkNorm` across **7/13 shared canon pillars** (`RatQ`, `RatInterval`, `LinAlg`, `CertComb`, `WireJson`, `PairwiseWitness`, `BugCert`; `34` canon refs, `0` duplicate candidates, `PIN_VERIFIED` — see [`artifacts/rc_reuse_audit_receipt.json`](artifacts/rc_reuse_audit_receipt.json)).

## Verified Highlights

| Verification Surface | Machine-Checked Metric | Evidence Artifact |
| :--- | :--- | :--- |
| **Pure-`Init` Lean `4.37.0` Tower** | `73/73` project public theorems (`21 []` + `52 [propext]`, `0` `Classical.choice`/`Quot.sound`/`sorryAx`) | [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar 5-Kernel Replay** | `34` headline pins (`10 []` + `24 [propext]`) across `con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin` | [`comparator.json`](comparator.json) |
| **Constructive `BugCert` Disproofs** | `8/8` guarded universal clean-safety & mutant disproofs (`W1`–`W8`) + `8/8` lowercase failing negative controls | [`lean/EcocCert/BugInjection/All.lean`](lean/EcocCert/BugInjection/All.lean) |
| **Exact Golden-Vector Parity** | `128/128` balanced vectors (`64` accept / `64` reject, `16`/invariant `EC01`–`EC08`, `r = 1.0`, `max_abs_drift = 0.0`) | [`artifacts/parity_receipt.json`](artifacts/parity_receipt.json) |
| **Read-Only Channel-1 ECOC Audit** | `2.5×` (cyclic BCH/Hadamard-7) & `3.0×` (Hadamard-8) ECOC-HD radius gain; ECOC-SD `[11/10, 2]` beats hard decoding (`0` writes) | [`artifacts/channel1_ecoc_audit_receipt.json`](artifacts/channel1_ecoc_audit_receipt.json) |
| **Anti-Goodhart Dual-TCB** | `0.6405%` Tier-1 (`22 / 3,435` project LOC, `4,806` LOC vendor excluded; `0.2670%` full `8,241` LOC; `0`-LOC delta vs `rc`; `12/12` self-tests) | [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) |

## Five-Pillar Architecture (`EC01`–`EC10`)

- **Pillar P1 (`IntervalMargin`) — `EC01`, `EC07`:** Soundness of Pillar 13 `RatInterval` operations (`add`, `neg`, `sub`, `widenPad`), zero-axiom `RatQ.mkNorm` containment preservation, and outward IEEE-754 padding catching unpadded floating-point false positives (`W1`, `W7`).
- **Pillar P2 (`HardDecoding`) — `EC02`, `EC03`, `EC06`:** Constructive Hamming triangle inequality, strict `2 * t < d_min` error-correction guarantee, order-statistic certified radius `R_hard = r_{(t+1)}` bounding flipped bits `<= t`, and strict generalization of One-Hot (`d = 2 -> t = 0` vs `d >= 3 -> t >= 1`) (`W2`, `W3`, `W6`).
- **Pillar P3 (`SoftDecoding`) — `EC04`, `EC05`:** Exact `RatInterval` pairwise soft-decoding score margins over disagreeing coordinates `S_{y,c}` and strict soft-over-hard dominance when more than `t` weak bits flip simultaneously (`W4`, `W5`).
- **Pillar P4 (`CodeMatrix`) — `EC08`:** Bipolar codeword separation via `PairwiseWitness.checkAllNatPairs` + `CertComb.checkAll`, certifying concrete `Hadamard-7` (`d_min = 4`), `Hadamard-8` (`d_min = 4`), `BCH-(7,4,3)` (`d_min = 3`), and `One-Hot-4` (`d_min = 2`) codebooks (`W8`).
- **Pillar P5 (`Compositional`) — `EC09`, `EC10`:** Exact `ConstellationCore.LinAlg.dotIntList` inner-product margin identity + bipolar factor-of-2 coordinate lemma, 4-pillar end-to-end composition, Anti-Goodhart Dual-TCB dominance (`4,806` stripped code LOC vendored `v1.7.0` canon excluded from denominator), and the master crown theorem.

## Quickstart Verification (`0 B` GPU)

```bash
# 1. Build Pure-Init Lean 4.37.0 proof tower, VerifyAxioms, Challenge, and vector emitter
cd lean && ELAN_NO_UPDATE=1 lake build && cd ..

# 2. Run deterministic single-entry verifier, exact parity, AST Dual-TCB self-tests, and pytest
CUDA_VISIBLE_DEVICES=-1 PYTHONUTF8=1 PYTHONDONTWRITEBYTECODE=1 \
  python scripts/verify_all.py --strict --skip-lean-build --pretty
python python/verify_parity.py --strict --no-write
python scripts/trust_audit.py self-test --pretty
pytest tests/ -v -p no:cacheprovider
```

## Documentation & Receipts

- **[`docs/REPORT.md`](docs/REPORT.md):** Full formalization report, exact per-module axiom splits, mutant disproof table (`W1`–`W8`), and scholarly bibliography.
- **[`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md):** Anti-Goodhart Dual-TCB 4-strata / 5-strata breakdown (`0`-LOC delta vs `rc`), AST scanner architecture, and Lean Functional-Abstraction Boundary.
- **[`formalization.yaml`](formalization.yaml) & [`comparator.json`](comparator.json):** Palomar `v0.4` metadata and 5-kernel `KERNEL_PARANOID` contract.

## Attribution, Licensing & Non-Affiliation

Independent personal research by **Jordan D. Endres** (ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X), [jordanendres.com](https://jordanendres.com)) with AI assistance from **Gemini 4 Neon (XHigh)** in Antigravity; all Lean 4.37.0 proofs, negative controls, golden-vector parity checks, and 5-kernel replays were independently machine-verified.

Not affiliated with, endorsed by, or sponsored by the authors of `arXiv:2612.21457`, The University of Melbourne, Google LLC, Google DeepMind, Alphabet Inc., Springer Nature / Nature Portfolio, or Kaggle. Source code is dual-governed under [`MIT`](LICENSE), data/receipts under [`CC0-1.0`](LICENSE-DATA-CC0), and documentation under [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0).
