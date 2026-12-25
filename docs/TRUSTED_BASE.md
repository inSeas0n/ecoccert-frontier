# Trusted Computing Base & Functional-Abstraction Boundary (`EcocCert-Frontier v1.0.0`)

This document freezes the exact **Anti-Goodhart Dual-TCB** accounting (`0`-LOC delta vs. `rc trust-audit boundary . --exclude-dir neg`), AST-hardened security scanner guarantees, and the explicit **Lean Functional-Abstraction Boundary** for `#94 EcocCert-Frontier`.

## 1. Anti-Goodhart Dual-TCB Partition (`0`-LOC Delta vs. `rc`)

Per `EC10` (`EcocCert.Proofs.Compositional.ec10_anti_goodhart_dual_tcb_v170`), the verbatim vendored `ConstellationCoreSingle.lean` (`v1.7.0`, `4,806` stripped code LOC, `5,968` raw lines) is placed in **Stratum 5** and **strictly excluded** from the `<= 5.0%` Tier-1 project-owned denominator (`anti_goodhart_vendor_excluded = true`). As proved in `ec10_dual_tcb_gaming_witness`, inflating the denominator with vendored proof canon could mask a `10%` project-owned Tier-1 specification as `< 5%`; enforcing `<= 5.0%` on project-owned code alone strictly dominates the full-repo bound.

### Four-Strata Project-Owned Accounting (Normative Gate: `<= 5.0%`)

| Stratum | Scope (`lean/neg/` & `lean/Vendor/` excluded) | Files | Stripped Code LOC | Share of Owned |
| :--- | :--- | ---: | ---: | ---: |
| **Stratum 1 (Tier-1 Spec)** | `lean/EcocCert/Spec/SecuritySpec.lean` (zero imports, pure `Prop`) | 1 | **22** | **0.6405%** |
| **Stratum 2 (Tier-2 Models)** | `lean/EcocCert/Spec/{IntervalMargin,HardDecoding,SoftDecoding,CodeMatrix,VectorSchema}.lean` | 5 | 559 | 16.2737% |
| **Stratum 3 (Disjoint Proofs & Harness)** | `lean/EcocCert/{Proofs/*,BugInjection/All}.lean`, `EcocCert.lean`, `Challenge.lean`, `VerifyAxioms.lean`, `EmitGoldenVectors.lean` | 10 | 1,222 | 35.5750% |
| **Stratum 4 (Safe Host Python)** | `python/*.py`, `scripts/*.py`, `tests/test_ecoc.py` (stdlib-only engine + AST-audited scripts) | 8 | 1,632 | 47.5109% |
| **Total Project-Owned** | **4-Strata Disjoint Sum** | **24** | **3,435** | **100.0000%** |

### Five-Strata Full-Repository & `rc trust-audit boundary` Cross-Check

| Metric | `scripts/trust_audit.py` | `rc trust-audit boundary --exclude-dir neg` | Delta |
| :--- | ---: | ---: | ---: |
| **Machine-Verified Lean LOC** (`Strata 1–3 + Stratum 5`) | 6,609 | 6,609 | **0** |
| **Safe Host Python LOC** (`Stratum 4`) | 1,632 | 1,632 | **0** |
| **Stratum 5 Vendored Canon (`ConstellationCore v1.7.0`)** | 4,806 | *(included in 6,609)* | **0** |
| **Full-Repo Total LOC (`25` scanned files: `17` Lean + `8` Python)** | **8,241** | **8,241** | **0** |
| **Unverified Boundary / Hole Items (`sorry`, unsafe calls)** | **0** | **0** | **0** |
| **Project-Owned Tier-1 Ratio (Normative Gate)** | **0.6405%** (`22 / 3,435`) | `beta_audit = 0.0000%` | PASS |
| **Full-Repo Tier-1 Ratio (Informational Only)** | 0.2670% (`22 / 8,241`) | — | PASS |

## 2. Per-File Code-LOC Inventory (`artifacts/trust_boundary_report.json`)

| File | Stratum | Stripped Code LOC |
| :--- | :--- | ---: |
| `lean/EcocCert/Spec/SecuritySpec.lean` | Stratum 1 (Tier-1 Spec) | 22 |
| `lean/EcocCert/Spec/IntervalMargin.lean` | Stratum 2 (Tier-2 Model) | 26 |
| `lean/EcocCert/Spec/HardDecoding.lean` | Stratum 2 (Tier-2 Model) | 53 |
| `lean/EcocCert/Spec/SoftDecoding.lean` | Stratum 2 (Tier-2 Model) | 51 |
| `lean/EcocCert/Spec/CodeMatrix.lean` | Stratum 2 (Tier-2 Model) | 49 |
| `lean/EcocCert/Spec/VectorSchema.lean` | Stratum 2 (Tier-2 Model) | 380 |
| `lean/EcocCert/Proofs/IntervalMargin.lean` | Stratum 3 (Disjoint Proof) | 137 |
| `lean/EcocCert/Proofs/HardDecoding.lean` | Stratum 3 (Disjoint Proof) | 157 |
| `lean/EcocCert/Proofs/SoftDecoding.lean` | Stratum 3 (Disjoint Proof) | 123 |
| `lean/EcocCert/Proofs/CodeMatrix.lean` | Stratum 3 (Disjoint Proof) | 54 |
| `lean/EcocCert/Proofs/Compositional.lean` | Stratum 3 (Disjoint Proof) | 159 |
| `lean/EcocCert/BugInjection/All.lean` | Stratum 3 (Disjoint Proof) | 275 |
| `lean/EcocCert.lean` | Stratum 3 (Harness) | 12 |
| `lean/EmitGoldenVectors.lean` | Stratum 3 (Harness) | 17 |
| `lean/Challenge.lean` | Stratum 3 (Harness) | 141 |
| `lean/VerifyAxioms.lean` | Stratum 3 (Harness) | 147 |
| `python/__init__.py` | Stratum 4 (Safe Host) | 54 |
| `python/ecoc_cert.py` | Stratum 4 (Safe Host) | 227 |
| `python/verify_parity.py` | Stratum 4 (Safe Host) | 135 |
| `scripts/build_comparator.py` | Stratum 4 (Safe Host) | 98 |
| `scripts/channel1_ecoc_audit.py` | Stratum 4 (Safe Host) | 161 |
| `scripts/trust_audit.py` | Stratum 4 (Safe Host) | 463 |
| `scripts/verify_all.py` | Stratum 4 (Safe Host) | 350 |
| `tests/test_ecoc.py` | Stratum 4 (Safe Host) | 144 |
| `lean/Vendor/ConstellationCoreSingle.lean` | Stratum 5 (Vendored Canon) | 4,806 |

## 3. AST-Hardened Scanner & `12/12` Hard-Negative Self-Tests

`scripts/trust_audit.py` enforces zero exemptions across all `25` scanned files and self-verifies `12/12` adversarial scanner traps via `scripts/trust_audit.py self-test`:

1. **Anti-Goodhart vendor exclusion:** Confirms `5,000` LOC of vendored canon cannot mask a `> 5%` project-owned Tier-1 breach.
2. **Lean scanner resilience:** Strips nested `/- ... -/` comments, handles primed identifiers (`s'`) without misparsing char literals, masks plain strings while **preserving** `s!"...{expr}..."` interpolated expressions (catching `s!"{sorry}"`), and detects `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe`, `partial`, `@[implemented_by]`, `@[extern]`, and `protected`/`local`/`@[simp] axiom` declarations.
3. **Zero-exemption Python `ast.parse` scanner:** Resolves import aliases (`import builtins as b; b.eval(...)`), dynamic `getattr(o, 'system')` lookup, `ctypes`/`cffi`/`marshal` imports, `eval`/`exec`/`compile`/`__import__`, `os.system`/`os.popen`, `pickle.load(s)`, and `subprocess.*(..., shell=True)`.

## 4. Lean Functional-Abstraction Boundary

Explicitly separating what is **machine-checked by the Lean 4.37.0 kernel** from what lies in the **deployment boundary**:

- **Kernel-Proved Inside Lean (`73/73` project public theorems, `5/5` Palomar kernels, `<= {propext}`):**
  - Exact rational `QInterval` outward arithmetic (`add`, `neg`, `sub`, `widenPad`) and zero-axiom `RatQ.mkNorm` containment preservation (`EC01`).
  - Exact Hamming triangle inequality, strict `2 * t < d_min` decoding separation (`EC02`), sorted order-statistic flip cap `maxFlipsAtRadius eps rs <= t` for `eps < r_{(t+1)}` (`EC03`), and strict One-Hot generalization (`EC06`).
  - Exact `RatInterval` pairwise soft-decoding margin soundness across disagreeing coordinates `S_{y,c}` (`EC04`), soft-over-hard dominance (`EC05`), and the exact integer `LinAlg.dotIntList` + bipolar factor-of-2 coordinate identity (`p5_linalg_dot_margin_bridge`, `p5_bipolar_diff_term_eq` over `Int`; `ec04_pairwise_codeword_soft_cert` operates directly on exact `RatQ`/`RatInterval` disagreeing-coordinate intervals without requiring a separate rational scaling specialization).
  - Outward floating-point error-pad soundness (`0 <= epsFp <= epsPad` and `0 < sFp - epsPad => 0 < sTrue`, `EC07`) and exact bipolar codebook separation (`EC08`) on concrete Hadamard-7, Hadamard-8, cyclic BCH-(7,4,3) (pairwise distances `{3, 4}`), and One-Hot-4 matrices.
  - Guarded universal clean safety (`∀ x, wKCleanSafe x = true`) and constructive refutation (`¬ ∀ x, wKBuggySafe x = true`) of all `8/8` weakened mutants `W1`–`W8`, `128/128` golden-vector self-parity, and `EC10` Dual-TCB anti-Goodhart dominance (`4,806` stripped vendor LOC).
- **Assumed / Empirical Outside the Lean Kernel:**
  - Upstream neural-network training, calibration, and statistical randomized-smoothing Monte Carlo sampling (e.g., Clopper-Pearson confidence bounds for per-bit radii `r_j` or per-bit interval bounds `[l_j, u_j]`) are treated as **certified inputs** to the Lean/Python decoding gates.
  - Correctness of the host Python 3.14 interpreter (`fractions.Fraction`, `math.nextafter`), CPython stdlib, and the `5/5` independent Lean 4 kernel verifiers (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`).
  - Exact correspondence between floating-point hardware outputs and `sTrue` relies on supplying a sound error bound `epsFp <= epsPad` (bridged conservatively in `python/ecoc_cert.py` via `fp_to_outward_interval` using `math.nextafter` outward ULP widening).
