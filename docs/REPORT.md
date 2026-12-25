# EcocCert-Frontier (`v1.0.0`): Pure-Init Lean 4.37.0 Verification of Certified Robustness for Error-Correcting Output Codes

**Author:** Jordan D. Endres (Independent Researcher, ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X))  
**AI Assistance:** Gemini 4 Neon (XHigh), Antigravity (all proofs, negative controls, parity receipts, and 5-kernel replays independently machine-checked)  
**Target Paper:** Shijie Liu, Tansu Alpcan, Christopher Leckie, and Sarah Erfani, *"Correcting Errors, Correctly: Certified Robustness for Error-Correcting Output Codes"*, `arXiv:2612.21457` (Dec 2026) [1]  
**Verification Toolchain:** Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 Classical.choice`, `0 Quot.sound`), `ConstellationCore v1.7.0` (Pillar 13 `RatInterval`), Python `3.14` stdlib-only (`0 B` GPU)

---

## 1. Executive Summary

Error-Correcting Output Codes (ECOC), originally introduced by Dietterich and Bakiri (1995) [2], reduce multiclass classification to an ensemble of binary classifiers mapped to separated codewords. While randomized smoothing [3] provides tight certified robustness radii for standard classifiers, extending certified robustness to ECOC architectures requires accounting for the decoding rule—either hard decoding via Hamming distance (`ECOC-HD`) or soft decoding via inner-product correlation (`ECOC-SD`)—as studied by Liu et al. (`arXiv:2612.21457`) [1].

`EcocCert-Frontier` (`#94`) provides a machine-checked, Pure-`Init` Lean 4 [4] formalization and a bit-exact, stdlib-only Python reference verifier covering **five verification pillars (`P1`–`P5`, invariants `EC01`–`EC10`)**, **8/8 constructive mutant disproofs (`W1`–`W8`)**, **8/8 failing kernel negative controls**, and **128/128 balanced golden parity vectors** (`pearson_r = 1.0`, `max_abs_drift = 0.0`). It is the first Constellation Frontier repository consuming verbatim vendored `ConstellationCore v1.7.0` (`SHA-256 = f1261bfb6b39d71161e673a1c447171d803416b15adb33073d1473a6ceac169b`) **Pillar 13 (`RatInterval`)** alongside zero-axiom `RatQ.mkNorm` across **7/13** shared canon pillars (`34` canon refs, `0` duplicate candidates, `PIN_VERIFIED`).

## 2. Five-Pillar Formalization & Exact Theorem Inventory (`P1`–`P5`)

All `73/73` project-owned public theorems in [`lean/VerifyAxioms.lean`](../lean/VerifyAxioms.lean) compile with `-DwarningAsError=true -Dwarn.sorry=true` and depend strictly on at most `{propext}` (`21` zero-axiom `[]`, `52` `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`).

### 2.1 Pillar P1: Exact `RatInterval` Enclosures & Outward IEEE-754 Gate (`EC01`, `EC07`)
- **Modules:** `EcocCert.Spec.IntervalMargin`, `EcocCert.Proofs.IntervalMargin`
- **Key Theorems:**
  - `ec01_ratinterval_ops_sound`: Proves `ConstellationCore.RatInterval` operations (`add`, `neg`, `sub`, `widenPad`) universally preserve exact rational containment and non-negative interval width.
  - `ec01_mknorm_preserves_contains`: Lifts zero-axiom `RatQ.mkNorm_eqv` across interval containment so unreduced fractions (`2/4`, `4/8`) normalize without losing soundness.
  - `ec07_outward_fp_widenpad_sound` & `ec07_fp_gate_bool_sound`: Formalizes outward rounding protection against finite-precision IEEE-754 [5] arithmetic drift: whenever `0 <= epsFp <= epsPad`, `sTrue ∈ [sFp - epsFp, sFp + epsFp]`, and `0 < sFp - epsPad`, the true exact score satisfies `0 < sTrue.num` (`0` false-positive certifications).

### 2.2 Pillar P2: ECOC-HD Hamming Decoding, Order-Statistic Radius & One-Hot (`EC02`, `EC03`, `EC06`)
- **Modules:** `EcocCert.Spec.HardDecoding`, `EcocCert.Proofs.HardDecoding`
- **Key Theorems:**
  - `hammingDist_triangle`: Constructive triangle inequality `hammingDist u w <= hammingDist u v + hammingDist v w` for equal-length bipolar codewords.
  - `ec02_hard_decoding_hamming_cert` (`[]` zero axioms) & `ec02_hard_cert_bool_sound`: Proves that `1 <= dMin`, `2 * t < dMin`, `dHy <= t`, and `dMin <= dHy + dHc` strictly enforce `dHy < dHc`, ruling out decoding ties.
  - `maxFlips_le_of_sorted_lt_nth` & `ec03_order_stat_radius_bound`: Inductively proves that on any sorted list of per-bit certified radii `r_(1) <= ... <= r_(L)`, a perturbation strictly below the `(t + 1)`-th order statistic `R_hard = r_{(t+1)}` causes at most `t = floor((dMin - 1) / 2)` flipped bits.
  - `ec06_ecoc_strictly_generalizes_onehot`: Proves One-Hot (`d_onehot = 2`) has zero bit-flip tolerance (`t = 0`), whereas any ECOC code with `d_ecoc >= 3` tolerates `t >= 1` flips.

### 2.3 Pillar P3: ECOC-SD `RatInterval` Soft Margin & Soft-Over-Hard Dominance (`EC04`, `EC05`)
- **Modules:** `EcocCert.Spec.SoftDecoding`, `EcocCert.Proofs.SoftDecoding`
- **Key Theorems:**
  - `sumIntervals_contains_sum`, `orientInterval_contains`, `disagreeIntervals_contained`: Single-argument structural induction (zero `Classical.choice`) proving exact Minkowski sum containment of oriented per-bit score intervals across the disagreeing coordinates `S_{y,c} = {j : wY_j != wC_j}`.
  - `ec04_soft_decoding_ratinterval_margin` & `ec04_pairwise_codeword_soft_cert`: Proves that a strictly positive lower bound `(softMarginInterval (disagreeIntervals wY wC ivs)).lo > 0` guarantees strictly positive true soft margin `0 < m.num ∧ -m.num < m.num`.
  - `ec05_soft_dominates_hard_weak_flips` & `ec05_concrete_soft_beats_hard`: Proves and witnesses (`dMin = 3 -> t = 1`, two weak flipped bits in `[-1/5, 0]`, one strong bit in `[9/10, 1]`, soft lower bound `+1/2 > 0`) that soft decoding strictly certifies inputs where hard decoding fails.

### 2.4 Pillar P4: Bipolar Code Matrices & Concrete Codebooks (`EC08`)
- **Modules:** `EcocCert.Spec.CodeMatrix`, `EcocCert.Proofs.CodeMatrix`
- **Key Theorems:**
  - `ec08_codeword_separation_valid` & `ec08_code_matrix_pairwise_sound`: Consumes `ConstellationCore.PairwiseWitness.checkAllNatPairs_sound` and `CertComb.checkAll_sound` to prove every accepted matrix contains length-`L` bipolar words in `{-1, +1}` with pairwise Hamming distance `>= dMin >= 2` (and hence strict pairwise distinctness).
  - Zero-axiom concrete certificates (`[]`): `hadamard7_dmin4_valid` (`K=4, L=7, d_min=4`), `hadamard8_dmin4_valid` (`K=8, L=8, d_min=4`), `bch743_dmin3_valid` (cyclic `1 + x + x^3` BCH-`(7,4,3)` subset, `K=4, L=7`, pairwise distances `{3, 4}`, `d_min=3`), `onehot4_dmin2_valid` (`K=4, L=4, d_min=2`), and `p4_all_safe`.

### 2.5 Pillar P5: Compositional Safety, `LinAlg` Bridge & Dual-TCB Anti-Goodhart (`EC09`, `EC10`)
- **Modules:** `EcocCert.Proofs.Compositional`, `EcocCert.Spec.VectorSchema`
- **Key Theorems:**
  - `p5_linalg_dot_margin_bridge` & `p5_bipolar_diff_term_eq`: Consumes `ConstellationCore.LinAlg.dotIntList` and `sumInt` to prove `<wY, s> - <wC, s> = sumInt (diffProdList wY wC s)` and that each bipolar term satisfies `(y - c) * s = if y = c then 0 else 2 * (y * s)` over `Int`.
  - `ec09_compositional_4pillar_ecoc_cert`: Composes `p1_all_safe`, `p2_all_safe`, `p3_all_safe`, and `p4_all_safe` into `Ec09CompositionalSafeSpec`.
  - `ec10_anti_goodhart_dual_tcb_v170` & `ec10_dual_tcb_gaming_witness` (`[]` zero axioms): Proves that enforcing `<= 5.0%` Tier-1 on project-owned code strictly implies `<= 5.0%` inclusive of the `4,806` stripped code LOC vendored canon (`VENDOR_CORE_V170_CODE_LOC`), and constructively exhibits a `200 / 2,000 = 10%` bloated spec that would falsely pass an inclusive gate (`4,000 <= 6,806`).
  - `p5_ecoc_master_crown`: Unites concrete codebooks, soft-over-hard dominance, `8/8` `BugCert` slot passes, `128/128` golden-vector self-parity (`golden_vectors_self_parity`), and `EC10`.

## 3. Exact Per-Module Axiom Audit (`VerifyAxioms.lean` & `Challenge.lean`)

| Module Namespace | Zero-Axiom (`[]`) | `[propext]` | `Classical.choice` | `Quot.sound` | Total Audited |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `EcocCert.Proofs.IntervalMargin` | 0 | 9 | 0 | 0 | 9 |
| `EcocCert.Proofs.HardDecoding` | 1 | 7 | 0 | 0 | 8 |
| `EcocCert.Proofs.SoftDecoding` | 0 | 9 | 0 | 0 | 9 |
| `EcocCert.Proofs.CodeMatrix` | 5 | 3 | 0 | 0 | 8 |
| `EcocCert.Proofs.Compositional` | 2 | 6 | 0 | 0 | 8 |
| `EcocCert.Spec.VectorSchema` | 0 | 4 | 0 | 0 | 4 |
| `EcocCert.BugInjection` | 13 | 14 | 0 | 0 | 27 |
| **Total (`lean/VerifyAxioms.lean`)** | **21** | **52** | **0** | **0** | **73** |
| **Palomar Replay (`lean/Challenge.lean`)** | **10** | **24** | **0** | **0** | **34** |

## 4. Constructive Mutant Disproofs (`W1`–`W8`) & Negative Controls

Every weakened variant `W1`–`W8` in [`lean/EcocCert/BugInjection/All.lean`](../lean/EcocCert/BugInjection/All.lean) defines a guarded soundness predicate over unsafe inputs, proves **universal clean safety** `∀ x, wKCleanSafe x = true` (`w1_clean_forall_safe`–`w8_clean_forall_safe`, aggregated in `ec_all_eight_clean_universally_safe`), and pairs a concrete counterexample witness proving `clean ≠ buggy` (`clean_ne_buggy_of_bool_witness`) and `¬ ∀ x, wKBuggySafe x = true` (`disproof_forall_bool`), mirrored by `8/8` independent failing Lean negative controls under `lean/neg/neg_01..08_*.lean`:

| Slot | Weakened Bug Class | Witness Summary | Disproof Theorem | Negative Control |
| :--- | :--- | :--- | :--- | :--- |
| **W1** | Inward negative interval padding (`EC01`) | `pad = -3/4` | `w1_buggy_disproved` (`[]`) | `neg_01_inward_padding.lean` |
| **W2** | Hard-decoding tie boundary (`2*t <= dMin`, `EC02`) | `dMin = 4, t = 2, dHy = 2` | `w2_buggy_disproved` (`[]`) | `neg_02_hard_tie.lean` |
| **W3** | Off-by-one order statistic `r_{(t+2)}` (`EC03`) | `dMin = 5, eps = 4/10 > r_3 = 3/10` | `w3_buggy_disproved` (`[]`) | `neg_03_order_stat_exceeded.lean` |
| **W4** | Upper-bound soft check (`hi > 0`, `EC04`) | `[-4/5,1/5] + 2×[1/5,4/5]` (`lo = -2/5`) | `w4_buggy_disproved` (`[propext]`) | `neg_04_soft_neg_lower.lean` |
| **W5** | Hard-only failure on weak flips (`EC05`) | `dMin = 3`, 2 weak `[-1/5,0]` + `[9/10,1]` | `w5_buggy_disproved` (`[propext]`) | `neg_05_hard_only_fails.lean` |
| **W6** | Claiming `d_min / 2` flips on One-Hot (`EC06`) | `dOnehot = 2, t = 1` | `w6_buggy_disproved` (`[]`) | `neg_06_onehot_no_flip.lean` |
| **W7** | Unpadded IEEE-754 false positive (`EC07`) | `sFp = 1/2000, epsFp = epsPad = 1/1000` | `w7_buggy_disproved` (`[]`) | `neg_07_unpadded_fp_trap.lean` |
| **W8** | Omitting pairwise separation (`EC08`) | Duplicate `[[1,-1,1],[1,-1,1]]` | `w8_buggy_disproved` (`[]`) | `neg_08_duplicate_codeword.lean` |

## 5. Golden-Vector Parity & Read-Only Channel-1 ECOC Calibration Audit

- **Lean-to-Python Differential Parity (`artifacts/parity_receipt.json`):** `emit_golden_vectors` emits `128` balanced vectors (`64` accept + `64` reject; `16` per invariant `EC01`–`EC08`, `SHA-256 = af46dc36c6ce50231646dea9890664cb3ea54c56405c936d272805bd2a05af6a`). Python `python/ecoc_cert.py` (`fractions.Fraction` + `math.nextafter`, zero third-party deps) achieves **`128/128` exact agreement (`pearson_r = 1.0`, `max_abs_drift = 0.0`)**.
- **Read-Only Channel-1 ECOC Audit (`artifacts/channel1_ecoc_audit_receipt.json`):** Strictly read-only (`?mode=ro`, `0` external writes, `0 B` GPU) deterministic calibration over calibrated sorted per-bit radii demonstrates `1.0×` (`OneHot-4`), **`2.5×`** (`BCH-7-4-3` & `Hadamard-7`: `1/10 -> 1/4`), and **`3.0×`** (`Hadamard-8`: `2/25 -> 6/25`) ECOC-HD certified radius amplification, confirms Hadamard-7 ECOC-SD (`[11/10, 2] > 0`) dominates ECOC-HD (`t = 1` broken by `2` weak/flipped bits), and confirms outward IEEE-754 ULP-4 widening rejects the `1/2000` vs `1/1000` rounding mirage while accepting `0.5`.

## 6. References

1. Shijie Liu, Tansu Alpcan, Christopher Leckie, and Sarah Erfani. *Correcting Errors, Correctly: Certified Robustness for Error-Correcting Output Codes*. arXiv preprint `arXiv:2612.21457`, December 2026. https://arxiv.org/abs/2612.21457
2. Thomas G. Dietterich and Ghulum Bakiri. *Solving Multiclass Learning Problems via Error-Correcting Output Codes*. Journal of Artificial Intelligence Research (JAIR), 2:263–286, 1995. https://doi.org/10.1613/jair.105
3. Jeremy M. Cohen, Elan Rosenfeld, and J. Zico Kolter. *Certified Adversarial Robustness via Randomized Smoothing*. Proceedings of the 36th International Conference on Machine Learning (ICML), PMLR 97:1310–1320, 2019. https://arxiv.org/abs/1902.02918
4. Leonardo de Moura and Sebastian Ullrich. *The Lean 4 Theorem Prover and Programming Language*. In Automated Deduction – CADE 28, Lecture Notes in Computer Science, vol. 12699, pp. 625–635, Springer, 2021. https://doi.org/10.1007/978-3-030-79876-5_37
5. IEEE. *IEEE Standard for Floating-Point Arithmetic*. IEEE Std 754-2019 (Revision of IEEE 754-2008), pp. 1–84, July 2019. https://doi.org/10.1109/IEEESTD.2019.8766229
