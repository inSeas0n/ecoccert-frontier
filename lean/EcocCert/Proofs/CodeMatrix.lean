/-
  EcocCert.Proofs.CodeMatrix — Pillar P4 Proofs: Bipolar ECOC Codeword Separation (EC08)
  via `ConstellationCore.PairwiseWitness` & `CertComb`, plus Concrete Certified
  Hadamard-7, Hadamard-8, BCH-(7,4,3), and One-Hot-4 Codebooks.
  Strictly Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import EcocCert.Spec.SecuritySpec
import EcocCert.Spec.CodeMatrix

namespace EcocCert.Proofs.CodeMatrix

open ConstellationCore
open ConstellationCore.CertComb
open ConstellationCore.PairwiseWitness
open EcocCert.Spec
open EcocCert.Spec.HardDecoding
open EcocCert.Spec.CodeMatrix

/-- Hamming distance of any codeword to itself is identically `0`. -/
theorem hammingDist_self : ∀ (w : List Int), hammingDist w w = 0
  | [] => rfl
  | x :: xs => by
    show (if decide (x = x) then 0 else 1) + hammingDist xs xs = 0
    have hEq : decide (x = x) = true := decide_eq_true_iff.mpr rfl
    rw [hEq, hammingDist_self xs]
    rfl

/-- EC08 Theorem: Any two codewords with Hamming distance `>= 2` are strictly distinct. -/
theorem ec08_codeword_separation_valid (w1 w2 : List Int) (h : 2 ≤ hammingDist w1 w2) :
    Ec08CodewordSepSpec w1 w2 := by
  intro heq
  subst heq
  rw [hammingDist_self w1] at h
  exact Nat.not_succ_le_zero 1 h

/-- Pairwise lifting via `ConstellationCore.PairwiseWitness.checkAllNatPairs_sound` and
    `CertComb.checkAll_sound`: every accepted code matrix has all valid bipolar words of length `L`
    and every distinct pair `(i < j)` separated by at least `dMin >= 2`. -/
theorem ec08_code_matrix_pairwise_sound (lenL dMin : Nat) (mat : List (List Int))
    (h : ec08CheckCodeMatrix lenL dMin mat = true) :
    2 ≤ dMin ∧
    (∀ w, w ∈ mat → isValidWordLen lenL w = true) ∧
    (∀ (i j : Nat) (hi : i < mat.length) (hj : j < mat.length),
      i < j → dMin ≤ hammingDist mat[i] mat[j] ∧ Ec08CodewordSepSpec mat[i] mat[j]) := by
  have h123 := bool_and_left h
  have hPairs := bool_and_right h
  have h12 := bool_and_left h123
  have hWords := bool_and_right h123
  have hdMin : 2 ≤ dMin := decide_eq_true_iff.mp (bool_and_left h12)
  have hAllWords : ∀ w, w ∈ mat → isValidWordLen lenL w = true :=
    checkAll_sound (isValidWordLen lenL) mat hWords
  have hAllPairs :=
    checkAllNatPairs_sound (codewordPairDistOk dMin) mat hPairs
  refine ⟨hdMin, hAllWords, ?_⟩
  intro i j hi hj hij
  have hdist : dMin ≤ hammingDist mat[i] mat[j] :=
    decide_eq_true_iff.mp (hAllPairs i j hi hj hij)
  exact ⟨hdist, ec08_codeword_separation_valid mat[i] mat[j] (Nat.le_trans hdMin hdist)⟩

/-- Concrete machine-checked codebook certificates (`rfl`, 0 axioms). -/
theorem hadamard7_dmin4_valid : ec08CheckCodeMatrix 7 4 hadamard7Matrix = true := rfl
theorem hadamard8_dmin4_valid : ec08CheckCodeMatrix 8 4 hadamard8Matrix = true := rfl
theorem bch743_dmin3_valid : ec08CheckCodeMatrix 7 3 bch743Matrix = true := rfl
theorem onehot4_dmin2_valid : ec08CheckCodeMatrix 4 2 oneHot4Matrix = true := rfl

/-- Pillar P4 Aggregate Safety Theorem. -/
theorem p4_all_safe :
    ec08CheckCodeMatrix 7 4 hadamard7Matrix = true ∧
    ec08CheckCodeMatrix 8 4 hadamard8Matrix = true ∧
    ec08CheckCodeMatrix 7 3 bch743Matrix = true ∧
    ec08CheckCodeMatrix 4 2 oneHot4Matrix = true :=
  ⟨hadamard7_dmin4_valid, hadamard8_dmin4_valid, bch743_dmin3_valid, onehot4_dmin2_valid⟩

end EcocCert.Proofs.CodeMatrix
