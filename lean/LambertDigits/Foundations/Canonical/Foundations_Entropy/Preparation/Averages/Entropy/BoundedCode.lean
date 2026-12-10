import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Continuity
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.ZeroEntropy

/-!
# Finite entropy estimates for natural-valued word codes

Existing word codes take values in `ℕ` with a finite range. These wrappers apply
finite Pinsker and entropy continuity directly to that representation, avoiding
changes to the paper's observable or to the audited digit definitions.
-/

open Finset Real

namespace LambertDigits.Averages

/-- The paper's block entropy is the entropy of its finite vector of code masses.
-/
theorem blockEntropy_eq_finiteEntropy (B R : ℕ) (μ : ℕ → ℝ) :
    blockEntropy B R μ = finiteEntropy (fun v : Fin (B ^ R) => μ v) := by
  rw [finiteEntropy, Fin.sum_univ_eq_sum_range (fun v => negMulLog (μ v)) (B ^ R)]
  rfl

namespace Sample

variable {ι : Type*} (S : LambertDigits.Averages.Sample ι)

/-- A bounded natural-valued observable has total law mass one on its code range.
-/
theorem sum_law_range (X : ι → ℕ) (K : ℕ) (hX : ∀ i ∈ S.s, X i < K) :
    ∑ v ∈ range K, S.law X v = 1 := by
  unfold law
  rw [sum_fiberwise_of_maps_to (fun i hi => mem_range.mpr (hX i hi)) S.w, S.sum_w]

/-- Entropy of a bounded natural-valued code equals that of its finite law vector.
-/
theorem H_nat_eq_finiteEntropy (X : ι → ℕ) (K : ℕ) (hX : ∀ i ∈ S.s, X i < K) :
    S.H X = finiteEntropy (fun v : Fin K => S.law X v) := by
  rw [S.H_eq_sum_of_mapsTo X (range K) (fun i hi => mem_range.mpr (hX i hi)),
    finiteEntropy, Fin.sum_univ_eq_sum_range (fun v => negMulLog (S.law X v)) K]

/-- A bounded natural-valued code has entropy at most `log₂ K`.
-/
theorem H_nat_le_logb (X : ι → ℕ) (K : ℕ) (hX : ∀ i ∈ S.s, X i < K) :
    S.H X ≤ logb 2 K := by
  simpa only [card_range] using
    S.H_le_logb_card X (range K) (fun i hi => mem_range.mpr (hX i hi))

/-- Finite Pinsker for one natural-valued code probability.
The observable is unchanged; its finite range is supplied as a hypothesis.
-/
theorem abs_law_sub_uniform_sq_le_entropy_gap (X : ι → ℕ) {K : ℕ} (hK : 0 < K)
    (hX : ∀ i ∈ S.s, X i < K) {v : ℕ} (hv : v < K) :
    |S.law X v - 1 / (K : ℝ)| ^ 2 ≤ 4 * log 2 * (logb 2 K - S.H X) := by
  let : NeZero K := ⟨hK.ne'⟩
  let p : Fin K → ℝ := fun a => S.law X a
  let q : Fin K → ℝ := fun _ => 1 / (K : ℝ)
  have hp : ∑ a, p a = 1 := by
    change (∑ a : Fin K, S.law X a) = 1
    rw [Fin.sum_univ_eq_sum_range (fun a => S.law X a) K]
    exact S.sum_law_range X K hX
  have hq : ∑ a, q a = 1 := by simpa only [Fintype.card_fin] using sum_uniform (α := Fin K)
  have hKL := finiteL1_sq_le_four_mul_finiteKL p q (fun a => S.law_nonneg X a)
    (fun _ => by dsimp [q]; positivity) hp hq
  have heq := finiteKL_uniform_eq_entropy_gap p hp
  simp only [Fintype.card_fin] at heq
  change finiteKL p q = _ at heq
  rw [heq, ← S.H_nat_eq_finiteEntropy X K hX] at hKL
  have habs := abs_sub_le_finiteL1 p q (⟨v, hv⟩ : Fin K)
  have hs := mul_self_le_mul_self (abs_nonneg _) habs
  rw [pow_two] at hKL
  simpa only [pow_two, mul_assoc] using hs.trans hKL

/-- Uniform epsilon-delta continuity directly for bounded natural-valued codes. The samples may depend on threshold proofs.
-/
theorem exists_delta_H_nat_of_law_close {κ : Type*} {K : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (S : LambertDigits.Averages.Sample ι) (Q : LambertDigits.Averages.Sample κ)
      (X : ι → ℕ) (Y : κ → ℕ), (∀ i ∈ S.s, X i < K) →
      (∀ i ∈ Q.s, Y i < K) → (∀ v < K, |S.law X v - Q.law Y v| ≤ δ) →
        |S.H X - Q.H Y| ≤ ε := by
  obtain ⟨δ, hδ, hcont⟩ := exists_delta_finiteEntropy (α := Fin K) hε
  refine ⟨δ, hδ, ?_⟩
  intro S Q X Y hX hY hclose
  rw [S.H_nat_eq_finiteEntropy X K hX, Q.H_nat_eq_finiteEntropy Y K hY]
  exact hcont _ _ (fun a => ⟨S.law_nonneg X a, S.law_le_one X a⟩)
    (fun a => ⟨Q.law_nonneg Y a, Q.law_le_one Y a⟩) (fun a => hclose a a.isLt)

end Sample

/-- The dyadic code law is the observable law of its empirical sample.
-/
theorem dyadicSample_law_wordCode (B R : ℕ) (α N : ℝ) (hN : 1 ≤ N) (v : ℕ) :
    (dyadicSample N hN).law (fun m => wordCode B R ((B : ℝ) ^ m * α)) v =
      dyadicFreq B R α N v := by
  rw [dyadicSample, Sample.ofWeights_law]
  simp only [dyadicFreq, sum_const, nsmul_eq_mul, mul_one]

/-- Dyadic block entropy is nonnegative.
-/
theorem blockEntropy_dyadicFreq_nonneg {B : ℕ} (hB : 0 < B) (R : ℕ) (α N : ℝ)
    (hN : 1 ≤ N) : 0 ≤ blockEntropy B R (dyadicFreq B R α N) := by
  rw [blockEntropy_dyadicFreq_eq hB R α N hN]
  exact Sample.H_nonneg _ _

/-- Maximal entropy bounds every dyadic word law.
-/
theorem blockEntropy_dyadicFreq_le {B : ℕ} (hB : 0 < B) (R : ℕ) (α N : ℝ)
    (hN : 1 ≤ N) : blockEntropy B R (dyadicFreq B R α N) ≤ R * logb 2 B := by
  rw [blockEntropy_dyadicFreq_eq hB R α N hN]
  have h := (dyadicSample N hN).H_nat_le_logb
    (fun m => wordCode B R ((B : ℝ) ^ m * α)) (B ^ R) (fun m _ => wordCode_lt hB R _)
  simpa only [Nat.cast_pow, logb_pow] using h

/-- The entropy deficit of a dyadic law controls each actual code probability.
-/
theorem abs_dyadicFreq_sub_uniform_sq_le {B : ℕ} (hB : 0 < B) (R : ℕ) (α N : ℝ)
    (hN : 1 ≤ N) {v : ℕ} (hv : v < B ^ R) :
    |dyadicFreq B R α N v - 1 / (B : ℝ) ^ R| ^ 2 ≤
      4 * log 2 * (R * logb 2 B - blockEntropy B R (dyadicFreq B R α N)) := by
  have h := (dyadicSample N hN).abs_law_sub_uniform_sq_le_entropy_gap
    (fun m => wordCode B R ((B : ℝ) ^ m * α)) (pow_pos hB R)
      (fun m _ => wordCode_lt hB R _) hv
  rw [dyadicSample_law_wordCode, ← blockEntropy_dyadicFreq_eq hB R α N hN] at h
  simpa only [Nat.cast_pow, logb_pow] using h

end LambertDigits.Averages
