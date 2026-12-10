import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Joint
import Mathlib.Algebra.BigOperators.Fin

/-! # Uniform finite mixtures of samples

The averaged shifted measure in Lemma is represented by adjoining an independent
uniform finite index to the original sample. Gibbs' inequality gives entropy concavity
for this mixture, without introducing conditional entropy or measure theory.
-/

open Finset Real

namespace LambertDigits.Averages.Sample

variable {ι α β : Type*} [DecidableEq α] [DecidableEq β]
variable (S : LambertDigits.Averages.Sample ι)

/-- Adjoin an independent uniform index in `Fin K` to a finite sample.
-/
noncomputable def uniformExtension (K : ℕ) (hK : 0 < K) :
    LambertDigits.Averages.Sample (ι × Fin K) where
  s := S.s ×ˢ univ
  w := fun p => S.w p.1 / K
  w_nonneg := fun p hp => div_nonneg (S.w_nonneg p.1 (mem_product.mp hp).1)
    (Nat.cast_nonneg K)
  sum_w := by
    have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    rw [sum_product]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hterm : ∀ i, (K : ℝ) * (S.w i / K) = S.w i := fun i => by field_simp
    simp_rw [hterm]
    exact S.sum_w

/-- The extended sample's law is exactly the average of its component laws.
-/
theorem uniformExtension_law {K : ℕ} (hK : 0 < K) (X : ι × Fin K → α) (a : α) :
    (S.uniformExtension K hK).law X a =
      (∑ j : Fin K, S.law (fun i => X (i, j)) a) / K := by
  simp only [law, uniformExtension, sum_filter]
  rw [sum_product, sum_comm]
  simp only [sum_div, ite_div, zero_div]

/-- Every value of a fixed component occurs in the uniformly extended sample.
-/
theorem image_slice_subset_uniformExtension {K : ℕ} (hK : 0 < K)
    (X : ι × Fin K → α) (j : Fin K) :
    S.s.image (fun i => X (i, j)) ⊆ (S.uniformExtension K hK).s.image X := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  exact mem_image_of_mem X (mem_product.mpr ⟨hi, mem_univ _⟩)

/-- The component entropy is bounded by cross entropy against the mixture's law.
-/
theorem H_slice_mul_log_two_le {K : ℕ} (hK : 0 < K)
    (X : ι × Fin K → α) (j : Fin K) :
    S.H (fun i => X (i, j)) * log 2 ≤
      ∑ i ∈ S.s, S.w i * (-log ((S.uniformExtension K hK).law X (X (i, j)))) := by
  let U := S.uniformExtension K hK
  refine S.H_mul_log_two_le (fun i => X (i, j)) (U.law X)
    (fun a _ => U.law_nonneg X a) ?_ ?_
  · calc ∑ a ∈ S.s.image (fun i => X (i, j)), U.law X a
        ≤ ∑ a ∈ U.s.image X, U.law X a :=
          sum_le_sum_of_subset_of_nonneg (S.image_slice_subset_uniformExtension hK X j)
            (fun a _ _ => U.law_nonneg X a)
      _ = 1 := U.sum_law X
  · intro i hi hw
    have hKr : (0 : ℝ) < K := by exact_mod_cast hK
    have hwU : 0 < U.w (i, j) := div_pos hw hKr
    exact hwU.trans_le (U.w_le_law X (mem_product.mpr ⟨hi, mem_univ _⟩))

/-- The mixture's cross entropy is the uniform mean of component cross entropies.
-/
theorem H_uniformExtension_mul_log_two_mul {K : ℕ} (hK : 0 < K)
    (X : ι × Fin K → α) :
    (S.uniformExtension K hK).H X * log 2 * K =
      ∑ j : Fin K, ∑ i ∈ S.s,
        S.w i * (-log ((S.uniformExtension K hK).law X (X (i, j)))) := by
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [(S.uniformExtension K hK).H_mul_log_two_eq_sum, sum_mul]
  change ∑ p ∈ S.s ×ˢ univ,
      (S.w p.1 / K * (-log ((S.uniformExtension K hK).law X (X p)))) * K = _
  rw [sum_product, sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  field_simp

/-- Entropy concavity for a uniform finite mixture.
-/
theorem H_uniformExtension_ge_average {K : ℕ} (hK : 0 < K)
    (X : ι × Fin K → α) :
    (∑ j : Fin K, S.H (fun i => X (i, j))) / K ≤ (S.uniformExtension K hK).H X := by
  have hsum := sum_le_sum (fun j (_hj : j ∈ (univ : Finset (Fin K))) =>
    S.H_slice_mul_log_two_le hK X j)
  rw [← sum_mul, ← S.H_uniformExtension_mul_log_two_mul hK X] at hsum
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  rw [div_le_iff₀ hKr]
  exact le_of_mul_le_mul_right (by nlinarith) log_two_pos'

/-- Subadditivity in bits, without the conversion factor used by `H_pi_le_sum`.
-/
theorem H_pi_le_sum_bits {R : ℕ} (E : ι → Fin R → α) :
    S.H E ≤ ∑ j : Fin R, S.H (fun i => E i j) := by
  have h := S.H_pi_le_sum E
  rw [← sum_mul] at h
  exact le_of_mul_le_mul_right h log_two_pos'

/-- An observable determined by finitely many coordinates has entropy at most the sum
of their entropies.
-/
theorem H_le_sum_of_determined {R : ℕ} (X : ι → α) (E : ι → Fin R → β)
    (h : ∀ i ∈ S.s, ∀ j ∈ S.s, E j = E i → X j = X i) :
    S.H X ≤ ∑ k : Fin R, S.H (fun i => E i k) :=
  (S.H_le_of_determined X E h).trans (S.H_pi_le_sum_bits E)

end LambertDigits.Averages.Sample
