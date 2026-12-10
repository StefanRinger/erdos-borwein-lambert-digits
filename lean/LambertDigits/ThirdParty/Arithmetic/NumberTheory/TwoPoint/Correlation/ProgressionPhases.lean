/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ProgressionFourier

/-! # Progression masks after numerical phase tests
-/

namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

noncomputable section

lemma progression_phase_atom {ι : Type*} (ℓ : ℕ) [NeZero ℓ]
    (r : ι → ZMod ℓ) (K : ι → ℤ → ℂ) (i : ι) (n : ℤ) :
    (if (n : ZMod ℓ) = r i then K i n else 0) =
      (ℓ : ℂ)⁻¹ * ∑ a : ZMod ℓ,
        ZMod.stdAddChar (-(a * r i)) *
          (ZMod.stdAddChar (a * (n : ZMod ℓ)) * K i n) := by
  have hi := congrArg (fun z : ℂ => z * K i n)
    (zmod_indicator_fourier ℓ (n : ZMod ℓ) (r i))
  simp only [ite_mul, one_mul, zero_mul] at hi
  rw [hi, mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have he : a * ((n : ZMod ℓ) - r i) = -(a * r i) + a * n := by ring
  rw [he, AddChar.map_add_eq_mul]
  ring

lemma progression_phase_sum {ι : Type*} (s : Finset ι) (T : ι → Finset ℤ)
    (ℓ : ℕ) [NeZero ℓ] (r : ι → ZMod ℓ) (K : ι → ℤ → ℂ) :
    (∑ i ∈ s, ∑ n ∈ T i, if (n : ZMod ℓ) = r i then K i n else 0) =
      (ℓ : ℂ)⁻¹ * ∑ a : ZMod ℓ, ∑ i ∈ s,
        ZMod.stdAddChar (-(a * r i)) *
          ∑ n ∈ T i, ZMod.stdAddChar (a * (n : ZMod ℓ)) * K i n := by
  have hfirst (i : ι) :
      (∑ n ∈ T i, if (n : ZMod ℓ) = r i then K i n else 0) =
        (ℓ : ℂ)⁻¹ * ∑ n ∈ T i, ∑ a : ZMod ℓ,
          ZMod.stdAddChar (-(a * r i)) *
            (ZMod.stdAddChar (a * (n : ZMod ℓ)) * K i n) := by
    simp_rw [progression_phase_atom ℓ r K]
    rw [← Finset.mul_sum]
  have hsecond (i : ι) :
      (∑ n ∈ T i, ∑ a : ZMod ℓ,
        ZMod.stdAddChar (-(a * r i)) *
          (ZMod.stdAddChar (a * (n : ZMod ℓ)) * K i n)) =
      ∑ a : ZMod ℓ, ZMod.stdAddChar (-(a * r i)) *
        ∑ n ∈ T i, ZMod.stdAddChar (a * (n : ZMod ℓ)) * K i n := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
  simp_rw [hfirst, hsecond]
  rw [← Finset.mul_sum, Finset.sum_comm]

/-- A graph test valid for all numerical phases and all modulations of the
first factor bounded by one is preserved without loss under every
progression mask depending on the edge index. -/
theorem progression_mask_from_phase_tests {ι : Type*}
    (s : Finset ι) (T : ι → Finset ℤ) (K : ι → ℤ → ℂ)
    (ℓ : ℕ) [NeZero ℓ] (r : ι → ZMod ℓ) (B : ℝ)
    (htest : ∀ (ξ : ι → ℂ) (u : ℤ → ℂ),
      (∀ i ∈ s, ‖ξ i‖ ≤ 1) → (∀ n, ‖u n‖ ≤ 1) →
      ‖∑ i ∈ s, ξ i * ∑ n ∈ T i, u n * K i n‖ ≤ B) :
    ‖∑ i ∈ s, ∑ n ∈ T i, if (n : ZMod ℓ) = r i then K i n else 0‖ ≤ B := by
  rw [progression_phase_sum s T ℓ r K, norm_mul, norm_inv, Complex.norm_natCast]
  have hℓ : (ℓ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  calc
    (ℓ : ℝ)⁻¹ * ‖∑ a : ZMod ℓ, ∑ i ∈ s,
        ZMod.stdAddChar (-(a * r i)) *
          ∑ n ∈ T i, ZMod.stdAddChar (a * (n : ZMod ℓ)) * K i n‖ ≤
      (ℓ : ℝ)⁻¹ * ∑ a : ZMod ℓ, ‖∑ i ∈ s,
        ZMod.stdAddChar (-(a * r i)) *
          ∑ n ∈ T i, ZMod.stdAddChar (a * (n : ZMod ℓ)) * K i n‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (ℓ : ℝ)⁻¹ * ∑ _a : ZMod ℓ, B := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro a _
      apply htest
      · intro i _
        simp only [ZMod.stdAddChar_apply, Circle.norm_coe, le_refl]
      · intro n
        simp only [ZMod.stdAddChar_apply, Circle.norm_coe, le_refl]
    _ = B := by simp [ZMod.card, hℓ]

end
end LambertDigits.Correlation.Construction
