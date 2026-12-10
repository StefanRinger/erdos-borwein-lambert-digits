import LambertDigits.NumberFields.Binary.Law.RationalNaturalWeights
import LambertDigits.Partial.RationalKernelHalving

/-! # Exact Poisson halving on the original rational grid

The zero gap and both signs are retained until after the Poisson expectation. -/
noncomputable section
open Finset LambertDigits.Collision
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Binary.Law.WeightedPoisson
set_option backward.isDefEq.respectTransparency false
variable {ι : Type} [Fintype ι] (w : ι → ℕ)
open LambertDigits.Partial (rationalSymmetricKernelSum)

/-- The positive-gap kernel sum on the literal slope `r/t`. -/
def rationalPositiveKernelSum (r t : ℕ) (A : ℤ → ℂ) (μ : ι → ℝ) (L : ℝ) (K : ℕ) : ℂ :=
  ∑ b ∈ Icc 1 K, A b * rawMean w μ
    (fun J => kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t))

/-- Evenness is preserved by the genuine weighted difference law. -/
theorem mean_kernel_plus_eq_minus (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (L b : ℝ) :
    mean w μ hμ (fun J => kernel L ((J : ℝ) + b)) =
      mean w μ hμ (fun J => kernel L ((J : ℝ) - b)) := by
  have hh := mean_reflection w μ hμ (fun J => kernel L ((J : ℝ) - b))
  have he : (fun J : ℤ => kernel L (((-J : ℤ) : ℝ) - b)) =
      (fun J : ℤ => kernel L ((J : ℝ) + b)) := by
    funext J
    rw [Int.cast_neg, show -(J : ℝ) - b = -((J : ℝ) + b) by ring, kernel_even]
  rw [he] at hh
  exact hh

/-- The actual symmetric Poisson expectation is exactly zero-gap plus
twice the positive-gap sum, also at the fixed fractional grid.
-/
theorem rationalKernelHalvingIdentity (r t : ℕ) {μ : ι → ℝ} {L : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hL : 0 < L) (K : ℕ) (A : ℤ → ℂ)
    (hA : ∀ b, ‖A b‖ ≤ 1) (heven : ∀ b, A (-b) = A b) :
    rawMean w μ (rationalSymmetricKernelSum r t A L K) =
      A 0 * rawMean w μ (fun J => kernel L J) +
        2 * rationalPositiveKernelSum w r t A μ L K := by
  simp only [rawMean_eq_mean w μ hμ]
  obtain ⟨C, hC, hk⟩ := kernel_uniform_bound
  let S : Finset ℕ := Icc 1 K
  let F : ℕ → ℤ → ℂ := fun b J =>
    A b * kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t) +
      A (-(b : ℤ)) * kernel L ((J : ℝ) + (r : ℝ) * (b : ℝ) / t)
  have hm (b : ℤ) (x : ℝ) : ‖A b * kernel L x‖ ≤ C / L := by
    rw [norm_mul]
    exact ((mul_le_mul_of_nonneg_right (hA b) (norm_nonneg _)).trans_eq
      (one_mul _)).trans (hk L hL x)
  have hF (b : ℕ) (J : ℤ) : ‖F b J‖ ≤ 2 * (C / L) := by
    exact (norm_add_le _ _).trans (by have h₁ := hm b ((J : ℝ) - (r : ℝ) * b / t); have h₂ := hm (-(b : ℤ)) ((J : ℝ) + (r : ℝ) * b / t); linarith)
  have hsum (J : ℤ) : ‖∑ b ∈ S, F b J‖ ≤ (S.card : ℝ) * (2 * (C / L)) := by
    calc
      _ ≤ ∑ b ∈ S, ‖F b J‖ := norm_sum_le _ _
      _ ≤ ∑ _b ∈ S, 2 * (C / L) := sum_le_sum (fun b hb => hF b J)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  change mean w μ hμ (fun J => A 0 * kernel L J + ∑ b ∈ S, F b J) = _
  rw [mean_add w μ hμ _ _ (fun J => hm 0 J) hsum,
    mean_const_mul w μ hμ]
  rw [mean_finset_sum w μ hμ S F (fun _ => 2 * (C / L))
    (fun b hb J => hF b J)]
  have he (b : ℕ) : mean w μ hμ (F b) =
      2 * (A b * mean w μ hμ (fun J => kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t))) := by
    dsimp only [F]
    rw [mean_add w μ hμ _ _
      (fun J => hm b ((J : ℝ) - (r : ℝ) * (b : ℝ) / t))
      (fun J => hm (-(b : ℤ)) ((J : ℝ) + (r : ℝ) * (b : ℝ) / t)),
      mean_const_mul w μ hμ, mean_const_mul w μ hμ,
      mean_kernel_plus_eq_minus w μ hμ, heven]
    ring
  simp_rw [he]
  rw [← mul_sum]
  rfl

/-- Subtracting the genuine zero gap gives the positive unordered half.
-/
theorem rationalKernelHalvingBound (r t : ℕ) {μ : ι → ℝ} {L a b : ℝ} {K : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hL : 0 < L) (A : ℤ → ℂ)
    (hA : ∀ c, ‖A c‖ ≤ 1) (heven : ∀ c, A (-c) = A c) (m : ℂ)
    (hsym : ‖rawMean w μ (rationalSymmetricKernelSum r t A L K) - m‖ ≤ a)
    (hzero : ‖A 0 * rawMean w μ (fun J => kernel L J)‖ ≤ b) :
    ‖rationalPositiveKernelSum w r t A μ L K - m / 2‖ ≤ (a + b) / 2 := by
  have he := rationalKernelHalvingIdentity w r t hμ hL K A hA heven
  have hd : rationalPositiveKernelSum w r t A μ L K - m / 2 =
      ((rawMean w μ (rationalSymmetricKernelSum r t A L K) - m) -
        A 0 * rawMean w μ (fun J => kernel L J)) / 2 := by
    rw [he]
    ring
  rw [hd, norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  exact div_le_div_of_nonneg_right
    ((norm_sub_le _ _).trans (add_le_add hsym hzero)) (by norm_num : (0 : ℝ) ≤ 2)

end LambertDigits.NumberFields.Binary.Law.WeightedPoisson
