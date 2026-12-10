import LambertDigits.NumberFields.Binary.Law.PoissonExpectation
import LambertDigits.Collision.PeriodicKernelTruncation

/-! # Exact halving for the weighted prime-class kernel

reflection of the actual full source law gives
exactly the same half-period factor for arbitrary fixed integer weights.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.Law.WeightedPoisson
variable {ι : Type} [Fintype ι]
set_option backward.isDefEq.respectTransparency false

/-- The literal weighted expectation at each positive source gap. -/
def periodicKernelSum (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (A : ℤ → ℂ) (L : ℝ) (K : ℕ) : ℂ :=
  ∑ b ∈ Icc 1 K, A b * mean w μ hμ (fun J => kernel L ((J : ℝ) - (b : ℝ)))

/-- Reflecting the actual full source exchanges plus and minus gaps. -/
theorem kernel_plus_eq_minus (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (L b : ℝ) :
    mean w μ hμ (fun J => kernel L ((J : ℝ) + b)) =
      mean w μ hμ (fun J => kernel L ((J : ℝ) - b)) := by
  have h := mean_reflection w μ hμ (fun J => kernel L ((J : ℝ) - b))
  have he : (fun J : ℤ => kernel L ((-J : ℤ) - b)) =
      fun J : ℤ => kernel L ((J : ℝ) + b) := by
    funext J
    rw [Int.cast_neg, show -(J : ℝ) - b = -((J : ℝ) + b) by ring, kernel_even]
  rw [he] at h
  exact h

theorem periodicKernelSymmetricSum_identity (w : ι → ℕ) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) {L : ℝ} (hL : 0 < L) (K : ℕ) (A : ℤ → ℂ)
    (hA : ∀ b, ‖A b‖ ≤ 1) (heven : ∀ b, A (-b) = A b) :
    mean w μ hμ (periodicKernelSymmetricSum A L K) =
      A 0 * mean w μ hμ (fun J => kernel L J) +
        2 * periodicKernelSum w μ hμ A L K := by
  obtain ⟨C, hC, hk⟩ := kernel_uniform_bound
  let S : Finset ℕ := Icc 1 K
  let F : ℕ → ℤ → ℂ := fun b J =>
    A b * kernel L ((J : ℝ) - (b : ℝ)) +
      A (-(b : ℤ)) * kernel L ((J : ℝ) + (b : ℝ))
  have hm (b : ℤ) (x : ℝ) : ‖A b * kernel L x‖ ≤ C / L := by
    rw [norm_mul]
    exact ((mul_le_mul_of_nonneg_right (hA b) (norm_nonneg _)).trans_eq
      (one_mul _)).trans (hk L hL x)
  have hF (b : ℕ) (J : ℤ) : ‖F b J‖ ≤ 2 * (C / L) := by
    exact (norm_add_le _ _).trans (by have h₁ := hm b ((J : ℝ) - b); have h₂ := hm (-(b : ℤ)) ((J : ℝ) + b); linarith)
  have hsum (J : ℤ) : ‖∑ b ∈ S, F b J‖ ≤ (S.card : ℝ) * (2 * (C / L)) := by
    calc
      _ ≤ ∑ b ∈ S, ‖F b J‖ := norm_sum_le _ _
      _ ≤ ∑ _b ∈ S, 2 * (C / L) := sum_le_sum (fun b hb => hF b J)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  change mean w μ hμ (fun J => A 0 * kernel L J + ∑ b ∈ S, F b J) = _
  rw [mean_add w μ hμ _ _ (fun J => hm 0 J) hsum,
    mean_const_mul]
  rw [mean_finset_sum w μ hμ S F (fun _ => 2 * (C / L))
    (fun b hb J => hF b J)]
  have he (b : ℕ) : mean w μ hμ (F b) =
      2 * (A b * mean w μ hμ (fun J => kernel L ((J : ℝ) - (b : ℝ)))) := by
    dsimp only [F]
    rw [mean_add w μ hμ _ _
      (fun J => hm b ((J : ℝ) - (b : ℝ)))
      (fun J => hm (-(b : ℤ)) ((J : ℝ) + (b : ℝ))),
      mean_const_mul, mean_const_mul,
      kernel_plus_eq_minus, heven]
    ring
  simp_rw [he]
  rw [← mul_sum]
  rfl

theorem periodicKernelSum_half_bound (w : ι → ℕ) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) {L a b : ℝ} {K : ℕ} (hL : 0 < L) (A : ℤ → ℂ)
    (hA : ∀ c, ‖A c‖ ≤ 1) (heven : ∀ c, A (-c) = A c) (m : ℂ)
    (hsym : ‖mean w μ hμ (periodicKernelSymmetricSum A L K) - m‖ ≤ a)
    (hzero : ‖A 0 * mean w μ hμ (fun J => kernel L J)‖ ≤ b) :
    ‖periodicKernelSum w μ hμ A L K - m / 2‖ ≤ (a + b) / 2 := by
  have he := periodicKernelSymmetricSum_identity w μ hμ hL K A hA heven
  have hd : periodicKernelSum w μ hμ A L K - m / 2 =
      ((mean w μ hμ (periodicKernelSymmetricSum A L K) - m) -
        A 0 * mean w μ hμ (fun J => kernel L J)) / 2 := by
    rw [he]
    ring
  rw [hd, norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  exact div_le_div_of_nonneg_right
    ((norm_sub_le _ _).trans (add_le_add hsym hzero)) (by norm_num : (0 : ℝ) ≤ 2)

#print axioms periodicKernelSymmetricSum_identity
#print axioms periodicKernelSum_half_bound
end LambertDigits.NumberFields.Binary.Law.WeightedPoisson
