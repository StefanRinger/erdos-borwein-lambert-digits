import LambertDigits.Probability.Foundations

/-! # Explicit optimization of the finite entropic-variation bound -/
noncomputable section
open Real
namespace LambertDigits.Probability

/-- The whole family of admissible θ bounds implies the optimized bound.
For K>0 the chosen value is `K/(C*K+sqrt(V*K))`, algebraically equal to
the paper choice; for K=0 a positive test parameter is chosen depending
on a hypothetically positive error. Neither a limit theorem nor an
assumption of positive entropy is needed. -/
theorem entropy_bound_optimized {R C K V : ℝ}
    (hC : 0 < C) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (h : ∀ θ : ℝ, 0 < θ → θ ≤ 1 / C → |R| ≤ K / θ + θ * V) :
    |R| ≤ C * K + 2 * sqrt (V * K) := by
  by_cases hK0 : K = 0
  · subst K
    simp only [mul_zero, sqrt_zero, add_zero]
    by_contra hn
    have hR : 0 < |R| := lt_of_not_ge hn
    let θ := min (1 / C) (|R| / (2 * (V + 1)))
    have hd : 0 < 2 * (V + 1) := by positivity
    have hθ : 0 < θ := lt_min (one_div_pos.2 hC) (div_pos hR hd)
    have hθC : θ ≤ 1 / C := min_le_left _ _
    have hθR : θ * (2 * (V + 1)) ≤ |R| :=
      (le_div_iff₀ hd).1 (min_le_right _ _)
    have hb := h θ hθ hθC
    simp only [zero_div, zero_add] at hb
    nlinarith
  · have hKp : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    let t := sqrt (V * K)
    let d := C * K + t
    have ht : 0 ≤ t := sqrt_nonneg _
    have ht2 : t ^ 2 = V * K := sq_sqrt (mul_nonneg hV hK)
    have hd : 0 < d := add_pos_of_pos_of_nonneg (mul_pos hC hKp) ht
    let θ := K / d
    have hθ : 0 < θ := div_pos hKp hd
    have hθC : θ ≤ 1 / C := by
      apply (div_le_div_iff₀ hd hC).2
      dsimp only [d]
      nlinarith
    have hKθ : K / θ = d := by
      dsimp only [θ]
      field_simp
    have hθV : θ * V ≤ t := by
      dsimp only [θ]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hd).2
      dsimp only [d]
      nlinarith [mul_nonneg (mul_nonneg hC.le hK) ht]
    have hb := h θ hθ hθC
    rw [hKθ] at hb
    dsimp only [d] at hb
    change |R| ≤ C * K + 2 * t
    linarith

end LambertDigits.Probability
