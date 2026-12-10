import LambertDigits.Additive.Model.TamePairRates

/-! # The existing tame pair boundary rate on every fixed near dilation set -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel

/-- Paper: prop:arith-interface (Proposition 3.3(i)).
Every full or near dilation evaluates the same collision statistic
between Y and 2Y. -/
theorem tameDilationScaleBounds {Y η : ℝ} (hY : 0 ≤ Y) (hηhalf : η ≤ 1/2)
    {d : ℕ} (hd : d ∈ words Y η) : Y ≤ N Y / d ∧ N Y / d ≤ 2*Y := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast dilations_pos hd
  have hdD : (d : ℝ) ≤ D Y := by exact_mod_cast dilations_le hd
  have hnear := dilations_restricted hd
  have hDhalf : (D Y : ℝ) ≤ 2*d := by
    have hD := Nat.cast_nonneg (α := ℝ) (D Y)
    nlinarith
  constructor
  · apply (le_div_iff₀ hdpos).mpr
    have hm := mul_le_mul_of_nonneg_right hdD hY
    change Y*d ≤ (D Y : ℝ)*Y
    nlinarith
  · apply (div_le_iff₀ hdpos).mpr
    have hm := mul_le_mul_of_nonneg_right hDhalf hY
    change (D Y : ℝ)*Y ≤ 2*Y*d
    nlinarith

/-- Paper: prop:arith-interface (Proposition 3.3(i)).
The established logarithmic pair-boundary majorant is uniform on every
fixed full or near family; no new tail estimate is introduced. -/
theorem tamePlusBoundaryMeanBound (C : ℕ) (η : ℝ)
    (hη : 0 < η) (hηhalf : η ≤ 1/2) :
    ∀ᶠ Y : ℝ in atTop, collisionBoundaryMean_f C Y η ≤
      (C : ℝ)*collisionBoundaryMajorant Y := by
  filter_upwards [eventually_ge_atTop (5 : ℝ),
    lambda_tendsto.eventually_ge_atTop ((LambertDigits.Additive.Model.TameParameters.K C : ℝ)+2),
    lambda_sq_div_Y_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ)<1/2))]
    with Y hY hlambda hratio
  have hY0 : 0 < Y := by linarith
  have hL : (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ)+1 ≤ Y := by
    have hh := (div_le_iff₀ hY0).mp hratio
    linarith [LambertDigits.Additive.Model.TameParameters.LPrime_add_one_le_two_lambda_sq C hlambda]
  have hM : (0 : ℝ) < M Y η := by
    exact_mod_cast M_pos Y hη (by linarith : η ≤ 1)
  unfold collisionBoundaryMean_f
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ ∑ d ∈ words Y η, (C : ℝ)*collisionBoundaryMajorant Y := by
      apply sum_le_sum
      intro d hd
      have hscale := tameDilationScaleBounds hY0.le hηhalf hd
      exact collisionBoundary_f_le_majorant C hY hlambda hscale.1 hscale.2 hL
    _ = _ := by simp only [sum_const, nsmul_eq_mul, M]; ring

/-- Paper: prop:arith-interface (Proposition 3.3(i)). -/
theorem tamePlusBoundaryMeanTendsto (C : ℕ) (η : ℝ)
    (hη : 0 < η) (hηhalf : η ≤ 1/2) :
    Tendsto (fun Y => collisionBoundaryMean_f C Y η) atTop (𝓝 0) := by
  have hlim : Tendsto (fun Y : ℝ => (C : ℝ)*collisionBoundaryMajorant Y) atTop (𝓝 0) := by
    simpa only [mul_zero] using collisionBoundaryMajorant_tendsto.const_mul (C : ℝ)
  apply squeeze_zero' ?_ (tamePlusBoundaryMeanBound C η hη hηhalf) hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
  exact collisionBoundaryMean_f_nonneg C hY η

end LambertDigits.Pairs.Arithmetic
