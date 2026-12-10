import LambertDigits.Additive.ArcHighFrequency

/-! # Actual source-window boundaries for the c-arc pair decomposition -/
noncomputable section
open Filter LambertDigits.Collision LambertDigits.Additive.Model
open scoped Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
literal unordered source-pair error is bounded by the source boundary,
the actual low c-arc kernel error and the actual high c-arc contribution. -/
theorem arcCollisionErrorBound (f : ℕ → ℕ) {c : ℕ} (hc : 0<c)
    {X u : ℝ} (hL : 4≤L₀ X) (hu : 0<u) (target : ℝ) :
    |C_f f u-target| ≤ farF f X u+(LambertDigits.Collision.H X : ℝ)^2/u+
      ‖arcLowContribution f c X u-(target : ℂ)‖+‖arcHighContribution f c X u‖ := by
  have hfull := arcFullContributionEqLowAddHigh f hc hL u
  have hnorm : ‖(C_f f u : ℂ)-arcFullContribution f c X u‖ =
      |C_f f u-fullPlusShortSumF f X u| := by
    rw [arcFullContributionEqCount f hc,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs]
  have hdecomp : (C_f f u : ℂ)-(target : ℂ) =
      ((C_f f u : ℂ)-arcFullContribution f c X u)+
        (arcLowContribution f c X u-(target : ℂ))+arcHighContribution f c X u := by
    rw [hfull]
    ring
  have ht := norm_add_le ((C_f f u : ℂ)-arcFullContribution f c X u)
    (arcLowContribution f c X u-(target : ℂ))
  have ht' := norm_add_le
    (((C_f f u : ℂ)-arcFullContribution f c X u)+
      (arcLowContribution f c X u-(target : ℂ))) (arcHighContribution f c X u)
  rw [←hdecomp,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at ht'
  rw [hnorm] at ht
  have hb := c_f_sub_full_plus_short_sum f (X := X) hu
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
actual source-window and large-gap errors vanish uniformly throughout
the square-root scale window for every tame additive function. -/
theorem arcCollisionBoundaryUniform {f : ℕ → ℕ} (hf : additive f)
    (C : ℕ) (hC : 1≤C)
    (hbound : ∀ p v : ℕ, p.Prime → 1≤v → f (p^v)≤C*v)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X≤u → u≤X →
      farF f X u+(LambertDigits.Collision.H X : ℝ)^2/u≤ε := by
  filter_upwards [(far_error_f_tendsto C hC).eventually
      (ge_mem_nhds (show 0<ε/2 by positivity)),
    H_sq_div_sqrt_tendsto.eventually
      (ge_mem_nhds (show 0<ε/2 by positivity)),
    eventually_ge_atTop (1 : ℝ)] with X hFar hEnd hX
  intro u hu huX
  have hu1 : 1≤u := (Real.one_le_sqrt.mpr hX).trans hu
  have hsqrt : 0<Real.sqrt X :=
    lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hX)
  have hfar := far_f_le hf hC hbound hu1 huX
  have hend : (LambertDigits.Collision.H X : ℝ)^2/u ≤
      (LambertDigits.Collision.H X : ℝ)^2/Real.sqrt X :=
    div_le_div_of_nonneg_left (sq_nonneg _) hsqrt hu
  linarith

end LambertDigits.Additive
#print axioms LambertDigits.Additive.arcCollisionErrorBound
#print axioms LambertDigits.Additive.arcCollisionBoundaryUniform
