import LambertDigits.Foundations.Analytic.RealCoverageRoughness

/-! Literal real membership-loss rates. Elementary estimates copied from
MembershipScales; the actual scale, tolerance, and dilation are unchanged. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic.RealCoverage
set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:coverage (Lemma F.18), a literal membership-loss asymptotic.
-/
theorem dilationGeHalfExpSqrtEventually (scale : ℝ → ℝ) (hscale : Tendsto scale atTop atTop) :
    ∀ᶠ Y in atTop, Real.exp (Real.sqrt (logScale scale Y)) / 2 ≤ (dilation scale Y : ℝ) := by
  filter_upwards [(Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp
    (logScaleTendsto scale hscale))).eventually_ge_atTop 2] with Y hexp
  simp only [Function.comp_apply] at hexp
  have hf := Nat.lt_floor_add_one (Real.exp (Real.sqrt (logScale scale Y)))
  change Real.exp (Real.sqrt (logScale scale Y)) < (dilation scale Y : ℝ) + 1 at hf
  linarith

/-- Paper: lem:coverage (Lemma F.18), a literal membership-loss asymptotic.
-/
theorem logScaleRpowDivDilationTendstoZero (scale : ℝ → ℝ) (hscale : Tendsto scale atTop atTop) (s : ℝ) :
    Tendsto (fun Y => logScale scale Y ^ s / (dilation scale Y : ℝ)) atTop (𝓝 0) := by
  have hr : Tendsto (fun Y => logScale scale Y ^ s / Real.exp (Real.sqrt (logScale scale Y))) atTop (𝓝 0) := by
    apply ((isLittleO_rpow_exp_atTop (2 * s)).tendsto_div_nhds_zero.comp
      (Real.tendsto_sqrt_atTop.comp (logScaleTendsto scale hscale))).congr'
    filter_upwards [(logScaleTendsto scale hscale).eventually_gt_atTop 0] with Y hnu
    have he : (Real.sqrt (logScale scale Y)) ^ (2 * s) = logScale scale Y ^ s := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnu.le]
      congr 1
      ring
    simpa only [Function.comp_apply, he]
  have hu : Tendsto (fun Y => 2 * (logScale scale Y ^ s / Real.exp (Real.sqrt (logScale scale Y)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul 2
  apply squeeze_zero' (g := fun Y => 2 * (logScale scale Y ^ s / Real.exp (Real.sqrt (logScale scale Y))))
  · filter_upwards [(logScaleTendsto scale hscale).eventually_ge_atTop 0] with Y hnu
    exact div_nonneg (Real.rpow_nonneg hnu _) (Nat.cast_nonneg _)
  · filter_upwards [dilationGeHalfExpSqrtEventually scale hscale, (logScaleTendsto scale hscale).eventually_ge_atTop 0]
      with Y hD hnu
    calc
      _ ≤ logScale scale Y ^ s / (Real.exp (Real.sqrt (logScale scale Y)) / 2) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hnu _) (by positivity) hD
      _ = _ := by ring
  · exact hu

/-- Paper: lem:coverage (Lemma F.18), a literal membership-loss asymptotic.
-/
theorem variancePartLeEventually (scale : ℝ → ℝ) (hscale : Tendsto scale atTop atTop) (C : ℝ) :
    ∀ᶠ Y in atTop, (10 * logScale scale Y + C) / (tolerance scale Y : ℝ)^2 ≤ 11 * logScale scale Y ^ (-4 / 5 : ℝ) := by
  filter_upwards [(logScaleTendsto scale hscale).eventually_ge_atTop C, (logScaleTendsto scale hscale).eventually_ge_atTop 1]
    with Y hC hnu
  have hnu0 : 0 < logScale scale Y := by linarith
  have hL := Nat.le_ceil (logScale scale Y ^ (9 / 10 : ℝ))
  have hpow : logScale scale Y ^ (9 / 5 : ℝ) ≤ (tolerance scale Y : ℝ)^2 := by
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg hnu0.le _) hL 2
    have he : (logScale scale Y ^ (9 / 10 : ℝ))^2 = logScale scale Y ^ (9 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnu0.le]
      norm_num
    simpa only [he, tolerance] using hh
  calc
    _ ≤ (11 * logScale scale Y) / (tolerance scale Y : ℝ)^2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ (11 * logScale scale Y) / logScale scale Y ^ (9 / 5 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hnu0 _) hpow
    _ = 11 * (logScale scale Y ^ (1 : ℝ) / logScale scale Y ^ (9 / 5 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_sub hnu0]; norm_num

/-- Paper: lem:coverage (Lemma F.18), a literal membership-loss asymptotic.
-/
theorem memberOutBoundNonnegEventually (scale : ℝ → ℝ) (hscale : Tendsto scale atTop atTop) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ Y in atTop, 0 ≤ memberOutBound scale C Y := by
  filter_upwards [(logScaleTendsto scale hscale).eventually_ge_atTop 0] with Y hnu
  unfold memberOutBound
  positivity

/-- Paper: lem:coverage (Lemma F.18), a literal membership-loss asymptotic.
-/
theorem memberOutBoundLeEventually (scale : ℝ → ℝ) (hscale : Tendsto scale atTop atTop) (C : ℝ) :
    ∀ᶠ Y in atTop, memberOutBound scale C Y ≤ 2 / (dilation scale Y : ℝ) + 11 * logScale scale Y ^ (-4 / 5 : ℝ) := by
  filter_upwards [variancePartLeEventually scale hscale C] with Y hv
  exact add_le_add le_rfl hv

/-- Paper: lem:coverage (Lemma F.18), a literal membership-loss asymptotic.
-/
theorem memberOutBoundTendstoZero (scale : ℝ → ℝ) (hscale : Tendsto scale atTop atTop) {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (memberOutBound scale C) atTop (𝓝 0) := by
  have hD : Tendsto (fun Y => 2 / (dilation scale Y : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (dilationTendsto scale hscale))
  have hv : Tendsto (fun Y => 11 * logScale scale Y ^ (-4 / 5 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp (logScaleTendsto scale hscale)).const_mul 11
  exact squeeze_zero' (memberOutBoundNonnegEventually scale hscale hC) (memberOutBoundLeEventually scale hscale C)
    (by simpa only [add_zero] using hD.add hv)

end LambertDigits.Foundations.Analytic.RealCoverage
