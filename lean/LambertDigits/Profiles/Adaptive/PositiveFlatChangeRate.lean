import LambertDigits.Profiles.Adaptive.PositiveFlatJumps

/-! # A vanishing uniform majorant for the actual flat jump probability -/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto nu_tendsto)

/-- Paper: prop:positive (Proposition F.32), an explicit uniform
vanishing majorant, valid on every flat scale.
-/
def flatChangeRate (c Y : ℝ) : ℝ :=
  4/lambda Y^4 + 144*(nu Y^5/(lambda Y)^(1/4 : ℝ)) +
    12*(192/c+3)*(nu Y^4/sqrt (lambda Y))

/-- Paper: prop:positive (Proposition F.32), all three terms in
the flat nonzero-correction bound vanish through all real scales.
-/
theorem flatChangeRateTendsto (c : ℝ) : Tendsto (flatChangeRate c) atTop (𝓝 0) := by
  have hfirst : Tendsto (fun Y : ℝ => 4/lambda Y^4) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp lambda_tendsto)).const_mul 4
    simpa only [mul_zero,div_eq_mul_inv,lambda,Function.comp_def] using h
  have hsecond := (logPowerOverLambdaPowerTendsto 5
    (by norm_num : (0 : ℝ) < 1/4)).const_mul 144
  have hthird : Tendsto (fun Y => 12*(192/c+3)*(nu Y^4/sqrt (lambda Y))) atTop (𝓝 0) := by
    have h := (logPowerOverLambdaPowerTendsto 4
      (by norm_num : (0 : ℝ) < 1/2)).const_mul (12*(192/c+3))
    simpa only [sqrt_eq_rpow,mul_zero] using h
  change Tendsto (fun Y => flatChangeRate c Y) atTop (𝓝 0)
  simpa only [flatChangeRate,mul_zero,add_zero] using (hfirst.add hsecond).add hthird

/-- Paper: prop:positive (Proposition F.32), comparison of the
actual Poisson atom cap with the lambda scale.
-/
theorem poissonAtomScaleEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop,
      1 ≤ poissonMean s Y ∧ 0 < sqrt (lambda Y) ∧
        3/sqrt (poissonMean s Y) ≤ 6/sqrt (lambda Y) := by
  filter_upwards [(poissonMeanDivLambdaTendsto hK hs).eventually
      (le_mem_nhds (by norm_num : (1/2 : ℝ) < 1)),
    (poissonMeanTendsto hK hs).eventually_ge_atTop 1,
    lambda_tendsto.eventually_gt_atTop 0]
      with Y hratio hmean hlam
  have hroot : 0 < sqrt (lambda Y) := sqrt_pos.mpr hlam
  have hmeanPos : 0 < poissonMean s Y := by linarith
  have hmroot : 0 < sqrt (poissonMean s Y) := sqrt_pos.mpr hmeanPos
  have hmeanLower : lambda Y ≤ 2*poissonMean s Y := by
    have h := (le_div_iff₀ hlam).mp hratio
    linarith
  have hsqrt : sqrt (lambda Y) ≤ 2*sqrt (poissonMean s Y) := by
    nlinarith [sq_sqrt hlam.le,sq_sqrt hmeanPos.le,sqrt_nonneg (lambda Y),
      sqrt_nonneg (poissonMean s Y)]
  refine ⟨hmean,hroot,?_⟩
  apply (div_le_div_iff₀ hmroot hroot).mpr
  linarith

/-- Paper: prop:positive (Proposition F.32), the full rounded jump
budget has a uniform vanishing majorant on the flat branch.
-/
theorem flatJumpCostBoundEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, initialSlope s Y ≤ (lambda Y)^(-1/4 : ℝ) →
      4/lambda Y^4 + flatJumpBudget c Γ s Y*(3/sqrt (poissonMean s Y)) ≤
        flatChangeRate c Y := by
  filter_upwards [poissonAtomScaleEventually hK hs,
    flatFactorSubpower hK.widthPos hK.gammaGeOne (by norm_num : (0 : ℝ) < 1),
    cubicLogOverRootTendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    flatRadiusTendsto.eventually_ge_atTop 1,nu_tendsto.eventually_ge_atTop 1,
    lambda_tendsto.eventually_ge_atTop 4,initialSlopeNonneg hK]
      with Y hatom hF hsmall hrad hnu hlam hs0
  intro hflat
  change 4 ≤ lambda Y at hlam
  change 1 ≤ nu Y at hnu
  have hc := hK.widthPos
  have hroot : 0 < sqrt (lambda Y) := hatom.2.1
  have hroot2 : 2 ≤ sqrt (lambda Y) := by
    nlinarith [sq_sqrt (show 0 ≤ lambda Y by linarith),sqrt_nonneg (lambda Y)]
  have hnu0 : 0 ≤ nu Y := by linarith
  have hF' : flatFactor c Γ Y ≤ nu Y := by simpa only [rpow_one] using hF
  have hR := (flatRestBoundBounds hnu).2
  have hsmall' : 2*nu Y^3 ≤ sqrt (lambda Y) := by
    have h := (div_le_iff₀ hroot).mp hsmall
    linarith
  have hRroot : (flatRestBound Y : ℝ) ≤ sqrt (lambda Y) := hR.trans hsmall'
  have ht : flatCountRadius Y ≤ 4*nu Y*sqrt (lambda Y) := by
    have heq : flatCountRadius Y = 4*sqrt (lambda Y)*flatRadius Y := by
      unfold flatCountRadius flatRadius
      rw [sqrt_mul (by linarith : 0 ≤ lambda Y)]
      ring
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left (flatRadiusLeNu hnu)
      (sqrt_nonneg (lambda Y))]
  have hwidth : 2*flatCountRadius Y+(flatRestBound Y : ℝ)+2 ≤
      12*nu Y*sqrt (lambda Y) := by
    have hmul := mul_le_mul_of_nonneg_right hnu (sqrt_nonneg (lambda Y))
    nlinarith
  have hstep : (flatSteps c Y : ℝ) ≤ (96/c+1)*nu Y := by
    apply (flatStepsBound hK.widthPos hrad).trans
    exact mul_le_mul_of_nonneg_left (flatRadiusLeNu hnu) (by positivity)
  have herror : 2*(flatSteps c Y : ℝ)+1 ≤ (192/c+3)*nu Y := by
    have heq : 192/c+3 = 2*(96/c+1)+1 := by ring
    rw [heq]
    nlinarith
  have hfactor : 0 ≤ flatFactor c Γ Y := by
    unfold flatFactor
    have hΓ := hK.gammaGeOne
    positivity
  have hbudget0 : 0 ≤ flatJumpBudget c Γ s Y := by
    unfold flatJumpBudget
    have ht0 : 0 ≤ flatCountRadius Y := by unfold flatCountRadius; positivity
    positivity
  have hbudget : flatJumpBudget c Γ s Y ≤
      2*nu Y^3*(nu Y*initialSlope s Y*(12*nu Y*sqrt (lambda Y))+(192/c+3)*nu Y) := by
    have hwidth0 : 0 ≤ 2*flatCountRadius Y+(flatRestBound Y : ℝ)+2 := by
      unfold flatCountRadius
      positivity
    have hinner := add_le_add
      (mul_le_mul
        (mul_le_mul_of_nonneg_right hF' hs0) hwidth hwidth0 (mul_nonneg hnu0 hs0)) herror
    unfold flatJumpBudget
    exact mul_le_mul hR hinner (by positivity)
      (by have hc := hK.widthPos; positivity)
  have hcost : flatJumpBudget c Γ s Y*(3/sqrt (poissonMean s Y)) ≤
      144*nu Y^5*initialSlope s Y + 12*(192/c+3)*(nu Y^4/sqrt (lambda Y)) := by
    calc
      _ ≤ (2*nu Y^3*(nu Y*initialSlope s Y*(12*nu Y*sqrt (lambda Y))+
          (192/c+3)*nu Y))*(6/sqrt (lambda Y)) :=
        mul_le_mul hbudget hatom.2.2 (by positivity)
          (by have hc := hK.widthPos; positivity)
      _ = _ := by field_simp [hroot.ne']; ring
  have hpower : (lambda Y)^(-1/4 : ℝ) = ((lambda Y)^(1/4 : ℝ))⁻¹ := by
    simpa only [neg_div] using rpow_neg (by linarith : 0 ≤ lambda Y) (1/4 : ℝ)
  have hsbound : 144*nu Y^5*initialSlope s Y ≤
      144*(nu Y^5/(lambda Y)^(1/4 : ℝ)) := by
    calc
      _ ≤ 144*nu Y^5*(lambda Y)^(-1/4 : ℝ) :=
        mul_le_mul_of_nonneg_left hflat (by positivity)
      _ = _ := by rw [hpower]; ring
  unfold flatChangeRate
  linarith

end LambertDigits.Profiles.Adaptive.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatChangeRateTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatJumpCostBoundEventually
