import LambertDigits.Additive.NonlinearParameterRatios
import LambertDigits.Additive.PowerPoissonAtomLog

/-! # The original nonlinear co-degree and antipinning rates -/
noncomputable section
open Filter Real LambertDigits.Arithmetic.Model
open scoped Topology
namespace LambertDigits.Additive.Nonlinear
open LambertDigits.Arithmetic.Model.PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
square co-degree is absorbed by the original divisor-density saving. -/
theorem quadraticEntropyRateBound (Y : ℝ) (hnu : 16 ≤ nu Y) (hlog : 1 ≤ Real.log (nu Y)) :
    (B1 Y+1)^2*rhoMajorant Y*Real.log ((w Y : ℝ)+1) ≤
      300*((Real.log (nu Y))^5/(nu Y)^(1/32 : ℝ)) := by
  have hn : 0 ≤ nu Y := by linarith
  have hl : 0 ≤ Real.log (nu Y) := by linarith
  have hs0 : 0 ≤ Real.log (2+nu Y) := Real.log_nonneg (by linarith)
  have hs := log_shift_le_twice Y (by linarith)
  have hB : B1 Y ≤ 4*(Real.log (nu Y))^2 := by unfold B1; nlinarith
  have hc1 : B1 Y+1 ≤ 5*(Real.log (nu Y))^2 := by nlinarith
  have hc : (B1 Y+1)^2 ≤ 25*(Real.log (nu Y))^4 := by
    have hh := pow_le_pow_left₀ (by unfold B1; positivity : 0 ≤ B1 Y+1) hc1 2
    nlinarith
  have hw : Real.log ((w Y : ℝ)+1) ≤ 6*Real.log (nu Y) := by
    have hw := log_w_le Y (by linarith)
    linarith
  have hr := rho_majorant_le Y hnu
  have hb := mul_le_mul (mul_le_mul hc hr (rho_majorant_nonneg Y) (by positivity))
    hw (log_w_nonneg Y) (by positivity)
  calc
    _ ≤ (25*(Real.log (nu Y))^4)*(2*(nu Y)^(-1/32 : ℝ))*(6*Real.log (nu Y)) := hb
    _ = _ := by
      rw [show (-1/32 : ℝ)=-(1/32) by norm_num,Real.rpow_neg hn]
      ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the genuine
squared co-degree times the actual entropy rate tends to zero. -/
theorem quadraticEntropyRateTendsto :
    Tendsto (fun Y : ℝ => (B1 Y+1)^2*rhoMajorant Y*Real.log ((w Y : ℝ)+1))
      atTop (𝓝 0) := by
  apply squeeze_zero'
  · exact Eventually.of_forall fun Y => mul_nonneg
      (mul_nonneg (sq_nonneg _) (rho_majorant_nonneg Y)) (log_w_nonneg Y)
  · filter_upwards [nu_tendsto.eventually_ge_atTop 16,
      (Real.tendsto_log_atTop.comp nu_tendsto).eventually_ge_atTop 1] with Y hn hl
    exact quadraticEntropyRateBound Y hn hl
  · simpa only [mul_zero] using (log_nu_pow_div_tendsto (1/32) (by norm_num) 5).const_mul 300

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the genuine
floor-power atom envelope has a positive power-saving exponent. -/
theorem atomDecayPositive {alpha : ℝ} (ha : 1/2 < alpha) :
    0 < powerAtomDecayExponent alpha := by
  exact lt_min (by norm_num) (by linarith)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
all-scale floor-power reference atom majorant. -/
def atomEnvelope (alpha Y : ℝ) : ℝ := powerPoissonAtomEnvelope alpha (scale Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
nonlinear field's atom envelope tends to zero through all real scales. -/
theorem atomEnvelopeTendsto {alpha : ℝ} (ha : 1/2 < alpha) :
    Tendsto (atomEnvelope alpha) atTop (𝓝 0) :=
  (powerPoissonAtomEnvelopeTendsto ha).comp scaleTendsto

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the original
logarithmic parameter controls the true nonlinear atom denominator. -/
theorem atomLogLowerEventually {alpha : ℝ} (ha : 1/2 < alpha) :
    ∀ᶠ Y : ℝ in atTop,
      (powerAtomDecayExponent alpha/2)*nu Y ≤ Real.log (1/atomEnvelope alpha Y) :=
  scaleTendsto.eventually (powerPoissonAtomLogLowerEventually ha)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), any fixed
positive multiple of nu in the actual atom denominator gives the original
vanishing antipinning rate, with its explicit constant retained. -/
theorem antipinningRateBound {c : ℝ} (hc : 0 < c) (Y eta : ℝ)
    (hnu : 16 ≤ nu Y) (hlog : c*nu Y ≤ Real.log (1/eta)) :
    m1 Y*rhoMajorant Y*Real.log ((w Y : ℝ)+1)/Real.log (1/eta) ≤
      (6/c)*(Real.log (nu Y)/(nu Y)^(1/4 : ℝ)) := by
  have hn : 0 < nu Y := by linarith
  have hl : 0 ≤ Real.log (nu Y) := Real.log_nonneg (by linarith)
  have hm : 0 ≤ m1 Y := Real.rpow_nonneg hn.le _
  have hden : 0 < c*nu Y := mul_pos hc hn
  have hρ := rho_majorant_le_one Y hnu
  have hw : Real.log ((w Y : ℝ)+1) ≤ 6*Real.log (nu Y) := by
    have hw := log_w_le Y (by linarith)
    have hs := log_shift_le_twice Y (by linarith)
    linarith
  have hnum : m1 Y*rhoMajorant Y*Real.log ((w Y : ℝ)+1) ≤ m1 Y*(6*Real.log (nu Y)) := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hρ hm) hw (log_w_nonneg Y) (by simpa using hm)
    simpa only [mul_one] using h
  have hnum0 : 0 ≤ m1 Y*rhoMajorant Y*Real.log ((w Y : ℝ)+1) :=
    mul_nonneg (mul_nonneg hm (rho_majorant_nonneg Y)) (log_w_nonneg Y)
  have hp : (nu Y)^(3/4 : ℝ)*(nu Y)^(1/4 : ℝ)=nu Y := by
    rw [←Real.rpow_add hn]
    norm_num
  have hp0 : (nu Y)^(1/4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
  have hmdiv : m1 Y/nu Y=1/(nu Y)^(1/4 : ℝ) := by
    apply (div_eq_div_iff hn.ne' hp0).mpr
    simpa only [m1,one_mul] using hp
  calc
    _ ≤ (m1 Y*rhoMajorant Y*Real.log ((w Y : ℝ)+1))/(c*nu Y) :=
      div_le_div_of_nonneg_left hnum0 hden hlog
    _ ≤ (m1 Y*(6*Real.log (nu Y)))/(c*nu Y) :=
      div_le_div_of_nonneg_right hnum hden.le
    _ = (6/c)*Real.log (nu Y)*(m1 Y/nu Y) := by ring
    _ = _ := by rw [hmdiv]; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
nonlinear reference atoms close the antipinning error with the original m1. -/
theorem antipinningRateTendsto {alpha : ℝ} (ha : 1/2 < alpha) :
    Tendsto (fun Y : ℝ => m1 Y*rhoMajorant Y*Real.log ((w Y : ℝ)+1)/
      Real.log (1/atomEnvelope alpha Y)) atTop (𝓝 0) := by
  let c := powerAtomDecayExponent alpha/2
  have hc : 0 < c := half_pos (atomDecayPositive ha)
  apply squeeze_zero' (g := fun Y => (6/c)*(Real.log (nu Y)/(nu Y)^(1/4 : ℝ)))
  · filter_upwards [nu_tendsto.eventually_ge_atTop 16,atomLogLowerEventually ha] with Y hn hl
    have hnu : 0 ≤ nu Y := by linarith
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hnu _) (rho_majorant_nonneg Y)) (log_w_nonneg Y)
    · have hp : 0 ≤ c*nu Y := mul_nonneg hc.le hnu
      exact hp.trans hl
  · filter_upwards [nu_tendsto.eventually_ge_atTop 16,atomLogLowerEventually ha] with Y hn hl
    exact antipinningRateBound hc Y (atomEnvelope alpha Y) hn hl
  · simpa only [pow_one,mul_zero] using
      (log_nu_pow_div_tendsto (1/4) (by norm_num) 1).const_mul (6/c)

end LambertDigits.Additive.Nonlinear
