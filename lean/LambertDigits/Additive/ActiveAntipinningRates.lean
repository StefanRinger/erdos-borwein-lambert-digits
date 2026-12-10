import LambertDigits.Additive.ActiveKernelRates

/-! # The complete antipinning rate at the true coloured atom envelope -/
noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.Additive
open LambertDigits.Arithmetic.Model.PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the existing
antipinning numerator estimate with its logarithmic denominator made explicit. -/
theorem antipinningDenominatorRateBound (Y eta : ℝ) (hν : 16 ≤ nu Y)
    (hlog : nu Y / 4 ≤ Real.log (1 / eta)) :
    m1 Y * rhoMajorant Y * Real.log (w Y + 1) / Real.log (1 / eta) ≤
      24 * (Real.log (nu Y) / (nu Y) ^ (1 / 4 : ℝ)) := by
  have hn : 0 < nu Y := by linarith
  have hl : 0 ≤ Real.log (nu Y) := Real.log_nonneg (by linarith)
  have hm : 0 ≤ m1 Y := Real.rpow_nonneg hn.le _
  have hden : 0 < nu Y / 4 := by positivity
  have hρ := rho_majorant_le_one Y hν
  have hw : Real.log (w Y + 1) ≤ 6 * Real.log (nu Y) := by
    have hw := log_w_le Y (by linarith)
    have hs := log_shift_le_twice Y (by linarith)
    linarith
  have hnum : m1 Y * rhoMajorant Y * Real.log (w Y + 1) ≤
      m1 Y * (6 * Real.log (nu Y)) := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hρ hm) hw
      (log_w_nonneg Y) (by simpa using hm)
    simpa only [mul_one] using h
  have hnum0 : 0 ≤ m1 Y * rhoMajorant Y * Real.log (w Y + 1) :=
    mul_nonneg (mul_nonneg hm (rho_majorant_nonneg Y)) (log_w_nonneg Y)
  calc
    _ ≤ (m1 Y * rhoMajorant Y * Real.log (w Y + 1)) / (nu Y / 4) :=
      div_le_div_of_nonneg_left hnum0 hden hlog
    _ ≤ (m1 Y * (6 * Real.log (nu Y))) / (nu Y / 4) :=
      div_le_div_of_nonneg_right hnum hden.le
    _ = _ := by
      have hp : (nu Y) ^ (3 / 4 : ℝ) * (nu Y) ^ (1 / 4 : ℝ) = nu Y := by
        rw [← Real.rpow_add hn]
        norm_num
      have hp0 : (nu Y) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
      have hh := congrArg (fun z : ℝ => 24 * Real.log (nu Y) * z) hp
      unfold m1
      field_simp
      nlinarith

namespace Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
active Poisson envelope has the required vanishing antipinning error. -/
theorem activeAntipinningRate {w : ℕ → ℕ} {C : ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (hC : 0 < C) :
    Tendsto (fun Y : ℝ =>
      m1 (parameterIndex w Y) * rhoMajorant (parameterIndex w Y) *
        Real.log (cap w Y + 1) / Real.log (1 / activePoissonAtomEnvelope w C Y))
      atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun Y : ℝ =>
    24 * (Real.log (logScale w Y) / (logScale w Y) ^ (1/4 : ℝ)))
  · filter_upwards [(logScaleTendsto hdiv).eventually_ge_atTop 16,
      atomLogLowerEventually hdiv hC] with Y hν hd
    have hν' : 0 ≤ nu (parameterIndex w Y) := by
      rw [parameterIndexNu]
      linarith
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hν' _)
        (rho_majorant_nonneg _)) (by rw [capEqPaper]; exact log_w_nonneg _)
    · linarith
  · filter_upwards [(logScaleTendsto hdiv).eventually_ge_atTop 16,
      atomLogLowerEventually hdiv hC] with Y hν hd
    simpa only [parameterIndexNu,← capEqPaper] using
      antipinningDenominatorRateBound (parameterIndex w Y)
        (activePoissonAtomEnvelope w C Y)
        (by simpa only [parameterIndexNu] using hν)
        (by simpa only [parameterIndexNu] using hd)
  · have h := (log_nu_pow_div_tendsto (1/4) (by norm_num) 1).comp
      (parameterIndexTendsto hdiv)
    simpa only [Function.comp_def,parameterIndexNu,pow_one,mul_zero] using h.const_mul 24

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the real
weighted-rest cap retains the vanishing entropy and co-degree budgets. -/
theorem coloredEntropyRates {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C : ℕ) :
    Tendsto (fun Y : ℝ => rhoMajorant (parameterIndex w Y) *
      Real.log (C * cap w Y + 1 : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun Y : ℝ => (2*B1 (parameterIndex w Y)+1) *
      rhoMajorant (parameterIndex w Y) * Real.log (C * cap w Y + 1 : ℝ))
      atTop (𝓝 0) := by
  have hlog0 (Y : ℝ) : 0 ≤ Real.log (C * cap w Y + 1 : ℝ) :=
    Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  constructor
  · apply squeeze_zero' (g := fun Y : ℝ => 2 *
      (rhoMajorant (parameterIndex w Y) * Real.log (cap w Y + 1)))
    · exact Eventually.of_forall fun Y => mul_nonneg (rho_majorant_nonneg _) (hlog0 Y)
    · filter_upwards [coloredCapLogBoundEventually hdiv C] with Y h
      have hh := mul_le_mul_of_nonneg_left h (rho_majorant_nonneg (parameterIndex w Y))
      nlinarith
    · simpa only [mul_zero] using (activeEntropyRates hdiv).1.const_mul 2
  · apply squeeze_zero' (g := fun Y : ℝ => 2 *
      ((2*B1 (parameterIndex w Y)+1) * rhoMajorant (parameterIndex w Y) *
        Real.log (cap w Y + 1)))
    · exact Eventually.of_forall fun Y => mul_nonneg
        (mul_nonneg (by unfold B1; positivity) (rho_majorant_nonneg _)) (hlog0 Y)
    · filter_upwards [coloredCapLogBoundEventually hdiv C] with Y h
      have hp : 0 ≤ (2*B1 (parameterIndex w Y)+1) * rhoMajorant (parameterIndex w Y) :=
        mul_nonneg (by unfold B1; positivity) (rho_majorant_nonneg _)
      have hh := mul_le_mul_of_nonneg_left h hp
      nlinarith
    · simpa only [mul_zero] using (activeEntropyRates hdiv).2.const_mul 2

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the weighted
rest entropy and the genuine coloured atoms satisfy the full antipinning rate. -/
theorem coloredAntipinningRate {w : ℕ → ℕ} {C : ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (hC : 0 < C) :
    Tendsto (fun Y : ℝ => m1 (parameterIndex w Y) * rhoMajorant (parameterIndex w Y) *
      Real.log (C * cap w Y + 1 : ℝ) / Real.log (1 / activePoissonAtomEnvelope w C Y))
      atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun Y : ℝ => 2 *
    (m1 (parameterIndex w Y) * rhoMajorant (parameterIndex w Y) *
      Real.log (cap w Y + 1) / Real.log (1 / activePoissonAtomEnvelope w C Y)))
  · filter_upwards [(logScaleTendsto hdiv).eventually_ge_atTop 16,
      atomLogLowerEventually hdiv hC] with Y hν hd
    have hm : 0 ≤ m1 (parameterIndex w Y) := by
      unfold m1
      rw [parameterIndexNu]
      exact Real.rpow_nonneg (by linarith) _
    exact div_nonneg (mul_nonneg (mul_nonneg hm (rho_majorant_nonneg (parameterIndex w Y)))
      (Real.log_nonneg (le_add_of_nonneg_left (by positivity)))) (by linarith)
  · filter_upwards [(logScaleTendsto hdiv).eventually_ge_atTop 16,
      atomLogLowerEventually hdiv hC,coloredCapLogBoundEventually hdiv C]
        with Y hν hd hlog
    have hm : 0 ≤ m1 (parameterIndex w Y) := by
      unfold m1
      rw [parameterIndexNu]
      exact Real.rpow_nonneg (by linarith) _
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog (mul_nonneg hm (rho_majorant_nonneg (parameterIndex w Y))))
        (by linarith : 0 ≤ Real.log (1 / activePoissonAtomEnvelope w C Y))
    simpa only [mul_assoc,mul_left_comm,mul_div_assoc] using hh
  · simpa only [mul_zero] using (activeAntipinningRate hdiv hC).const_mul 2

end Active
end LambertDigits.Additive
#print axioms LambertDigits.Additive.Active.activeAntipinningRate
#print axioms LambertDigits.Additive.Active.coloredEntropyRates
#print axioms LambertDigits.Additive.Active.coloredAntipinningRate
