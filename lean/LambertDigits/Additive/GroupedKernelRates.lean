import LambertDigits.Arithmetic.Model.PoissonRates

/-! # A uniform scalar atom envelope for every fixed finite grouping -/
noncomputable section
open Filter Real LambertDigits.Arithmetic.Model
open scoped Topology
namespace LambertDigits.Additive.GroupedTame
open LambertDigits.Arithmetic.Model.PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
square-root envelope absorbs every fixed finite pattern size. -/
def atomEnvelope (Y : ℝ) : ℝ := Real.sqrt (eta0 Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
genuine original Poisson envelope still tends to zero after grouping. -/
theorem atomEnvelopeTendsto : Tendsto atomEnvelope atTop (𝓝 0) :=
  sqrt_eta0_tendsto

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
grouped envelope is positive whenever the true Poisson mean is positive. -/
theorem atomEnvelopePositive {Y : ℝ} (hμ : 0 < poissonMean Y) :
    0 < atomEnvelope Y := Real.sqrt_pos.mpr (eta0_pos hμ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), fixed
pattern-size atom losses are absorbed without changing the original scale. -/
theorem scaledAtomEventually (R : ℝ) :
    ∀ᶠY : ℝ in atTop,R*eta0 Y≤atomEnvelope Y := by
  have hsmall := (atomEnvelopeTendsto.const_mul R).eventually
    (ge_mem_nhds (by norm_num : (R*0 : ℝ)<1))
  filter_upwards [hsmall] with Y hY
  have he : 0 ≤ eta0 Y := by unfold eta0; positivity
  have h := mul_le_mul_of_nonneg_right hY (Real.sqrt_nonneg (eta0 Y))
  simpa only [atomEnvelope,mul_assoc,Real.mul_self_sqrt he,one_mul] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), taking
the square-root atom envelope divides its exact logarithmic budget by two. -/
theorem atomEnvelopeLog (Y : ℝ) :
    Real.log (1/atomEnvelope Y)=Real.log (1/eta0 Y)/2 := by
  have he : 0 ≤ eta0 Y := by unfold eta0; positivity
  simp only [one_div,Real.log_inv,atomEnvelope,Real.log_sqrt he]
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
grouped logarithmic denominator keeps a fixed positive fraction of nu. -/
theorem atomLogLowerEventually :
    ∀ᶠY : ℝ in atTop,nu Y/8≤Real.log (1/atomEnvelope Y) := by
  filter_upwards [eventually_log_eta0_lower] with Y hY
  rw [atomEnvelopeLog]
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual grouped antipinning budget vanishes by the already proved original rate. -/
theorem antipinningRateTendsto :
    Tendsto (fun Y => m1 Y*rhoMajorant Y*Real.log ((w Y : ℝ)+1)/
      Real.log (1/atomEnvelope Y)) atTop (𝓝 0) := by
  have h := antipin_budget_rate_tendsto.const_mul 2
  simp only [mul_zero] at h
  apply h.congr
  intro Y
  rw [atomEnvelopeLog]
  ring

end LambertDigits.Additive.GroupedTame
