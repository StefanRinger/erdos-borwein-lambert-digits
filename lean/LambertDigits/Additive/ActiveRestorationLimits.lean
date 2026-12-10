import LambertDigits.Additive.ActiveColoredRestoration

/-! # Vanishing recovery cost for the genuine saturation-good read mask -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal actual inner arithmetic void averaged over the original AP source. -/
def innerVoidSampleMean (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (η : ℝ) (b : Fin g) (Y : ℝ) : ℝ :=
  samplesMean (sampleScale w Y) (modulus w Y) (fun n =>
    arithmeticPhaseInnerMean w (phaseWordSet w η Y) (margin w C' Y)
      (wordLength w C' g Y) (phaseReadLength w C' g Y) n n g b)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The three genuine recovery costs, using the unrenormalized saturation-good mask. -/
def voidRestorationError (w : ℕ → ℕ) (C : ℕ) (C' : ℝ) (g : ℕ) (η Y : ℝ) : ℝ :=
  readMaskLossIntensity w C' g η (fun Y a => ¬smallSaturationFailure w C' g Y a) Y +
    arithmeticFailureMass w C C' g Y + 4 / activeScale w Y ^ 4

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every actual void-recovery cost tends to zero through all real scales. -/
theorem voidRestorationErrorTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {C' : ℝ} (hC' : 0 ≤ C')
    {g : ℕ} (hg : 0 < g) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1/2) :
    Tendsto (voidRestorationError w C C' g η) atTop (𝓝 0) := by
  have hcouple := ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp
    (activeScaleTendsto hdiv)).const_div_atTop (4 : ℝ)
  have h := ((saturationReadMaskLossIntensityTendsto hdiv hC' hg hη hηhalf).add
    (arithmeticFailureMassTendsto hdiv C hC hC' hg)).add hcouple
  unfold voidRestorationError
  simpa only [Function.comp_def,zero_add] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The saturation-good genuine field restores to the original inner void with
its explicit vanishing error, uniformly in every true coupling and phase. -/
theorem coloredFieldInnerVoidErrorEventually {w : ℕ → ℕ} (hw : LambertDigits.Additive.Model.additive w)
    (C Csmall : ℕ) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) (η : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y, ∀ b : Fin g,
      (coloredField w C Csmall hC hg η Y K
        (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).empty ≤
        innerVoidSampleMean w Csmall g η b Y + voidRestorationError w C Csmall g η Y := by
  filter_upwards [coloredFieldVoidRestorationEventually hw C Csmall hC hdiv hg η] with Y hY K b
  have h := hY K (fun a => ¬smallSaturationFailure w Csmall g Y a) b
  have he : readMaskLossIntensity w Csmall g η
      (fun _ a => ¬smallSaturationFailure w Csmall g Y a) Y =
      readMaskLossIntensity w Csmall g η
        (fun Y a => ¬smallSaturationFailure w Csmall g Y a) Y := rfl
  rw [he] at h
  simpa only [innerVoidSampleMean,voidRestorationError,add_assoc] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The final source recovery has arbitrarily small error on every sufficiently
large real scale, without an additional averaging or source assumption. -/
theorem coloredFieldInnerVoidEventually {w : ℕ → ℕ} (hw : LambertDigits.Additive.Model.additive w)
    (C Csmall : ℕ) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1/2)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y, ∀ b : Fin g,
      (coloredField w C Csmall hC hg η Y K
        (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).empty ≤
        innerVoidSampleMean w Csmall g η b Y + ε := by
  filter_upwards [coloredFieldInnerVoidErrorEventually hw C Csmall hC hdiv hg η,
    (voidRestorationErrorTendsto hdiv C hC (Nat.cast_nonneg Csmall) hg hη hηhalf).eventually
      (gt_mem_nhds hε)] with Y hY herr K b
  exact (hY K b).trans (add_le_add le_rfl herr.le)

end LambertDigits.Additive.Active
