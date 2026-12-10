import LambertDigits.Additive.ColoredPhaseTestCoupling
import LambertDigits.Additive.ActiveRestorationLimits

/-! # Vanishing two-sided recovery error for every actual count test -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Active

/-- The actual inner count test under the unchanged AP source law. -/
def innerCountSampleMean (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (η : ℝ)
    (b : Fin g) (φ : ℕ → ℝ) (Y : ℝ) : ℝ :=
  samplesMean (sampleScale w Y) (modulus w Y) (fun n =>
    arithmeticPhaseCountMean w (phaseWordSet w η Y) (margin w C' Y)
      (wordLength w C' g Y) (phaseReadLength w C' g Y) n n g b φ)

/-- The genuine deletion, arithmetic and joint-coupling error for count tests. -/
def countTestRestorationError (w : ℕ → ℕ) (C : ℕ) (C' : ℝ) (g : ℕ) (η Y : ℝ) : ℝ :=
  2*readMaskLossIntensity w C' g η (fun Y a => ¬smallSaturationFailure w C' g Y a) Y +
    arithmeticFailureMass w C C' g Y + 4/activeScale w Y^4

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every actual count-test recovery cost tends to zero through all real scales. -/
theorem countTestRestorationErrorTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {C' : ℝ} (hC' : 0 ≤ C')
    {g : ℕ} (hg : 0 < g) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1/2) :
    Tendsto (countTestRestorationError w C C' g η) atTop (𝓝 0) := by
  have h := (voidRestorationErrorTendsto hdiv C hC hC' hg hη hηhalf).add
    (saturationReadMaskLossIntensityTendsto hdiv hC' hg hη hηhalf)
  simp only [zero_add] at h
  apply h.congr
  intro Y
  unfold countTestRestorationError voidRestorationError
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The genuine active field restores all bounded inner count tests, with
every structural source and modulus condition proved at the actual scale. -/
theorem coloredFieldCountTestRestorationEventually {w : ℕ → ℕ} (hw : additive w)
    (C Csmall : ℕ) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) (η : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      ∀ good : ℕ → Prop, ∀ b : Fin g, ∀ φ : ℕ → ℝ,
      (∀ n, 0 ≤ φ n) → (∀ n, φ n ≤ 1) →
      |singleCellTestMean (coloredField w C Csmall hC hg η Y K (fun a => good a.val) b) φ-
        innerCountSampleMean w Csmall g η b φ Y| ≤
          2*readMaskLossIntensity w Csmall g η (fun _ => good) Y +
          arithmeticFailureMass w C Csmall g Y + 4/activeScale w Y^4 := by
  filter_upwards [(activeScaleTendsto hdiv).eventually_ge_atTop 1,
    (logScaleTendsto hdiv).eventually_ge_atTop 1,eventually_ge_atTop (0 : ℝ),
    primeWindowOrderedEventually hdiv,fixedPeriodDvdQuotient hdiv g hg]
    with Y hξ hν hY hupper hperiod K good b φ hφ0 hφ1
  have hdQ : ∀ d ∈ phaseWordSet w η Y, d ∣ modulus w Y := by
    intro d hd
    exact smallIntegerDvdModulus hξ hν (dilations_pos hd)
      (by have := dilations_le hd; have := dilationPos w Y; nlinarith)
  have h := coloredPhaseTestRestoration hw C (cap w Y) (modulus w Y)
    (primeCutoff w Y) (windowUpper w Y) (phaseWordSet w η Y) (offsets w Csmall g Y)
    (primeWindow w Y) (activeWindowColorBound hC Y) (margin w Csmall Y)
    (wordLength w Csmall g Y) (phaseReadLength w Csmall g Y) (modulusPos w Y) hg
    (by unfold wordLength; omega) (phaseLengthDivisible w Csmall g Y) b
    (phaseReadMask w Csmall g η Y (fun a => good a.val)) K
    (arithmeticFailure w C Csmall g Y) (fun _ hd => dilations_pos hd) hdQ
    (fun d hd => hperiod d (dilations_pos hd) (dilations_le hd))
    (modulusPrimeBound w Y) hupper (memPrimeWindow hY)
    (fun n hn t => arithmeticGoodAtOffset hn t.property)
    (fun a d hd j hj => phaseSourceOffsetCoverage w Csmall g η Y a.val (d,j) (mem_product.mpr ⟨hd,hj⟩))
    φ hφ0 hφ1
  rw [coloredFieldReadDeletionMeanEq] at h
  exact h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual saturation-good field has arbitrarily small two-sided recovery
error, uniformly in its genuine coupling, phase and every bounded count test. -/
theorem coloredFieldInnerCountTestEventually {w : ℕ → ℕ} (hw : additive w)
    (C Csmall : ℕ) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1/2)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      ∀ b : Fin g, ∀ φ : ℕ → ℝ, (∀ n, 0 ≤ φ n) → (∀ n, φ n ≤ 1) →
      |singleCellTestMean (coloredField w C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b) φ-
        innerCountSampleMean w Csmall g η b φ Y| ≤ ε := by
  filter_upwards [coloredFieldCountTestRestorationEventually hw C Csmall hC hdiv hg η,
    (countTestRestorationErrorTendsto hdiv C hC (Nat.cast_nonneg Csmall) hg hη hηhalf).eventually
      (gt_mem_nhds hε)] with Y hY herr K b φ hφ0 hφ1
  exact (hY K (fun a => ¬smallSaturationFailure w Csmall g Y a) b φ hφ0 hφ1).trans herr.le

end LambertDigits.Additive.Active
