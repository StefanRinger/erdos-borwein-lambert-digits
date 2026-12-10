import LambertDigits.Additive.ColoredPhaseRestoration
import LambertDigits.Additive.ActivePhaseSourceGeometry
import LambertDigits.Additive.ActiveArithmeticGood
import LambertDigits.Additive.ActiveReadNormalization

/-! # The real active-scale void restoration, with all source inputs discharged -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The restoration cost is exactly the already proved actual read-mask loss,
with the original uniform class weights and the same phase denominator. -/
theorem coloredFieldReadDeletionMeanEq (w : ℕ → ℕ) (C' : ℝ) (g : ℕ)
    (η Y : ℝ) (good : ℕ → Prop) :
    phaseReadDeletionMean (phaseWordSet w η Y) (offsets w C' g Y)
      (margin w C' Y) (wordLength w C' g Y) (phaseReadLength w C' g Y)
      (modulus w Y) g (phaseReadMask w C' g η Y (fun a => good a.val)) =
      readMaskLossIntensity w C' g η (fun _ => good) Y := by
  unfold phaseReadDeletionMean phaseReadDeletionCost readMaskLossIntensity
    readMaskDiscardMean residueAverage readMaskDiscardCost phaseReadMask phaseFieldCellCount
  simp_rw [← sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun a =>
    ∑ t ∈ offsets w C' g Y,
      if coloredPhaseRead (good a) (phaseWordSet w η Y) (fullReadDilations w Y)
        (dilation w Y) (phaseReadLength w C' g Y) a (readMultiplicityCap w Y)
        (readSmallFactorCap w Y) (modulus w Y) t then (0 : ℝ) else
        (shiftIncidences (phaseWordSet w η Y) (phaseReadLength w C' g Y) a t).card)]
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
At every sufficiently large real scale the genuine active model void is
restored to the actual inner arithmetic void, paying exactly the actual
read-mask cost, common arithmetic failure mass and full-vector coupling error. -/
theorem coloredFieldVoidRestorationEventually {w : ℕ → ℕ} (hw : additive w)
    (C Csmall : ℕ) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) (η : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      ∀ good : ℕ → Prop, ∀ b : Fin g,
      (coloredField w C Csmall hC hg η Y K (fun a => good a.val) b).empty ≤
        samplesMean (sampleScale w Y) (modulus w Y) (fun n =>
          arithmeticPhaseInnerMean w (phaseWordSet w η Y) (margin w Csmall Y)
            (wordLength w Csmall g Y) (phaseReadLength w Csmall g Y) n n g b) +
          readMaskLossIntensity w Csmall g η (fun _ => good) Y +
          arithmeticFailureMass w C Csmall g Y + 4 / activeScale w Y ^ 4 := by
  filter_upwards [(activeScaleTendsto hdiv).eventually_ge_atTop 1,
    (logScaleTendsto hdiv).eventually_ge_atTop 1, eventually_ge_atTop (0 : ℝ),
    primeWindowOrderedEventually hdiv, fixedPeriodDvdQuotient hdiv g hg]
    with Y hξ hν hY hupper hperiod K good b
  have hdQ : ∀ d ∈ phaseWordSet w η Y, d ∣ modulus w Y := by
    intro d hd
    exact smallIntegerDvdModulus hξ hν (dilations_pos hd)
      (by have := dilations_le hd; have := dilationPos w Y; nlinarith)
  have h := coloredPhaseVoidRestoration hw C (cap w Y) (modulus w Y)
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
  rw [coloredFieldReadDeletionMeanEq] at h
  exact h

end LambertDigits.Additive.Active
