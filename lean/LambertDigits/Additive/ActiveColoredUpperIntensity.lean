import LambertDigits.Additive.ActiveColoredUpperError

/-! # The real upper phase intensity, with fixed cuts removed last -/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
At every fixed cutoff the actual active field has its full-source upper
intensity bound, uniformly in every true coupling and every read mask. -/
theorem coloredFieldUpperAtCuts {w : ℕ → ℕ} (hw : additive w)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {g : ℕ} (hg : 0 < g)
    (hs : Summable (primeResidueErrorWeight w g)) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (P k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      ∀ good : Fin (modulus w Y) → Prop, ∀ b : Fin g,
      (coloredField w C Csmall hC hg η Y K good b).b ≤
        fullPhaseIntensity w Csmall g η P k b Y +
        12 * (g : ℝ) * (LambertDigits.Binary.badTypeError P k + primeResidueErrorTail w g P) +
        upperPhaseErrorRate w C Csmall g Y := by
  filter_upwards [coloredFieldUpperLossEventually hdiv C Csmall hC hg hs hη hη1 P k,
    (activeScaleTendsto hdiv).eventually_ge_atTop 1,
    (logScaleTendsto hdiv).eventually_ge_atTop 1,
    fixedPeriodDvdQuotient hdiv (LambertDigits.Binary.typeModulus g P k) (LambertDigits.Binary.typeModulus_pos hg P k),
    primeWindowOrderedEventually hdiv, eventually_ge_atTop (0 : ℝ)]
    with Y hloss hξ hν hperiod hupper hY K good b
  have hdQ : ∀ d ∈ phaseWordSet w η Y, d ∣ modulus w Y := by
    intro d hd
    exact smallIntegerDvdModulus hξ hν (dilations_pos hd)
      (by have := dilations_le hd; have := dilationPos w Y; nlinarith)
  have hfree := coloredPhaseIntensityUpper hw g P k (modulus w Y) C (cap w Y)
    (primeCutoff w Y) (windowUpper w Y) (phaseWordSet w η Y) (offsets w Csmall g Y)
    (primeWindow w Y) (activeWindowColorBound hC Y) (margin w Csmall Y)
    (wordLength w Csmall g Y) (phaseReadLength w Csmall g Y) (modulusPos w Y) hg
    (by unfold wordLength; omega) (phaseLengthDivisible w Csmall g Y) b K
    (phaseReadMask w Csmall g η Y good) (fun d hd => dilations_pos hd) hdQ
    (fun d hd => hperiod d (dilations_pos hd) (dilations_le hd))
    (modulusPrimeBound w Y) hupper (memPrimeWindow hY)
    (fun a => phaseSourceOffsetCoverage w Csmall g η Y a.val)
  have hactual : (coloredField w C Csmall hC hg η Y K good b).b ≤
      fullPhaseIntensity w Csmall g η P k b Y + coloredFieldUpperLoss w C Csmall g hC η P k Y K := by
    simpa only [coloredField, fullPhaseIntensity, coloredFieldUpperLoss,
      phaseIncidenceCount, Nat.cast_mul, phaseFieldCellCount] using hfree
  exact (hactual.trans (add_le_add le_rfl (hloss K))).trans_eq (by ring)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual field intensity is eventually at most g times the original
source-image density plus any prescribed error. The cutoff is fixed before
the real scale is sent to infinity. -/
theorem coloredFieldUpperIntensityEventually {w : ℕ → ℕ} (hw : additive w)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {g : ℕ} (hg : 0 < g)
    (hs : Summable (primeResidueErrorWeight w g)) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (b : Fin g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      ∀ good : Fin (modulus w Y) → Prop,
      (coloredField w C Csmall hC hg η Y K good b).b ≤
        (g : ℝ) * shiftResidueDensity w g b + ε := by
  have herror := (LambertDigits.Binary.badTypeError_diagonal_tendsto_zero.add
    (primeResidueErrorTailTendsto w g)).const_mul (12 * (g : ℝ))
  have hcuts := (periodicPhaseIntensityTendsto hw hg hs b).add herror
  simp only [add_zero, mul_zero] at hcuts
  obtain ⟨P, hP⟩ := (hcuts.eventually_lt_const
    (by linarith : (g : ℝ) * shiftResidueDensity w g b <
      (g : ℝ) * shiftResidueDensity w g b + ε / 2)).exists
  have hscale := ((fullPhaseIntensityTendsto hdiv (Nat.cast_nonneg Csmall) hg hη hη1 P (2 * P) b).add_const
    (12 * (g : ℝ) * (LambertDigits.Binary.badTypeError P (2 * P) + primeResidueErrorTail w g P))).add
      (upperPhaseErrorRateTendsto hdiv C Csmall hC hg)
  simp only [add_zero] at hscale
  have hfinal : (g : ℝ) * periodicPhaseDensity w g P (2 * P) b +
      12 * (g : ℝ) * (LambertDigits.Binary.badTypeError P (2 * P) + primeResidueErrorTail w g P) <
      (g : ℝ) * shiftResidueDensity w g b + ε := by linarith
  filter_upwards [coloredFieldUpperAtCuts hw hdiv C Csmall hC hg hs hη hη1 P (2 * P),
    hscale.eventually_lt_const hfinal] with Y hupper hclose K good
  exact (hupper K good b).trans hclose.le

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual upper intensity estimate is simultaneous for the finitely many
true height phases, all real large scales and all genuine couplings. -/
theorem coloredFieldUpperIntensityUniform {w : ℕ → ℕ} (hw : additive w)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {g : ℕ} (hg : 0 < g)
    (hs : Summable (primeResidueErrorWeight w g)) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      ∀ good : Fin (modulus w Y) → Prop, ∀ b : Fin g,
      (coloredField w C Csmall hC hg η Y K good b).b ≤
        (g : ℝ) * shiftResidueDensity w g b + ε := by
  have h : ∀ᶠ Y : ℝ in atTop, ∀ b : Fin g,
      ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      ∀ good : Fin (modulus w Y) → Prop,
      (coloredField w C Csmall hC hg η Y K good b).b ≤
        (g : ℝ) * shiftResidueDensity w g b + ε :=
    Filter.eventually_all.mpr (fun b => coloredFieldUpperIntensityEventually hw hdiv C Csmall hC hg hs hη hη1 b hε)
  filter_upwards [h] with Y hY K good b
  exact hY b K good

end LambertDigits.Additive.Active
