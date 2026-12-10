import LambertDigits.Additive.ColoredWildPhaseMean
import LambertDigits.Additive.ActiveColoredLowerError
import LambertDigits.Additive.ActiveColoredWildField

/-! # The real lower intensity of the incidence-wise wild-filtered field

The phase-approximation cuts are removed only after the actual real scale
limit. The distinct fixed filter cuts remain visible as their original
source-density error, which is removed in the later truncation step.
-/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
At each fixed phase cut, the actual filtered field retains its exact
central source mean up to the real lower error and the fixed wild-filter cost. -/
theorem coloredWildFieldLowerAtCuts {w : ℕ → ℕ} (hw : additive w)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C) (hCC : C ≤ Csmall)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (P k P₁ k₁ : ℕ) (b : Fin g) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      centralPhaseIntensity w Csmall g η P k b Y ≤
        (coloredWildField w P₁ k₁ C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).b +
        12 * (g : ℝ) * (LambertDigits.Binary.badTypeError P k + primeResidueErrorTail w g P) +
        lowerPhaseErrorRate w C Csmall g η P k b Y +
        12 * (g : ℝ) * LambertDigits.Binary.badTypeError P₁ k₁ := by
  have hwild := activePhaseNormalizedExceptionLe (LambertDigits.Binary.badType P₁ k₁)
    (LambertDigits.Binary.badTypeError_nonneg P₁ k₁) (LambertDigits.Binary.badType_prefix_count_le P₁ k₁)
    hdiv (Nat.cast_nonneg Csmall) hg hη hη1
  filter_upwards [coloredFieldLowerLossEventually hdiv C Csmall hC hCpos hCC hg hs hη hη1 P k b,
    hwild, (activeScaleTendsto hdiv).eventually_ge_atTop 1,
    (logScaleTendsto hdiv).eventually_ge_atTop 1,
    fixedPeriodDvdQuotient hdiv (LambertDigits.Binary.typeModulus g P k) (LambertDigits.Binary.typeModulus_pos hg P k),
    primeWindowOrderedEventually hdiv, activeColoredTailCutLower hCpos hCC hdiv,
    eventually_ge_atTop (0 : ℝ)]
    with Y hloss hwild hξ hν hperiod hupper hmargin hY K
  have hdQ : ∀ d ∈ phaseWordSet w η Y, d ∣ modulus w Y := by
    intro d hd
    exact smallIntegerDvdModulus hξ hν (dilations_pos hd)
      (by have := dilations_le hd; have := dilationPos w Y; nlinarith)
  have hL : wordLength w Csmall g Y - margin w Csmall Y ≤ phaseReadLength w Csmall g Y := by
    unfold phaseReadLength
    omega
  have hcover (a : Fin (modulus w Y)) :
      ∀ dj ∈ centralPhaseIncidences w g P k (phaseWordSet w η Y)
        (margin w Csmall Y) (wordLength w Csmall g Y) a.val b,
        sourceShift dj.1 a.val dj.2 ∈ offsets w Csmall g Y := by
    intro dj hdj
    have hc := (memCentralPhaseIncidences w g P k (phaseWordSet w η Y)
      (margin w Csmall Y) (wordLength w Csmall g Y) a.val b dj.1 dj.2).mp hdj
    apply phaseSourceOffsetCoverage w Csmall g η Y a.val
    exact mem_product.mpr ⟨hc.1, mem_Icc.mpr ⟨by omega, hc.2.2.1.trans hL⟩⟩
  have hfree := coloredWildPhaseIntensityLower hw g P k P₁ k₁ (modulus w Y) C Csmall
    (cap w Y) (primeCutoff w Y) (windowUpper w Y) (phaseWordSet w η Y)
    (offsets w Csmall g Y) (primeWindow w Y) (activeWindowColorBound hC Y)
    (margin w Csmall Y) (wordLength w Csmall g Y) (phaseReadLength w Csmall g Y)
    (modulusPos w Y) hg (by unfold wordLength; omega) (phaseLengthDivisible w Csmall g Y) b K
    (phaseReadMask w Csmall g η Y (fun a => ¬smallSaturationFailure w Csmall g Y a.val))
    hL (fun d hd => dilations_pos hd) hdQ
    (fun d hd => hperiod d (dilations_pos hd) (dilations_le hd))
    (modulusPrimeBound w Y) hupper (memPrimeWindow hY)
    (by simpa only [Nat.add_comm] using hmargin.1) hcover
  have hwildnorm := hwild 0 (phaseReadLength w Csmall g Y) b le_rfl
  have hJ : (phaseCells (phaseWordSet w η Y) (margin w Csmall Y)
      (wordLength w Csmall g Y) 0 g b).card = phaseFieldCellCount w Csmall g η Y :=
    phaseCellsCard _ _ _ _ hg (by unfold wordLength; omega) (phaseLengthDivisible w Csmall g Y) b
  change _ / ((phaseCells (phaseWordSet w η Y) (margin w Csmall Y)
      (wordLength w Csmall g Y) 0 g b).card : ℝ) ≤ _ at hwildnorm
  rw [hJ] at hwildnorm
  change centralPhaseIntensity w Csmall g η P k b Y ≤
    (coloredWildField w P₁ k₁ C Csmall hC hg η Y K
      (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).b +
    coloredFieldLowerLoss w C Csmall g hC η P k b Y K
      (fun a => ¬smallSaturationFailure w Csmall g Y a.val) + _ at hfree
  have hsum := add_le_add (add_le_add
    (le_refl ((coloredWildField w P₁ k₁ C Csmall hC hg η Y K
      (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).b)) (hloss K)) hwildnorm
  exact hfree.trans (hsum.trans_eq (by ring))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
After the genuine scale limit and then the phase approximation, the actual
filtered intensity is at least g times the original source density, up to
only the separately fixed wild-filter cost and an arbitrary error. -/
theorem coloredWildFieldLowerIntensityEventually {w : ℕ → ℕ} (hw : additive w)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C) (hCC : C ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (P₁ k₁ : ℕ) (b : Fin g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      (g : ℝ) * shiftResidueDensity w g b - ε ≤
        (coloredWildField w P₁ k₁ C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).b +
        12 * (g : ℝ) * LambertDigits.Binary.badTypeError P₁ k₁ := by
  have hη1 : η ≤ 1 := by linarith
  have herror := (LambertDigits.Binary.badTypeError_diagonal_tendsto_zero.add
    (primeResidueErrorTailTendsto w g)).const_mul (12 * (g : ℝ))
  have hcuts := (periodicPhaseIntensityTendsto hw hg hs b).sub herror
  simp only [add_zero, mul_zero, sub_zero] at hcuts
  obtain ⟨P, hP⟩ := (hcuts.eventually_const_lt
    (by linarith : (g : ℝ) * shiftResidueDensity w g b - ε / 2 <
      (g : ℝ) * shiftResidueDensity w g b)).exists
  have hscale := ((centralPhaseIntensityTendsto hdiv (Nat.cast_nonneg Csmall) hg hη hη1 P (2 * P) b).sub
    (lowerPhaseErrorRateTendsto hw hdiv C Csmall hC hpow hg hη hηhalf P (2 * P) b)).sub_const
      (12 * (g : ℝ) * (LambertDigits.Binary.badTypeError P (2 * P) + primeResidueErrorTail w g P))
  simp only [sub_zero] at hscale
  have hfinal : (g : ℝ) * shiftResidueDensity w g b - ε <
      (g : ℝ) * periodicPhaseDensity w g P (2 * P) b -
        12 * (g : ℝ) * (LambertDigits.Binary.badTypeError P (2 * P) + primeResidueErrorTail w g P) := by linarith
  filter_upwards [coloredWildFieldLowerAtCuts hw hdiv C Csmall hC hCpos hCC hg hs hη hη1
    P (2 * P) P₁ k₁ b, hscale.eventually_const_lt hfinal] with Y hlower hclose K
  have h := hlower K
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual fixed-filter lower intensity estimate is simultaneous for all
true phases, all genuine couplings and every sufficiently large real scale. -/
theorem coloredWildFieldLowerIntensityUniform {w : ℕ → ℕ} (hw : additive w)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C) (hCC : C ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (P₁ k₁ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y, ∀ b : Fin g,
      (g : ℝ) * shiftResidueDensity w g b - ε ≤
        (coloredWildField w P₁ k₁ C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).b +
        12 * (g : ℝ) * LambertDigits.Binary.badTypeError P₁ k₁ := by
  have h : ∀ᶠ Y : ℝ in atTop, ∀ b : Fin g, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      (g : ℝ) * shiftResidueDensity w g b - ε ≤
        (coloredWildField w P₁ k₁ C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).b +
        12 * (g : ℝ) * LambertDigits.Binary.badTypeError P₁ k₁ :=
    Filter.eventually_all.mpr (fun b => coloredWildFieldLowerIntensityEventually hw hdiv
      C Csmall hC hCpos hCC hpow hg hs hη hηhalf P₁ k₁ b hε)
  filter_upwards [h] with Y hY K b
  exact hY b K

end LambertDigits.Additive.Active
