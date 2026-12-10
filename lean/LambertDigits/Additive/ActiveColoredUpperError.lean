import LambertDigits.Additive.ActivePhaseSourceGeometry
import LambertDigits.Additive.ColoredPhaseUpperErrors

/-! # The actual upper phase error on every active real scale -/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual four-loss intensity of the genuine active phase field. -/
def coloredFieldUpperLoss (w : ℕ → ℕ) (C Csmall g : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (η : ℝ) (P k : ℕ) (Y : ℝ)
    (K : ColoredFieldCouplings w C Csmall g hC Y) : ℝ :=
  coloredUpperLossMean w g P k (modulus w Y) C (cap w Y) (primeCutoff w Y)
    (windowUpper w Y) (phaseWordSet w η Y) (offsets w Csmall g Y) (primeWindow w Y)
    (activeWindowColorBound hC Y) (margin w Csmall Y) (wordLength w Csmall g Y)
    (phaseReadLength w Csmall g Y) K

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The explicit actual common-source and whole-coupling remainder in the
upper phase comparison; the fixed-cutoff costs are kept separately. -/
def upperPhaseErrorRate (w : ℕ → ℕ) (C Csmall g : ℕ) (Y : ℝ) : ℝ :=
  (2 * (g : ℝ)) * (arithmeticFailureMass w C Csmall g Y + 4 / activeScale w Y ^ 4)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual common upper error is nonnegative at every scale. -/
theorem upperPhaseErrorRateNonneg (w : ℕ → ℕ) (C Csmall g : ℕ) (Y : ℝ) :
    0 ≤ upperPhaseErrorRate w C Csmall g Y := by
  unfold upperPhaseErrorRate
  apply mul_nonneg (by positivity)
  exact add_nonneg (arithmeticFailureMassNonneg w C Csmall g Y) (by positivity)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The common actual upper error vanishes along every real arithmetic scale. -/
theorem upperPhaseErrorRateTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {g : ℕ} (hg : 0 < g) :
    Tendsto (upperPhaseErrorRate w C Csmall g) atTop (𝓝 0) := by
  have hcouple := ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp
    (activeScaleTendsto hdiv)).const_div_atTop (4 : ℝ)
  have h := ((arithmeticFailureMassTendsto hdiv C hC (Nat.cast_nonneg Csmall) hg).add hcouple).const_mul
    (2 * (g : ℝ))
  change Tendsto (fun Y : ℝ =>
    (2 * (g : ℝ)) * (arithmeticFailureMass w C Csmall g Y + 4 / activeScale w Y ^ 4)) atTop (𝓝 0)
  simpa only [zero_add, mul_zero, Function.comp_apply] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
At fixed cuts the actual upper error is uniformly bounded by twelve g
times the two original source tails, plus a proved all-scale zero remainder. -/
theorem coloredFieldUpperLossEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {g : ℕ} (hg : 0 < g)
    (hs : Summable (primeResidueErrorWeight w g)) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (P k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      coloredFieldUpperLoss w C Csmall g hC η P k Y K ≤
        12 * (g : ℝ) * (LambertDigits.Binary.badTypeError P k + primeResidueErrorTail w g P) +
          upperPhaseErrorRate w C Csmall g Y := by
  have hW := activePhaseNormalizedExceptionLe (LambertDigits.Binary.badType P k)
    (LambertDigits.Binary.badTypeError_nonneg P k) (LambertDigits.Binary.badType_prefix_count_le P k)
    hdiv (Nat.cast_nonneg Csmall) hg hη hη1
  have hT := activePhaseNormalizedExceptionLe (exceptionalPrimeSource w g P)
    ((primeResidueErrorNonneg w g).2 P)
    (prefixCountLeOfFractionLe _ (fun V => exceptionalPrimeSourceFractionBound w g P V hs))
    hdiv (Nat.cast_nonneg Csmall) hg hη hη1
  filter_upwards [hW, hT, phaseLengthPositiveEventually hdiv Csmall hg,
    readingLengthLeTwicePhaseEventually hdiv (Nat.cast_nonneg Csmall) hg,
    phaseIncidencesPerCellEventually hdiv (Nat.cast_nonneg Csmall) hg hη hη1]
    with Y hW hT hx hL hI K
  let b₀ : Fin g := ⟨0, hg⟩
  have hJ : (phaseCells (phaseWordSet w η Y) (margin w Csmall Y)
      (wordLength w Csmall g Y) 0 g b₀).card = phaseFieldCellCount w Csmall g η Y :=
    phaseCellsCard _ _ _ _ hg hx.le (phaseLengthDivisible w Csmall g Y) b₀
  have hwild := hW 0 (phaseReadLength w Csmall g Y) b₀ le_rfl
  have hthin := hT 0 (phaseReadLength w Csmall g Y) b₀ le_rfl
  change _ / ((phaseCells (phaseWordSet w η Y) (margin w Csmall Y)
      (wordLength w Csmall g Y) 0 g b₀).card : ℝ) ≤ _ at hwild hthin
  rw [hJ] at hwild hthin
  have harith := sampleCommonSourceDiscardNormalizedLe (N := sampleScale w Y)
    (arithmeticFailure w C Csmall g Y) (modulusPos w Y) hg (phaseWordSet w η Y)
    (dilations_nonempty (dilationPos w Y) hη hη1) (margin w Csmall Y)
    (wordLength w Csmall g Y) 0 (phaseReadLength w Csmall g Y) b₀ hx
    (phaseLengthDivisible w Csmall g Y) hL
  rw [hJ] at harith
  have hcouple := mul_le_mul_of_nonneg_right hI (by positivity : 0 ≤ 4 / activeScale w Y ^ 4)
  have hfree := coloredUpperLossMeanLeSource (arithmeticFailure w C Csmall g Y) w
    g P k (modulus w Y) C (cap w Y) (primeCutoff w Y) (windowUpper w Y)
    (phaseWordSet w η Y) (offsets w Csmall g Y) (primeWindow w Y)
    (activeWindowColorBound hC Y) (margin w Csmall Y) (wordLength w Csmall g Y)
    (phaseReadLength w Csmall g Y) (modulusPos w Y) K
    (fun a => phaseSourceOffsetCoverage w Csmall g η Y a.val)
    (fun n hn t => arithmeticGoodAtOffset hn t.property)
  rw [upperSourceExceptionSampleMean, add_div, add_div] at hfree
  change coloredFieldUpperLoss w C Csmall g hC η P k Y K ≤ _ at hfree
  have hbound := add_le_add (add_le_add (add_le_add hwild hthin) harith) hcouple
  calc
    _ ≤ _ := hfree
    _ ≤ 12 * (g : ℝ) * LambertDigits.Binary.badTypeError P k +
        12 * (g : ℝ) * primeResidueErrorTail w g P +
        (2 * (g : ℝ)) * arithmeticFailureMass w C Csmall g Y +
        (2 * (g : ℝ)) * (4 / activeScale w Y ^ 4) := by
      simpa only [phaseFieldCellCount, phaseIncidenceCount, Nat.cast_mul,
        arithmeticFailureMass, phaseWordSet] using hbound
    _ = _ := by unfold upperPhaseErrorRate; ring

end LambertDigits.Additive.Active
