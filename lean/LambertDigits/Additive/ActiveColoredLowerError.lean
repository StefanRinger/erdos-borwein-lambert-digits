import LambertDigits.Additive.ColoredPhaseLowerLossMeans
import LambertDigits.Additive.ActiveColoredUpperError

/-! # The genuine three additional lower phase errors on active scales -/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual normalized seven-loss mean at the active phase parameters. -/
def coloredFieldLowerLoss (w : ℕ → ℕ) (C Csmall g : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (η : ℝ) (P k : ℕ) (b : Fin g) (Y : ℝ)
    (K : ColoredFieldCouplings w C Csmall g hC Y)
    (good : Fin (modulus w Y) → Prop) : ℝ :=
  coloredLowerLossMean w g P k (modulus w Y) C Csmall (cap w Y) (primeCutoff w Y)
    (windowUpper w Y) (phaseWordSet w η Y) (offsets w Csmall g Y) (primeWindow w Y)
    (activeWindowColorBound hC Y) (margin w Csmall Y) (wordLength w Csmall g Y) b K
    (phaseReadMask w Csmall g η Y good)

private theorem uniformOffsetMeanEq (Q : ℕ) (T : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (1 / (Q : ℝ)) * ∑ a : Fin Q, ∑ t : Offset T, f a.val t.val =
      residueAverage Q (fun a => ∑ t ∈ T, f a t) := by
  have hsum (a : ℕ) : (∑ t : Offset T, f a t.val) = ∑ t ∈ T, f a t :=
    Finset.sum_coe_sort T (fun t => f a t)
  simp_rw [hsum]
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ t ∈ T, f a t)]
  unfold residueAverage
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The active lower loss is the common actual upper error plus its actual
small-value and read-mask costs and an incidence-weighted Poisson tail. -/
theorem coloredFieldLowerLossLeExtras (w : ℕ → ℕ) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (g : ℕ) (η Y : ℝ) (P k : ℕ) (b : Fin g)
    (K : ColoredFieldCouplings w C Csmall g hC Y) (good : ℕ → Prop)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (htail : ∀ (a : Fin (modulus w Y)) (t : Offset (offsets w Csmall g Y)),
      (K a).law.eventMass (fun nz =>
        margin w Csmall Y - (C + Csmall) * cap w Y <
          collapseColors C (offsets w Csmall g Y) nz.2 t) ≤ ρ) :
    coloredFieldLowerLoss w C Csmall g hC η P k b Y K (fun a => good a.val) ≤
      coloredFieldUpperLoss w C Csmall g hC η P k Y K +
      smallValueLossIntensity w w Csmall Csmall g η P k b Y +
      readMaskLossIntensity w Csmall g η (fun _ a => good a) Y +
      ((phaseIncidenceCount w Csmall g η Y : ℝ) / phaseFieldCellCount w Csmall g η Y) * ρ := by
  have hL : wordLength w Csmall g Y - margin w Csmall Y ≤ phaseReadLength w Csmall g Y := by
    unfold phaseReadLength
    omega
  have hfree := coloredLowerLossMeanLeExtras w g P k (modulus w Y) C Csmall (cap w Y)
    (primeCutoff w Y) (windowUpper w Y) (phaseWordSet w η Y) (offsets w Csmall g Y)
    (primeWindow w Y) (activeWindowColorBound hC Y) (margin w Csmall Y) (wordLength w Csmall g Y)
    (phaseReadLength w Csmall g Y) b K (phaseReadMask w Csmall g η Y (fun a => good a.val))
    (modulusPos w Y) hL (fun a => phaseSourceOffsetCoverage w Csmall g η Y a.val) ρ hρ htail
  have hsmall :
      ((1 / (modulus w Y : ℝ)) * ∑ a : Fin (modulus w Y), ∑ t : Offset (offsets w Csmall g Y),
        (coloredSmallValueLoss w g P k (modulus w Y) Csmall (cap w Y) (phaseWordSet w η Y)
          (margin w Csmall Y) (wordLength w Csmall g Y) a.val t.val b : ℝ)) /
          phaseFieldCellCount w Csmall g η Y = smallValueLossIntensity w w Csmall Csmall g η P k b Y := by
    rw [uniformOffsetMeanEq (modulus w Y) (offsets w Csmall g Y)
      (fun a t => (coloredSmallValueLoss w g P k (modulus w Y) Csmall (cap w Y)
        (phaseWordSet w η Y) (margin w Csmall Y) (wordLength w Csmall g Y) a t b : ℝ))]
    rfl
  have hread :
      ((1 / (modulus w Y : ℝ)) * ∑ a : Fin (modulus w Y), ∑ t : Offset (offsets w Csmall g Y),
        (coloredReadLoss w g P k (phaseWordSet w η Y) (margin w Csmall Y)
          (wordLength w Csmall g Y) a.val t.val b
          (phaseReadMask w Csmall g η Y (fun a => good a.val) a) : ℝ)) /
            phaseFieldCellCount w Csmall g η Y ≤
      readMaskLossIntensity w Csmall g η (fun _ a => good a) Y := by
    change ((1 / (modulus w Y : ℝ)) * ∑ a : Fin (modulus w Y), ∑ t : Offset (offsets w Csmall g Y),
        (coloredReadLoss w g P k (phaseWordSet w η Y) (margin w Csmall Y)
          (wordLength w Csmall g Y) a.val t.val b
          (coloredPhaseRead (good a.val) (phaseWordSet w η Y) (fullReadDilations w Y)
            (dilation w Y) (phaseReadLength w Csmall g Y) a.val (readMultiplicityCap w Y)
            (readSmallFactorCap w Y) (modulus w Y)) : ℝ)) / _ ≤ _
    rw [uniformOffsetMeanEq (modulus w Y) (offsets w Csmall g Y)
      (fun a t => (coloredReadLoss w g P k (phaseWordSet w η Y) (margin w Csmall Y)
        (wordLength w Csmall g Y) a t b
        (coloredPhaseRead (good a) (phaseWordSet w η Y) (fullReadDilations w Y)
          (dilation w Y) (phaseReadLength w Csmall g Y) a (readMultiplicityCap w Y)
          (readSmallFactorCap w Y) (modulus w Y)) : ℝ))]
    unfold readMaskLossIntensity readMaskDiscardMean residueAverage
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro t ht
    have hb := card_le_card (centralPhaseFiberSubsetFull w g P k (phaseWordSet w η Y)
      (margin w Csmall Y) (wordLength w Csmall g Y) (phaseReadLength w Csmall g Y) a t b hL)
    unfold coloredReadLoss readMaskDiscardCost
    split_ifs
    · norm_num
    · exact_mod_cast hb
  change coloredFieldLowerLoss w C Csmall g hC η P k b Y K (fun a => good a.val) ≤
    coloredFieldUpperLoss w C Csmall g hC η P k Y K + _ + _ + _ at hfree
  dsimp only [phaseFieldCellCount] at hsmall hread
  rw [hsmall] at hfree
  have hfinal := hfree.trans (add_le_add (add_le_add le_rfl hread) le_rfl)
  simpa only [phaseFieldCellCount, phaseIncidenceCount, Nat.cast_mul] using hfinal

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The complete actual all-scale lower remainder after fixed cutoff errors,
using exactly the canonical saturation-good initial mask. -/
def lowerPhaseErrorRate (w : ℕ → ℕ) (C Csmall g : ℕ) (η : ℝ)
    (P k : ℕ) (b : Fin g) (Y : ℝ) : ℝ :=
  upperPhaseErrorRate w C Csmall g Y +
    smallValueLossIntensity w w Csmall Csmall g η P k b Y +
    readMaskLossIntensity w Csmall g η (fun Y a => ¬smallSaturationFailure w Csmall g Y a) Y +
    (2 * (g : ℝ)) * Real.exp (-activeScale w Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
All genuine extra lower errors vanish for each fixed source cut, through
all real scales and with the original initial-class weights. -/
theorem lowerPhaseErrorRateTendsto {w : ℕ → ℕ} (hw : additive w)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    {g : ℕ} (hg : 0 < g) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (P k : ℕ) (b : Fin g) :
    Tendsto (lowerPhaseErrorRate w C Csmall g η P k b) atTop (𝓝 0) := by
  have hsmall := smallValueLossIntensityTendsto hw hpow hdiv (Nat.cast_nonneg Csmall) hg hη (by linarith) P k b
  have hread := saturationReadMaskLossIntensityTendsto hdiv (Nat.cast_nonneg Csmall) hg hη hηhalf
  have htail := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (activeScaleTendsto hdiv)).const_mul (2 * (g : ℝ))
  have h := (((upperPhaseErrorRateTendsto hdiv C Csmall hC hg).add hsmall).add hread).add htail
  change Tendsto (fun Y => upperPhaseErrorRate w C Csmall g Y +
    smallValueLossIntensity w w Csmall Csmall g η P k b Y +
    readMaskLossIntensity w Csmall g η (fun Y a => ¬smallSaturationFailure w Csmall g Y a) Y +
    (2 * (g : ℝ)) * Real.exp (-activeScale w Y)) atTop (𝓝 0)
  simpa only [zero_add, mul_zero, Function.comp_apply] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual canonical lower loss has only the explicit fixed-cut source
errors left; its complete remaining error is proved to vanish above. -/
theorem coloredFieldLowerLossEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C) (hCC : C ≤ Csmall)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (P k : ℕ) (b : Fin g) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      coloredFieldLowerLoss w C Csmall g hC η P k b Y K
        (fun a => ¬smallSaturationFailure w Csmall g Y a.val) ≤
        12 * (g : ℝ) * (LambertDigits.Binary.badTypeError P k + primeResidueErrorTail w g P) +
          lowerPhaseErrorRate w C Csmall g η P k b Y := by
  filter_upwards [coloredFieldUpperLossEventually hdiv C Csmall hC hg hs hη hη1 P k,
    activeColoredPoissonTailEventually hCpos hCC hdiv,
    phaseIncidencesPerCellEventually hdiv (Nat.cast_nonneg Csmall) hg hη hη1]
    with Y hupper htail hI K
  have hfree := coloredFieldLowerLossLeExtras w C Csmall hC g η Y P k b K
    (fun a => ¬smallSaturationFailure w Csmall g Y a) (Real.exp (-activeScale w Y)) (by positivity)
    (fun a t => by
      have ht := htail (offsets w Csmall g Y) (activeWindowColorBound hC Y) (sampleScale w Y)
        (modulus w Y) a (K a) t
      simpa only [activeColoredTailCut, Nat.add_comm] using ht)
  have htailnorm := mul_le_mul_of_nonneg_right hI (Real.exp_pos (-activeScale w Y)).le
  have hsum := add_le_add (add_le_add (add_le_add (hupper K)
    (le_refl (smallValueLossIntensity w w Csmall Csmall g η P k b Y)))
    (le_refl (readMaskLossIntensity w Csmall g η
      (fun _ a => ¬smallSaturationFailure w Csmall g Y a) Y))) htailnorm
  exact hfree.trans (hsum.trans_eq (by unfold lowerPhaseErrorRate readMaskLossIntensity; ring))

end LambertDigits.Additive.Active
