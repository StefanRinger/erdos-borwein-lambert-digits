import LambertDigits.Additive.ActiveColoredField
import LambertDigits.Foundations.Canonical.Arithmetic_Model.DivisorDensityClosure

/-! # The actual active KL budget normalized by the phase-cell count

The proved divisor-density theorem is evaluated at the real active scale.
The phase restriction contributes exactly the factor g, and the original
read support pays each offset once, with its dependent rest unchanged.
-/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual active field pays its weighted arithmetic remainder only on
the original divisor support. -/
theorem coloredFieldBudgetAtScale (w : ℕ → ℕ) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {g : ℕ} (hg : 0 < g)
    {η Y : ℝ} (hη : η ≤ 1 / 2) (hξ : 1 ≤ activeScale w Y) (hν : 1 ≤ logScale w Y)
    (K : ColoredFieldCouplings w C Csmall g hC Y)
    (good : Fin (modulus w Y) → Prop) (b : Fin g) :
    (coloredField w C Csmall hC hg η Y K good b).Kbar ≤
      2 * ((offsets w (Csmall : ℝ) g Y).card : ℝ) * divisorDensity (dilation w Y) *
        Real.log ((C * cap w Y : ℕ) + 1) := by
  apply coloredPhaseFieldBudget w C (cap w Y) (windowUpper w Y)
    (phaseWordSet w η Y) (fullReadDilations w Y) (offsets w Csmall g Y) (primeWindow w Y)
    (activeWindowColorBound hC Y) (dilation w Y)
    (margin w Csmall Y) (wordLength w Csmall g Y) (phaseReadLength w Csmall g Y)
    (modulus w Y) (readMultiplicityCap w Y) (readSmallFactorCap w Y)
    (modulusPos w Y) hg (by unfold wordLength; omega) (phaseLengthDivisible w Csmall g Y) b
    (fun _ hd => dilations_pos hd) (dilations_subset_half _ hη)
  intro d hd hdD
  exact smallIntegerDvdModulus hξ hν hd (by have := dilationPos w Y; nlinarith)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The already proved divisor-density theorem supplies one fixed constant
at every sufficiently large actual active scale. -/
theorem activeDivisorDensityBound {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop,
      divisorDensity (dilation w Y) ≤ A * PaperParameter.rhoMajorant (parameterIndex w Y) := by
  obtain ⟨A, hA, hbound⟩ := divisor_density_lemma_a5
  refine ⟨A, hA, ?_⟩
  filter_upwards [(dilationTendsto hdiv).eventually_ge_atTop 3] with Y hD
  simpa only [PaperParameter.rhoMajorant, ← dilationEqPaper] using hbound (dilation w Y) hD

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The normalized actual KL cost has the explicit factor 12gA/η, with the
literal weighted cap and the original divisor-density majorant. -/
theorem coloredFieldNormalizedBudgetAtScale (w : ℕ → ℕ) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {g : ℕ} (hg : 0 < g)
    {η Y A : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hA : 0 ≤ A)
    (hξ : 1 ≤ activeScale w Y) (hν : 1 ≤ logScale w Y)
    (hx : margin w Csmall Y < wordLength w Csmall g Y)
    (hL : phaseReadLength w Csmall g Y ≤ 2 * (wordLength w Csmall g Y - margin w Csmall Y))
    (hdensity : divisorDensity (dilation w Y) ≤ A * PaperParameter.rhoMajorant (parameterIndex w Y))
    (K : ColoredFieldCouplings w C Csmall g hC Y)
    (good : Fin (modulus w Y) → Prop) (b : Fin g) :
    (coloredField w C Csmall hC hg η Y K good b).Kbar / phaseFieldCellCount w Csmall g η Y ≤
      (12 * (g : ℝ) * A / η) * PaperParameter.rhoMajorant (parameterIndex w Y) *
        Real.log ((C * cap w Y : ℕ) + 1) := by
  have hη1 : η ≤ 1 := by linarith
  have hJ : (0 : ℝ) < phaseFieldCellCount w Csmall g η Y := by
    exact_mod_cast phaseFieldCellCountPositive w Csmall hg hη hη1 hx
  have hk := phaseOffsetsPerCellLe w (Csmall : ℝ) hg hη hη1 hx hL
  have hb := coloredFieldBudgetAtScale w C Csmall hC hg hηhalf hξ hν K good b
  have hlog : 0 ≤ Real.log ((C * cap w Y : ℕ) + 1) :=
    Real.log_nonneg (by have h : (0 : ℝ) ≤ (C * cap w Y : ℕ) := Nat.cast_nonneg _; linarith)
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdensity (by positivity : 0 ≤ 2 * ((offsets w Csmall g Y).card : ℝ))) hlog
  have hcoef : 0 ≤ 2 * A * PaperParameter.rhoMajorant (parameterIndex w Y) *
      Real.log ((C * cap w Y : ℕ) + 1) :=
    mul_nonneg (mul_nonneg (by positivity) (PaperParameter.rho_majorant_nonneg _)) hlog
  calc
    _ ≤ (2 * ((offsets w Csmall g Y).card : ℝ) *
        (A * PaperParameter.rhoMajorant (parameterIndex w Y)) *
        Real.log ((C * cap w Y : ℕ) + 1)) / phaseFieldCellCount w Csmall g η Y :=
      div_le_div_of_nonneg_right (hb.trans hstep) hJ.le
    _ = (((offsets w Csmall g Y).card : ℝ) / phaseFieldCellCount w Csmall g η Y) *
        (2 * A * PaperParameter.rhoMajorant (parameterIndex w Y) *
          Real.log ((C * cap w Y : ℕ) + 1)) := by ring
    _ ≤ (6 * (g : ℝ) / η) * (2 * A * PaperParameter.rhoMajorant (parameterIndex w Y) *
          Real.log ((C * cap w Y : ℕ) + 1)) := mul_le_mul_of_nonneg_right hk hcoef
    _ = _ := by ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual phase-field KL bound holds uniformly on all sufficiently large
real scales, with one proved constant and no remaining density assumption. -/
theorem coloredFieldNormalizedBudgetEventually (w : ℕ → ℕ) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      ∀ good : Fin (modulus w Y) → Prop, ∀ b : Fin g,
      (coloredField w C Csmall hC hg η Y K good b).Kbar / phaseFieldCellCount w Csmall g η Y ≤
        (12 * (g : ℝ) * A / η) * PaperParameter.rhoMajorant (parameterIndex w Y) *
          Real.log ((C * cap w Y : ℕ) + 1) := by
  obtain ⟨A, hA, hdensity⟩ := activeDivisorDensityBound hdiv
  refine ⟨A, hA, ?_⟩
  filter_upwards [hdensity, (activeScaleTendsto hdiv).eventually_ge_atTop 1,
    (logScaleTendsto hdiv).eventually_ge_atTop 1,
    phaseLengthPositiveEventually hdiv (Csmall : ℝ) hg,
    readingLengthLeTwicePhaseEventually hdiv (show 0 ≤ (Csmall : ℝ) from Nat.cast_nonneg _) hg]
      with Y hd hξ hν hx hL K good b
  exact coloredFieldNormalizedBudgetAtScale w C Csmall hC hg hη hηhalf hA.le
    hξ hν hx hL hd K good b

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal integer deletion caps fit the real m1 and majorants used
by the all-scale void and collision kernels.
-/
theorem coloredFieldCutoffBounds (w : ℕ → ℕ) (Csmall : ℕ) (hCs : 1 ≤ Csmall)
    {Y : ℝ} (hν : 0 ≤ logScale w Y) :
    (readMultiplicityCap w Y : ℝ) ≤ PaperParameter.m1 (parameterIndex w Y) ∧
      ((2 * (Csmall * readSmallFactorCap w Y) + 1 : ℕ) : ℝ) ≤
        (Csmall : ℝ) * (2 * PaperParameter.B1 (parameterIndex w Y) + 1) := by
  have hm : 0 ≤ PaperParameter.m1 (parameterIndex w Y) := by
    unfold PaperParameter.m1
    rw [parameterIndexNu]
    exact Real.rpow_nonneg hν _
  have hB : 0 ≤ PaperParameter.B1 (parameterIndex w Y) := by
    unfold PaperParameter.B1
    exact sq_nonneg _
  constructor
  · exact Nat.floor_le hm
  · have hb : (readSmallFactorCap w Y : ℝ) ≤ PaperParameter.B1 (parameterIndex w Y) :=
      Nat.floor_le hB
    have hprod := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg Csmall)
    have hCsR : (1 : ℝ) ≤ Csmall := by exact_mod_cast hCs
    push_cast
    nlinarith

end LambertDigits.Additive.Active
