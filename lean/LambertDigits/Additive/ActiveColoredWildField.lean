import LambertDigits.Additive.ColoredWildPhaseBounds
import LambertDigits.Additive.ActiveFieldNormalization

/-! # The genuine active incidence-filtered coloured field and all its bounds -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual active field with the fixed incidence-wise capped-source wild
filter. The complete raw laws, source classes and phase-cell set remain unchanged. -/
def coloredWildField (w : ℕ → ℕ) (P₁ k₁ C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {g : ℕ} (hg : 0 < g) (η Y : ℝ)
    (K : ColoredFieldCouplings w C Csmall g hC Y)
    (good : Fin (modulus w Y) → Prop) (b : Fin g) :
    ReadField (Fin (modulus w Y)) (phaseFieldCellCount w Csmall g η Y)
      (offsets w (Csmall : ℝ) g Y).card :=
  coloredWildPhaseField w P₁ k₁ C (cap w Y) (windowUpper w Y)
    (phaseWordSet w η Y) (offsets w Csmall g Y) (primeWindow w Y)
    (activeWindowColorBound hC Y) (margin w Csmall Y) (wordLength w Csmall g Y)
    (phaseReadLength w Csmall g Y) (modulus w Y) (modulusPos w Y) hg
    (by unfold wordLength; omega) (phaseLengthDivisible w Csmall g Y) b K
    (phaseReadMask w Csmall g η Y good)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual filtered active field inherits the complete already proved geometry. -/
theorem coloredWildFieldGeometryEventually {w : ℕ → ℕ} (hw : additive w) (P₁ k₁ C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p^v) ≤ Csmall*v)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) {η : ℝ} (hηhalf : η ≤ 1/2) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      ∀ good : Fin (modulus w Y) → Prop, ∀ b : Fin g,
      Geometry (coloredWildField w P₁ k₁ C Csmall hC hg η Y K good b)
        (phaseIncidenceCount w Csmall g η Y)
        (2*(Csmall*readSmallFactorCap w Y)+1) (readMultiplicityCap w Y)
        (coloredFieldMultiplicity w Csmall g η Y good) := by
  filter_upwards [coloredFieldGeometryEventually hw C Csmall hC hpow hdiv hg hηhalf]
    with Y hY K good b
  exact coloredWildPhaseGeometry w P₁ k₁ C (cap w Y) (windowUpper w Y)
    (phaseWordSet w η Y) (offsets w Csmall g Y) (primeWindow w Y)
    (activeWindowColorBound hC Y) (margin w Csmall Y) (wordLength w Csmall g Y)
    (phaseReadLength w Csmall g Y) (modulus w Y) (modulusPos w Y) hg
    (by unfold wordLength; omega) (phaseLengthDivisible w Csmall g Y) b K
    (phaseReadMask w Csmall g η Y good) _ _ _ _ (hY K good b)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The same actual weighted-Poisson atom envelope controls every filtered cell. -/
theorem coloredWildFieldAtomsEventually (w : ℕ → ℕ) (P₁ k₁ C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) (η : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      ∀ good : Fin (modulus w Y) → Prop, ∀ b : Fin g, ∀ a i c,
      (coloredWildField w P₁ k₁ C Csmall hC hg η Y K good b).referenceHitMass a i c ≤
        activePoissonAtomEnvelope w C Y := by
  filter_upwards [coloredFieldAtomsEventually w C Csmall hC hCpos hdiv hg η]
    with Y hY K good b a i c
  exact (coloredWildPhaseReferenceHitLe w P₁ k₁ C (cap w Y) (windowUpper w Y)
    (phaseWordSet w η Y) (offsets w Csmall g Y) (primeWindow w Y)
    (activeWindowColorBound hC Y) (margin w Csmall Y) (wordLength w Csmall g Y)
    (phaseReadLength w Csmall g Y) (modulus w Y) (modulusPos w Y) hg
    (by unfold wordLength; omega) (phaseLengthDivisible w Csmall g Y) b K
    (phaseReadMask w Csmall g η Y good) a i c).trans (hY K good b a i c)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual active field pays its weighted arithmetic remainder only on
the original divisor support. -/
theorem coloredWildFieldBudgetAtScale (w : ℕ → ℕ) (P₁ k₁ C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {g : ℕ} (hg : 0 < g)
    {η Y : ℝ} (hη : η ≤ 1 / 2) (hξ : 1 ≤ activeScale w Y) (hν : 1 ≤ logScale w Y)
    (K : ColoredFieldCouplings w C Csmall g hC Y)
    (good : Fin (modulus w Y) → Prop) (b : Fin g) :
    (coloredWildField w P₁ k₁ C Csmall hC hg η Y K good b).Kbar ≤
      2 * ((offsets w (Csmall : ℝ) g Y).card : ℝ) * divisorDensity (dilation w Y) *
        Real.log ((C * cap w Y : ℕ) + 1) := by
  apply coloredWildPhaseFieldBudget w P₁ k₁ C (cap w Y) (windowUpper w Y)
    (phaseWordSet w η Y) (fullReadDilations w Y) (offsets w Csmall g Y) (primeWindow w Y)
    (activeWindowColorBound hC Y) (dilation w Y)
    (margin w Csmall Y) (wordLength w Csmall g Y) (phaseReadLength w Csmall g Y)
    (modulus w Y) (readMultiplicityCap w Y) (readSmallFactorCap w Y)
    (modulusPos w Y) hg (by unfold wordLength; omega) (phaseLengthDivisible w Csmall g Y) b
    (fun _ hd => dilations_pos hd) (dilations_subset_half _ hη)
  intro d hd hdD
  exact smallIntegerDvdModulus hξ hν hd (by have := dilationPos w Y; nlinarith)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The normalized actual KL cost has the explicit factor 12gA/η, with the
literal weighted cap and the original divisor-density majorant. -/
theorem coloredWildFieldNormalizedBudgetAtScale (w : ℕ → ℕ) (P₁ k₁ C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {g : ℕ} (hg : 0 < g)
    {η Y A : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hA : 0 ≤ A)
    (hξ : 1 ≤ activeScale w Y) (hν : 1 ≤ logScale w Y)
    (hx : margin w Csmall Y < wordLength w Csmall g Y)
    (hL : phaseReadLength w Csmall g Y ≤ 2 * (wordLength w Csmall g Y - margin w Csmall Y))
    (hdensity : divisorDensity (dilation w Y) ≤ A * PaperParameter.rhoMajorant (parameterIndex w Y))
    (K : ColoredFieldCouplings w C Csmall g hC Y)
    (good : Fin (modulus w Y) → Prop) (b : Fin g) :
    (coloredWildField w P₁ k₁ C Csmall hC hg η Y K good b).Kbar / phaseFieldCellCount w Csmall g η Y ≤
      (12 * (g : ℝ) * A / η) * PaperParameter.rhoMajorant (parameterIndex w Y) *
        Real.log ((C * cap w Y : ℕ) + 1) := by
  have hη1 : η ≤ 1 := by linarith
  have hJ : (0 : ℝ) < phaseFieldCellCount w Csmall g η Y := by
    exact_mod_cast phaseFieldCellCountPositive w Csmall hg hη hη1 hx
  have hk := phaseOffsetsPerCellLe w (Csmall : ℝ) hg hη hη1 hx hL
  have hb := coloredWildFieldBudgetAtScale w P₁ k₁ C Csmall hC hg hηhalf hξ hν K good b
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
theorem coloredWildFieldNormalizedBudgetEventually (w : ℕ → ℕ) (P₁ k₁ C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      ∀ good : Fin (modulus w Y) → Prop, ∀ b : Fin g,
      (coloredWildField w P₁ k₁ C Csmall hC hg η Y K good b).Kbar / phaseFieldCellCount w Csmall g η Y ≤
        (12 * (g : ℝ) * A / η) * PaperParameter.rhoMajorant (parameterIndex w Y) *
          Real.log ((C * cap w Y : ℕ) + 1) := by
  obtain ⟨A, hA, hdensity⟩ := activeDivisorDensityBound hdiv
  refine ⟨A, hA, ?_⟩
  filter_upwards [hdensity, (activeScaleTendsto hdiv).eventually_ge_atTop 1,
    (logScaleTendsto hdiv).eventually_ge_atTop 1,
    phaseLengthPositiveEventually hdiv (Csmall : ℝ) hg,
    readingLengthLeTwicePhaseEventually hdiv (show 0 ≤ (Csmall : ℝ) from Nat.cast_nonneg _) hg]
      with Y hd hξ hν hx hL K good b
  exact coloredWildFieldNormalizedBudgetAtScale w P₁ k₁ C Csmall hC hg hη hηhalf hA.le
    hξ hν hx hL hd K good b

end LambertDigits.Additive.Active
