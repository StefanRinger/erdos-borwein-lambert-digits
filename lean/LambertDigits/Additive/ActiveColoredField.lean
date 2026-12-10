import LambertDigits.Additive.ActivePhaseFieldParameters
import LambertDigits.Additive.ActiveReadDeletion
import LambertDigits.Additive.ColoredPhaseFieldAtoms
import LambertDigits.Additive.ColoredPhaseBudget
import LambertDigits.Additive.ColoredPoissonActive

/-! # The complete actual coloured phase field at each active scale

All sizes, masks, classes, colour means and scalar laws are the literal
arithmetic ones. Good initial classes are a list mask only; their uniform
probability weights and their full phase-cell sets are not modified.
-/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Sieve.PrimeClasses
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual retained read mask at the active scale. -/
def phaseReadMask (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (η Y : ℝ)
    (good : Fin (modulus w Y) → Prop) (a : Fin (modulus w Y)) : ℕ → Prop :=
  coloredPhaseRead (good a) (phaseWordSet w η Y) (fullReadDilations w Y)
    (dilation w Y) (phaseReadLength w C' g Y) a.val
    (readMultiplicityCap w Y) (readSmallFactorCap w Y) (modulus w Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The genuine full-colour couplings, one in each original uniform class. -/
abbrev ColoredFieldCouplings (w : ℕ → ℕ) (C Csmall g : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (Y : ℝ) :=
  ∀ a : Fin (modulus w Y),
    ColorModelCoupling (sampleScale w Y) (activeScale w Y) (modulus w Y)
      (offsets w (Csmall : ℝ) g Y) (primeWindow w Y)
      (valueColor w C (primeWindow w Y) (activeWindowColorBound hC Y)) a

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual phase field with the literal active parameters and the complete
joint weighted-colour budget. -/
def coloredField (w : ℕ → ℕ) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {g : ℕ} (hg : 0 < g) (η Y : ℝ)
    (K : ColoredFieldCouplings w C Csmall g hC Y)
    (good : Fin (modulus w Y) → Prop) (b : Fin g) :
    ReadField (Fin (modulus w Y)) (phaseFieldCellCount w Csmall g η Y)
      (offsets w (Csmall : ℝ) g Y).card :=
  coloredPhaseField w C (cap w Y) (windowUpper w Y)
    (phaseWordSet w η Y) (offsets w Csmall g Y) (primeWindow w Y)
    (activeWindowColorBound hC Y)
    (margin w Csmall Y) (wordLength w Csmall g Y) (phaseReadLength w Csmall g Y)
    (modulus w Y) (modulusPos w Y) hg (by unfold wordLength; omega)
    (phaseLengthDivisible w Csmall g Y) b K (phaseReadMask w Csmall g η Y good)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual per-offset multiplicities of the active retained field. -/
def coloredFieldMultiplicity (w : ℕ → ℕ) (Csmall g : ℕ) (η Y : ℝ)
    (good : Fin (modulus w Y) → Prop) :
    Fin (modulus w Y) → Fin (offsets w (Csmall : ℝ) g Y).card → ℕ :=
  coloredPhaseMultiplicity (phaseWordSet w η Y) (fullReadDilations w Y)
    (offsets w Csmall g Y) (dilation w Y) (phaseReadLength w Csmall g Y)
    (modulus w Y) (readMultiplicityCap w Y) (readSmallFactorCap w Y) good

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
All original uniform class weights remain unchanged at every active scale. -/
theorem coloredFieldInitialWeight (w : ℕ → ℕ) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {g : ℕ} (hg : 0 < g) (η Y : ℝ)
    (K : ColoredFieldCouplings w C Csmall g hC Y)
    (good : Fin (modulus w Y) → Prop) (b : Fin g) (a : Fin (modulus w Y)) :
    (coloredField w C Csmall hC hg η Y K good b).π a = (modulus w Y : ℝ)⁻¹ := rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every finite active field has the exact geometric bounds once the actual
modulus contains the retained positive dilations. -/
theorem coloredFieldGeometryAtScale {w : ℕ → ℕ} (hw : additive w) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    {g : ℕ} (hg : 0 < g) {η Y : ℝ} (hη : η ≤ 1 / 2)
    (hξ : 1 ≤ activeScale w Y) (hν : 1 ≤ logScale w Y)
    (K : ColoredFieldCouplings w C Csmall g hC Y)
    (good : Fin (modulus w Y) → Prop) (b : Fin g) :
    Geometry (coloredField w C Csmall hC hg η Y K good b)
      (phaseIncidenceCount w Csmall g η Y)
      (2 * (Csmall * readSmallFactorCap w Y) + 1) (readMultiplicityCap w Y)
      (coloredFieldMultiplicity w Csmall g η Y good) := by
  apply coloredPhaseFieldGeometry hw C (cap w Y) Csmall hpow
    (windowUpper w Y) (phaseWordSet w η Y) (fullReadDilations w Y)
    (offsets w Csmall g Y) (primeWindow w Y) (activeWindowColorBound hC Y)
    (dilation w Y) (margin w Csmall Y) (wordLength w Csmall g Y)
    (phaseReadLength w Csmall g Y) (modulus w Y)
    (readMultiplicityCap w Y) (readSmallFactorCap w Y) (modulusPos w Y)
    hg (by unfold wordLength; omega) (phaseLengthDivisible w Csmall g Y) b
    (fun _ hd => dilations_pos hd) (fun _ hd => dilations_le hd)
    (dilations_subset_half _ hη)
  intro d hd
  exact smallIntegerDvdModulus hξ hν (dilations_pos hd)
    (by have := dilations_le hd; have := dilationPos w Y; nlinarith)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The complete actual geometry holds uniformly through all large real scales,
for every good-class mask, genuine coupling and selected phase. -/
theorem coloredFieldGeometryEventually {w : ℕ → ℕ} (hw : additive w) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) {η : ℝ} (hη : η ≤ 1 / 2) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      ∀ good : Fin (modulus w Y) → Prop, ∀ b : Fin g,
    Geometry (coloredField w C Csmall hC hg η Y K good b)
      (phaseIncidenceCount w Csmall g η Y)
      (2 * (Csmall * readSmallFactorCap w Y) + 1) (readMultiplicityCap w Y)
      (coloredFieldMultiplicity w Csmall g η Y good) := by
  filter_upwards [(activeScaleTendsto hdiv).eventually_ge_atTop 1,
    (logScaleTendsto hdiv).eventually_ge_atTop 1] with Y hξ hν K good b
  exact coloredFieldGeometryAtScale hw C Csmall hC hpow hg hη hξ hν K good b

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The true active reference atoms obey the same uniform weighted-Poisson
envelope in every retained phase cell. -/
theorem coloredFieldAtomsAtScale (w : ℕ → ℕ) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C) {g : ℕ} (hg : 0 < g)
    (η Y : ℝ) (hμ : 2 * (C : ℝ) ≤ windowMass w Y)
    (K : ColoredFieldCouplings w C Csmall g hC Y)
    (good : Fin (modulus w Y) → Prop) (b : Fin g)
    (a : Fin (modulus w Y)) (i : Fin (offsets w (Csmall : ℝ) g Y).card)
    (c : Fin (phaseFieldCellCount w Csmall g η Y)) :
    (coloredField w C Csmall hC hg η Y K good b).referenceHitMass a i c ≤
      activePoissonAtomEnvelope w C Y := by
  have hmean : 2 * (C : ℝ) ≤ mean (primeWindow w Y) := by
    simpa only [activeWindowMeanEq] using hμ
  exact coloredPhaseReferencePoissonAtomLe w C (cap w Y) (windowUpper w Y)
    (phaseWordSet w η Y) (offsets w Csmall g Y) (primeWindow w Y)
    (activeWindowColorBound hC Y)
    (margin w Csmall Y) (wordLength w Csmall g Y) (phaseReadLength w Csmall g Y)
    (modulus w Y) (modulusPos w Y) hg (by unfold wordLength; omega)
    (phaseLengthDivisible w Csmall g Y) b K (phaseReadMask w Csmall g η Y good)
    hCpos (activeWindowColorNonzero w Y) hmean (fun _ hd => dilations_pos hd) a i c
    |>.trans_eq (by simp only [activePoissonAtomEnvelope, activeWindowMeanEq])

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The reference atom envelope controls all actual fields uniformly at every
sufficiently large real scale. -/
theorem coloredFieldAtomsEventually (w : ℕ → ℕ) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) (η : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      ∀ good : Fin (modulus w Y) → Prop, ∀ b : Fin g,
      ∀ a i c, (coloredField w C Csmall hC hg η Y K good b).referenceHitMass a i c ≤
        activePoissonAtomEnvelope w C Y := by
  filter_upwards [(activeWindowTendsto hdiv).eventually_ge_atTop (2 * (C : ℝ))]
    with Y hμ K good b a i c
  exact coloredFieldAtomsAtScale w C Csmall hC hCpos hg η Y hμ K good b a i c

end LambertDigits.Additive.Active
