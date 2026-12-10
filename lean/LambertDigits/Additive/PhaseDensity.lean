import LambertDigits.Additive.ResidueDensities

/-! # The finite phase intensity converges to the literal source-image density

The cutoff is fixed before the arithmetic scale tends to infinity.  The
remaining error is exactly the already proved prime-power and thin-prime
error; only afterwards are the cutoffs allowed to grow.
-/

noncomputable section
open Filter Finset LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual finite
periodic source-image phase density before either cutoff is removed. -/
def periodicPhaseDensity (w : ℕ → ℕ) (g P k b : ℕ) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity
    (fun n => periodicShiftResidue w g P k n = b) (LambertDigits.Binary.typeModulus g P k)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), fixed-cutoff
phase densities differ from the literal density by the two actual source errors. -/
theorem periodicPhaseDensityError {w : ℕ → ℕ} (hw : additive w)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    (P k b : ℕ) :
    |periodicPhaseDensity w g P k b - shiftResidueDensity w g b| ≤
      LambertDigits.Binary.badTypeError P k + primeResidueErrorTail w g P := by
  have hactual := shiftResidueProportionTendsto hw hg hs b
  have hperiodic := periodicShiftResidueDensity w hg P k b
  have hlim := (hperiodic.sub hactual).abs
  apply le_of_tendsto hlim
  exact Eventually.of_forall fun N => by
    simpa only [abs_sub_comm] using shiftResidueApproximationError hw g P k b N hs

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every genuine
finite periodic phase mass lies in the probability interval. -/
theorem periodicPhaseDensityBounds (w : ℕ → ℕ) {g : ℕ} (hg : 0 < g)
    (P k b : ℕ) :
    0 ≤ periodicPhaseDensity w g P k b ∧ periodicPhaseDensity w g P k b ≤ 1 := by
  have h := periodicShiftResidueDensity w hg P k b
  exact ⟨ge_of_tendsto h (Eventually.of_forall fun N =>
    (predicateProportionBounds _ N).1),
    le_of_tendsto h (Eventually.of_forall fun N =>
      (predicateProportionBounds _ N).2)⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the normalized
phase-cell intensity has precisely the factor g, with no phase-wise uniformity
assumed at an individual cell. -/
theorem periodicPhaseIntensityError {w : ℕ → ℕ} (hw : additive w)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    (P k b : ℕ) :
    |(g : ℝ) * periodicPhaseDensity w g P k b -
        (g : ℝ) * shiftResidueDensity w g b| ≤
      (g : ℝ) * (LambertDigits.Binary.badTypeError P k + primeResidueErrorTail w g P) := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg g)]
  exact mul_le_mul_of_nonneg_left (periodicPhaseDensityError hw hg hs P k b)
    (Nat.cast_nonneg g)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the periodic
phase densities approach the actual natural density as the fixed cuts are removed. -/
theorem periodicPhaseDensityTendsto {w : ℕ → ℕ} (hw : additive w)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g)) (b : ℕ) :
    Tendsto (fun P : ℕ => periodicPhaseDensity w g P (2 * P) b)
      atTop (𝓝 (shiftResidueDensity w g b)) := by
  have herror : Tendsto (fun P : ℕ =>
      LambertDigits.Binary.badTypeError P (2 * P) + primeResidueErrorTail w g P) atTop (𝓝 0) := by
    simpa only [add_zero] using
      LambertDigits.Binary.badTypeError_diagonal_tendsto_zero.add (primeResidueErrorTailTendsto w g)
  have habs : Tendsto (fun P : ℕ =>
      |periodicPhaseDensity w g P (2 * P) b - shiftResidueDensity w g b|)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _)
      (fun P => periodicPhaseDensityError hw hg hs P (2 * P) b) herror
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the true
limiting intensity is g times the original source-image residue density. -/
theorem periodicPhaseIntensityTendsto {w : ℕ → ℕ} (hw : additive w)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g)) (b : ℕ) :
    Tendsto (fun P : ℕ => (g : ℝ) * periodicPhaseDensity w g P (2 * P) b)
      atTop (𝓝 ((g : ℝ) * shiftResidueDensity w g b)) :=
  (periodicPhaseDensityTendsto hw hg hs b).const_mul (g : ℝ)

end LambertDigits.Additive

#print axioms LambertDigits.Additive.periodicPhaseDensityError
#print axioms LambertDigits.Additive.periodicPhaseDensityBounds
#print axioms LambertDigits.Additive.periodicPhaseIntensityError
#print axioms LambertDigits.Additive.periodicPhaseDensityTendsto
#print axioms LambertDigits.Additive.periodicPhaseIntensityTendsto
