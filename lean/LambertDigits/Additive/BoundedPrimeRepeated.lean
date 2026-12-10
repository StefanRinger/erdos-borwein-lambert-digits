import LambertDigits.Additive.BoundedPrimeVoids
import LambertDigits.Additive.BoundedPrimeSources

/-! # Closed repeated-source consequence for bounded prime values -/
noncomputable section
open Filter Finset Real LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
original sources sharing their image with a smaller positive source
have the stated explicit lower natural density, without correlation. -/
theorem boundedPrimeRepeatedSources {w : ℕ → ℕ} (hw : additive w) (C : ℕ)
    (hCpos : 1 ≤ C) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w)) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (phaseVoidConstant w (activePrimeGcd w C)-ε)*X ≤
        (repeatedSources w X : ℝ) :=
  repeatedSourcesLowerFromVoids hw C hC _ (boundedPrimeVoidBounds hw C hCpos hC hdiv).2.2.1

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), both
nonvalues and repeated sources have lower natural density at least e^{-1}. -/
theorem boundedPrimeUniversalLowerBounds {w : ℕ → ℕ} (hw : additive w) (C : ℕ)
    (hCpos : 1 ≤ C) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w)) :
    globalLowerBound w (Real.exp (-1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (Real.exp (-1)-ε)*X ≤ (repeatedSources w X : ℝ)) := by
  have hv := boundedPrimeVoidBounds hw C hCpos hC hdiv
  constructor
  · intro ε hε
    obtain ⟨X₀,hX₀,h⟩ := hv.2.2.1 ε hε
    refine ⟨X₀,hX₀,fun X hX => ?_⟩
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hv.2.2.2 ε)
      (by linarith)).trans (h X hX)
  · intro ε hε
    obtain ⟨X₀,hX₀,h⟩ := boundedPrimeRepeatedSources hw C hCpos hC hdiv ε hε
    refine ⟨X₀,hX₀,fun X hX => ?_⟩
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hv.2.2.2 ε)
      (by linarith)).trans (h X hX)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
explicit constant also bounds the literal liminf definition of lower
natural density of the complement of the positive source image. -/
theorem boundedPrimeLowerNaturalDensity {w : ℕ → ℕ} (hw : additive w) (C : ℕ)
    (hCpos : 1 ≤ C) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w)) :
    phaseVoidConstant w (activePrimeGcd w C) ≤
      LambertDigits.Arithmetic.Model.lowerNaturalDensity (LambertDigits.Arithmetic.Model.positiveImage (shift w))ᶜ :=
  lowerDensity_of_global w _ (boundedPrimeVoidBounds hw C hCpos hC hdiv).2.2.1

end LambertDigits.Additive
#print axioms LambertDigits.Additive.boundedPrimeRepeatedSources
#print axioms LambertDigits.Additive.boundedPrimeUniversalLowerBounds
