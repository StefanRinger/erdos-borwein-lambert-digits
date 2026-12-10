import LambertDigits.Partial.CAPCircle
import LambertDigits.Partial.ModelConsequences
import LambertDigits.Partial.HalfActiveHighFrequency
import LambertDigits.Distribution.HalfCases

/-! Closed natural half-density laws.
The literal original half mismatch supplies the proved common CAP input.
One absolute constant precedes all arithmetic data, the fixed cutoff,
and every radix exponent. No original U-pair upper claim is made here. -/

noncomputable section
open Filter LambertDigits.Correlation.Interface
open scoped Topology
namespace LambertDigits.Distribution

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the actual uniform
high-frequency input at activity one half, with the original mismatch
and one absolute constant preceding all data and the fixed cutoff.
-/
theorem partialActiveHalfHighFrequency :
    ∃ C_AS : ℝ, 0 < C_AS ∧
      ∀ {c t : ℕ}, ∀ d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t,
        d.factors.κ₀ = (1 / 2 : ℝ) →
        ∀ A' : ℝ, 1 ≤ A' →
        (∀ᶠ X : ℝ in atTop,
          C_AS * Real.log (lam X) ≤ halfMismatch d.factors.P₀ A' X) →
        LambertDigits.Partial.UniformHighFrequencyInput d.activeProxyHighSum :=
  LambertDigits.Partial.halfUniformHighFrequencyInput LambertDigits.Correlation.Construction.distanceCriterion
    (halfPrimeDistance (1 / 2) (by norm_num))

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the original natural
circle law, both natural word laws, and nonnormality at activity one half. The same
absolute mismatch constant works for every arithmetic datum and every
radix exponent, and the original active prime set is retained.
-/
theorem partialActiveHalfLaws :
    ∃ C_AS : ℝ, 0 < C_AS ∧
      ∀ {c t : ℕ}, ∀ d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t,
        d.factors.κ₀ = (1 / 2 : ℝ) →
        ∀ A' : ℝ, 1 ≤ A' →
        (∀ᶠ X : ℝ in atTop,
          C_AS * Real.log (lam X) ≤ halfMismatch d.factors.P₀ A' X) →
        ∀ r : ℕ, 1 ≤ r →
          d.allScaleLaw r ∧ d.naturalWordLaw r ∧ d.unrestrictedNaturalWordLaw r ∧
          ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
            (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) := by
  obtain ⟨C_AS, hC, hsource⟩ := partialActiveHalfHighFrequency
  refine ⟨C_AS, hC, ?_⟩
  intro c t d hhalf A' hA' hdist r hr
  have hhigh := hsource d hhalf A' hA' hdist
  have hcircle := LambertDigits.Partial.partialAllScaleLawOfHighInput d hhigh r hr
  have hwords := LambertDigits.Partial.partialNaturalWordLawsOfHighInput d hhigh r hr
  exact ⟨hcircle, hwords.1, hwords.2,
    LambertDigits.Partial.notNormalOfAllScaleLaw d hr hcircle⟩

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.partialActiveHalfHighFrequency
#print axioms LambertDigits.Distribution.partialActiveHalfLaws
