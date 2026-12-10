import LambertDigits.VocabularyCore

/-! # Multiplicative normality and resonant blocks

English statements for the paper.
-/

noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology symmDiff
namespace LambertDigits

/-- Theorem 5.1 (thm:I). An extended multiplicative coefficient series is normal in every multiplicatively independent integer base. -/
theorem multiplicative_series_normal_of_independent :
    ∀ {a B : ℕ} (hB : 2 ≤ B) {g : ℕ → ℤ} (hg : isExtendedMultiplicative a g)
        (hind : isMultiplicativelyIndependent a B),
    isNormal B (integerSeries B g) := by
  exact @LambertDigits.Normality.Divergence.theoremI_complete

/-- Theorem 6.2 (thm:zero). Resonant signed series have exponentially frequent near-integer blocks on every real scale and are nonnormal below the support threshold, in particular in every base at least three. -/
theorem resonant_zero_blocks :
    (∀ {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
        {g : ℕ → ℤ} (hg : isExtendedMultiplicative (c ^ r) g) {ε : ℝ} (hε : 0 < ε),
    ∃ Lε : ℕ, ∀ L : ℕ, Lε ≤ L →
      Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
        realLowerDyadicFrequency (nearIntegerZeroBlock (c ^ t) (integerSeries (c ^ t) g) L) ∧
      ((∀ n : ℕ, 0 < n → 0 ≤ g n) →
        Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
          realLowerDyadicFrequency (oneSidedZeroBlock (c ^ t) (integerSeries (c ^ t) g) L))) ∧
    (∀ {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
        {g : ℕ → ℤ} (hg : isExtendedMultiplicative (c ^ r) g)
        (hδ : supportDensity g < Real.log (c ^ t : ℕ)),
    ¬isNormal (c ^ t) (integerSeries (c ^ t) g)) ∧
    (∀ {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
        (hB : 3 ≤ c ^ t) {g : ℕ → ℤ} (hg : isExtendedMultiplicative (c ^ r) g),
    ¬isNormal (c ^ t) (integerSeries (c ^ t) g)) := by
  exact ⟨@LambertDigits.Normality.Divergence.theoremZero,
    @LambertDigits.Normality.Divergence.notNormalOfSupport,
    @LambertDigits.Normality.Divergence.notNormalOfBaseThree⟩

/-- Corollary 6.3 (cor:dichotomy). For bases at least three, an extended multiplicative coefficient series is normal exactly when its coefficient parameter and base are multiplicatively independent. -/
theorem multiplicative_series_normal_iff_independent :
    ∀ {a B : ℕ} (ha : 2 ≤ a) (hB : 3 ≤ B)
        {g : ℕ → ℤ} (hg : isExtendedMultiplicative a g),
    isNormal B (integerSeries B g) ↔
      isMultiplicativelyIndependent a B := by
  exact @LambertDigits.Normality.Divergence.theoremDichotomy

end LambertDigits
