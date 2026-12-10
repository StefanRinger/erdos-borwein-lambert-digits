import LambertDigits.Applications.Natural.GaloisDegreeOneLaws
import LambertDigits.Normality.Divergence.Dichotomy
import LambertDigits.Normality.Divergence.PisotEndpoints
import LambertDigits.Applications.Classical.IdealsSeries
import LambertDigits.Applications.Classical.IdealsMertens

/-!
# Galois Lambert classification outside the higher binary resonance

The omitted branch is exactly B = 2 and [K:Q] + 1 = 2^s with s ≥ 2.
It belongs to the partially active resonance case. Degree one is retained.
The nonintegral Pisot assertion has no degree exclusion.
-/

noncomputable section
open scoped NumberField
universe u

namespace LambertDigits.Applications.Natural
open LambertDigits.Applications.Classical

/-- Paper: cor:galois (Corollary 9.13), the actual ideal-divisor
coefficients belong to the divergence class with a = [K:Q] + 1.
-/
theorem galoisCoefficientsInDivergenceClass
    (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K] :
    LambertDigits.Normality.Divergence.IsMStarDiv (Module.finrank ℚ K + 1) (idealDivisorCoefficients K) :=
  LambertDigits.Normality.Divergence.isMStarDiv_of_isMStar
    (idealDivisorCoefficients_isMStar K (idealCompletelySplitPrimes_activeMertens K))

/-- Paper: cor:galois (Corollary 9.13), all integer bases except the
explicitly excluded higher binary resonance, assigned to.
-/
theorem galoisIntegerClassificationExceptHigherBinaryResonance
    (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]
    (B : ℕ) (hB : 2 ≤ B)
    (hExcluded : ¬ (B = 2 ∧ ∃ s : ℕ, 2 ≤ s ∧ Module.finrank ℚ K + 1 = 2 ^ s)) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (idealLambertValue K (B : ℝ)) ↔
      LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent
        (Module.finrank ℚ K + 1) B := by
  have ha : 2 ≤ Module.finrank ℚ K + 1 := by
    have hd := Module.finrank_pos (R := ℚ) (M := K)
    omega
  have hg := galoisCoefficientsInDivergenceClass K
  by_cases htwo : B = 2
  · subst B
    constructor
    · intro hn p q hp hq heq
      have hdiv : Module.finrank ℚ K + 1 ∣ 2 ^ q := by
        rw [← heq]
        exact dvd_pow_self _ hp.ne'
      obtain ⟨s, _hsq, hdegree⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
      have hs : 1 ≤ s := by
        by_cases hs0 : s = 0
        · simp only [hs0, pow_zero] at hdegree
          omega
        · omega
      by_cases hsone : s = 1
      · have hdegreeOne : Module.finrank ℚ K = 1 := by
          simp only [hsone, pow_one] at hdegree
          omega
        exact galoisDegreeOneNotNormal hAS hdegreeOne hn
      · exact hExcluded ⟨rfl, ⟨s, by omega, hdegree⟩⟩
    · intro hind
      rw [idealLambertValue_eq_seriesValue K (by decide : 2 ≤ (2 : ℕ))]
      exact LambertDigits.Normality.Divergence.theoremI_complete (by decide) hg hind
  · rw [idealLambertValue_eq_seriesValue K hB]
    exact LambertDigits.Normality.Divergence.theoremDichotomy ha (by omega) hg

/-- Paper: cor:galois (Corollary 9.13), the full greedy expansion is
Parry generic in every nonintegral Pisot base, for every Galois degree.
-/
theorem galoisPisotNormal
    (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hnotint : ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (idealLambertValue K β) := by
  rw [idealLambertValue_eq_betaSeries K hβ.1]
  exact LambertDigits.Normality.Divergence.pisotMStarNormal β hβ
    (LambertDigits.Pisot.Geometry.two_le_pisotDegree_of_not_integer hβ hnotint)
    (Module.finrank ℚ K + 1) (idealDivisorCoefficients K)
    (galoisCoefficientsInDivergenceClass K)

/-- Paper: cor:galois (Corollary 9.13), complete requested scope with
the higher binary resonance explicitly excluded from the integer clause.
-/
theorem galoisClassificationExceptHigherBinaryResonance
    (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K] :
    (∀ B : ℕ, 2 ≤ B →
      ¬ (B = 2 ∧ ∃ s : ℕ, 2 ≤ s ∧ Module.finrank ℚ K + 1 = 2 ^ s) →
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (idealLambertValue K (B : ℝ)) ↔
        LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent
          (Module.finrank ℚ K + 1) B)) ∧
    (∀ β : ℝ, LambertDigits.Pisot.Geometry.IsPisot β → ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β →
      LambertDigits.Pisot.Geometry.IsBetaNormal β (idealLambertValue K β)) :=
  ⟨galoisIntegerClassificationExceptHigherBinaryResonance hAS K,
    galoisPisotNormal K⟩

end LambertDigits.Applications.Natural
