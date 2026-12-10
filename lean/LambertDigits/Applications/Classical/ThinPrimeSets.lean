import LambertDigits.Applications.Classical.ThinInteger
import LambertDigits.Applications.Classical.ThinSeriesAdapter

/-! # Corollary for sets close to a prime set

If `A ∆ P` has a convergent reciprocal sum and `P` consists of primes,
the full Lambert series of `A` is normal in every integer base exactly
when the reciprocal sum over `P` diverges. The proof uses the existing
additive counter `littleOmegaOn P`, its proved prime-power bound, and
stability of normality under thin perturbations.
-/

noncomputable section
open scoped BigOperators Topology Classical symmDiff

namespace LambertDigits.Applications.Classical

/-- Corollary, prime-set specialization in every integer base, without extra inputs.
-/
theorem corollary_9_6_primeSets_integer
    (B : ℕ) (hB : 2 ≤ B) (A P : Set ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (hthin : Summable (fun a : ℕ => if a ∈ A ∆ P then (1 : ℝ) / a else 0)) :
    LambertDigits.Pisot.Geometry.IsBetaNormal (B : ℝ) (lambertSeries B (setCoefficients A)) ↔
      ReciprocalDivergence P := by
  let c : ℕ → ℤ := fun a => setCoefficients A a - setCoefficients P a
  have hc : IsThin c := (isThin_setCoefficients_sub_iff A P).mpr hthin
  rw [lambertSeries_set_eq_add_difference hB A P]
  change LambertDigits.Pisot.Geometry.IsBetaNormal (B : ℝ)
      (lambertSeries B (setCoefficients P) + lambertSeries B c) ↔
    ReciprocalDivergence P
  rw [lambertSeries_eq_betaSeries_fullDivisorSum hB hc,
    betaNormal_add_fullDivisorSum_integer_iff B hB c hc,
    lambertSeries_primeSet_eq_betaSeries hB P hP]
  exact (LambertDigits.Pisot.Geometry.theorem_E_ii_integer B hB (LambertDigits.Averages.littleOmegaOn P)
    (LambertDigits.Averages.littleOmegaOn_isArithmeticAdditive P)
    ⟨1, LambertDigits.Averages.littleOmegaOn_primePowerBound P⟩).trans
      (activePrimeDivergence_littleOmegaOn_iff P hP)

/-- The same exact set classification in the existing ordinary digit-normality predicate. -/
theorem corollary_9_6_primeSets_integer_isNormal_iff
    (B : ℕ) (hB : 2 ≤ B) (A P : Set ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (hthin : Summable (fun a : ℕ => if a ∈ A ∆ P then (1 : ℝ) / a else 0)) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (lambertSeries B (setCoefficients A)) ↔
      ReciprocalDivergence P := by
  rw [← LambertDigits.Pisot.Geometry.isBetaNormal_natCast_iff B hB]
  exact corollary_9_6_primeSets_integer B hB A P hP hthin

/-- In the divergent case the literal Lambert value lies outside ℚ(B). -/
theorem corollary_9_6_primeSets_integer_not_mem_adjoin
    (B : ℕ) (hB : 2 ≤ B) (A P : Set ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (hthin : Summable (fun a : ℕ => if a ∈ A ∆ P then (1 : ℝ) / a else 0))
    (hdiv : ReciprocalDivergence P) :
    lambertSeries B (setCoefficients A) ∉
      IntermediateField.adjoin ℚ ({(B : ℝ)} : Set ℝ) :=
  betaNormal_integer_not_mem_adjoin B hB _
    ((corollary_9_6_primeSets_integer B hB A P hP hthin).mpr hdiv)

/-- The generated-algebra exclusion follows with the same literal value and hypotheses. -/
theorem corollary_9_6_primeSets_integer_not_mem_algebra_adjoin
    (B : ℕ) (hB : 2 ≤ B) (A P : Set ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (hthin : Summable (fun a : ℕ => if a ∈ A ∆ P then (1 : ℝ) / a else 0))
    (hdiv : ReciprocalDivergence P) :
    lambertSeries B (setCoefficients A) ∉
      Algebra.adjoin ℚ ({(B : ℝ)} : Set ℝ) :=
  betaNormal_integer_not_mem_algebra_adjoin B hB _
    ((corollary_9_6_primeSets_integer B hB A P hP hthin).mpr hdiv)

end LambertDigits.Applications.Classical

#check @LambertDigits.Applications.Classical.corollary_9_6_primeSets_integer
#print axioms LambertDigits.Applications.Classical.corollary_9_6_primeSets_integer
#check @LambertDigits.Applications.Classical.corollary_9_6_primeSets_integer_isNormal_iff
#print axioms LambertDigits.Applications.Classical.corollary_9_6_primeSets_integer_isNormal_iff
#print axioms LambertDigits.Applications.Classical.corollary_9_6_primeSets_integer_not_mem_adjoin
#print axioms LambertDigits.Applications.Classical.corollary_9_6_primeSets_integer_not_mem_algebra_adjoin
