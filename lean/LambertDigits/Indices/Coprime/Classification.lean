import LambertDigits.Indices.Coprime.ThinNonprimes
import LambertDigits.Applications.Classical.ThinPrimeSets
import LambertDigits.Thin.Composition

/-! # Lambert classification from a thin nonprime part

Only the existing integer-base prime-set criterion and the closed thin
irrationality chain are imported. No two-point estimate is used.
-/

noncomputable section
open scoped Classical BigOperators symmDiff

namespace LambertDigits.Indices.Coprime

/-- The actual Lambert sum over all positive members of the index set. -/
def indexLambertValue (B : ℕ) (A : Set ℕ) : ℝ :=
  ∑' n : ℕ+, if (n : ℕ) ∈ A then 1 / ((B : ℝ) ^ (n : ℕ) - 1) else 0

/-- The positive-index value agrees with the existing full indicator
series; its extra natural index zero contributes zero. -/
theorem indexLambertValue_eq (B : ℕ) (A : Set ℕ) :
    indexLambertValue B A = LambertDigits.Applications.Classical.lambertSeries B (LambertDigits.Applications.Classical.setCoefficients A) := by
  have h := tsum_pnat_eq_tsum_of_eq_zero
    (f := fun n : ℕ => (LambertDigits.Applications.Classical.setCoefficients A n : ℝ) / ((B : ℝ) ^ n - 1))
    (by simp)
  simpa [indexLambertValue, LambertDigits.Applications.Classical.lambertSeries, LambertDigits.Applications.Classical.setCoefficients,
    apply_ite, ite_div] using h

/-- `rem:erdos257`, the criterion before the multiplicity
specialization: a thin nonprime part gives normality exactly when the
prime reciprocal sum diverges, and every infinite such set is irrational.
-/
theorem thin_nonprime_classification (B : ℕ) (hB : 2 ≤ B) (A : Set ℕ)
    (hA : A.Infinite)
    (hthin : Summable (fun n : ℕ => if n ∈ A ∧ ¬ n.Prime then (1 : ℝ) / n else 0)) :
    Irrational (indexLambertValue B A) ∧
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (indexLambertValue B A) ↔
        ¬ Summable (fun p : ℕ => if p ∈ A ∧ p.Prime then (1 : ℝ) / p else 0)) := by
  let P : Set ℕ := {p | p ∈ A ∧ p.Prime}
  have hP : ∀ p ∈ P, p.Prime := fun p hp => hp.2
  have hdiff : Summable (fun n : ℕ => if n ∈ A ∆ P then (1 : ℝ) / n else 0) := by
    convert hthin using 1
    funext n
    simp only [Set.mem_symmDiff, P, Set.mem_setOf_eq]
    by_cases hA : n ∈ A <;> by_cases hp : n.Prime <;> simp [hA, hp]
  rw [indexLambertValue_eq]
  have hnormal := LambertDigits.Applications.Classical.corollary_9_6_primeSets_integer_isNormal_iff
    B hB A P hP hdiff
  constructor
  · by_cases hs : Summable (fun p : ℕ => if p ∈ A ∧ p.Prime then (1 : ℝ) / p else 0)
    · have hsum : Summable (fun n : ℕ => if n ∈ A then (1 : ℝ) / n else 0) := by
        convert hs.add hthin using 1
        funext n
        by_cases ha : n ∈ A <;> by_cases hp : n.Prime <;> simp [ha, hp]
      have hc : LambertDigits.Applications.Classical.IsThin (LambertDigits.Applications.Classical.setCoefficients A) := by
        simpa [LambertDigits.Applications.Classical.IsThin, LambertDigits.Applications.Classical.setCoefficients, apply_ite, ite_div] using hsum
      have hinf : Set.Infinite {n : ℕ | LambertDigits.Applications.Classical.setCoefficients A n ≠ 0} := by
        simpa [LambertDigits.Applications.Classical.setCoefficients] using hA
      exact LambertDigits.Thin.prop_9_7_ii hB _ hc hinf
    · have hn := LambertDigits.Applications.Classical.corollary_9_6_primeSets_integer_not_mem_adjoin
        B hB A P hP hdiff (by simpa [LambertDigits.Applications.Classical.ReciprocalDivergence, P] using hs)
      rintro ⟨q, hq⟩
      apply hn
      rw [← hq]
      exact IntermediateField.algebraMap_mem _ q
  · simpa [LambertDigits.Applications.Classical.ReciprocalDivergence, P] using hnormal

end LambertDigits.Indices.Coprime
