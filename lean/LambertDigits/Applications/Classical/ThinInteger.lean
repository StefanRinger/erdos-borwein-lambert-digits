import LambertDigits.Foundations.Canonical.Pisot_Geometry.Endpoints
import LambertDigits.Applications.Classical.Definitions

/-! # Corollary for integer bases

The thin full divisor sum preserves normality in every integer base at
least two. The integer torus equivalence completes the proof without the
noninteger theorem of Bertrand--Mathis.

The series identity for `f + fullDivisorSum c` uses the already proved
convergence of both series. Additivity is assumed only for `f`, not for
the perturbed coefficient sequence. The coefficient `c 1` is included
in `fullDivisorSum`.
-/

noncomputable section
open scoped BigOperators Topology Classical

namespace LambertDigits.Applications.Classical

/-- Integer-base thin stability, with no noninteger normality hypothesis. -/
theorem betaNormal_add_fullDivisorSum_integer_iff
    (B : ℕ) (hB : 2 ≤ B) (c : ℕ → ℤ) (hc : IsThin c) (t : ℝ) :
    LambertDigits.Pisot.Geometry.IsBetaNormal (B : ℝ)
        (t + LambertDigits.Pisot.Geometry.betaSeries (B : ℝ) (LambertDigits.Pisot.Geometry.fullDivisorSum c)) ↔
      LambertDigits.Pisot.Geometry.IsBetaNormal (B : ℝ) t := by
  rw [← LambertDigits.Pisot.Geometry.haarGeneric_torusPowerOrbit_natCast_iff B hB
      (t + LambertDigits.Pisot.Geometry.betaSeries (B : ℝ) (LambertDigits.Pisot.Geometry.fullDivisorSum c)),
    ← LambertDigits.Pisot.Geometry.haarGeneric_torusPowerOrbit_natCast_iff B hB t]
  exact LambertDigits.Pisot.Geometry.haarGeneric_torusPowerOrbit_add_iff
    (LambertDigits.Pisot.Geometry.isPisot_natCast B hB)
    (LambertDigits.Pisot.Geometry.meanPeriodicApproximation_fullDivisorSum
      (LambertDigits.Pisot.Geometry.isPisot_natCast B hB) hc)

/-- The same stability statement in the existing integer digit-normality API. -/
theorem isNormal_add_fullDivisorSum_integer_iff
    (B : ℕ) (hB : 2 ≤ B) (c : ℕ → ℤ) (hc : IsThin c) (t : ℝ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
        (t + LambertDigits.Pisot.Geometry.betaSeries (B : ℝ) (LambertDigits.Pisot.Geometry.fullDivisorSum c)) ↔
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B t := by
  rw [← LambertDigits.Pisot.Geometry.isBetaNormal_natCast_iff B hB
      (t + LambertDigits.Pisot.Geometry.betaSeries (B : ℝ) (LambertDigits.Pisot.Geometry.fullDivisorSum c)),
    ← LambertDigits.Pisot.Geometry.isBetaNormal_natCast_iff B hB t]
  exact betaNormal_add_fullDivisorSum_integer_iff B hB c hc t

/-- Integer normality gives the literal exclusion from the field ℚ(B). -/
theorem betaNormal_integer_not_mem_adjoin (B : ℕ) (hB : 2 ≤ B) (t : ℝ)
    (ht : LambertDigits.Pisot.Geometry.IsBetaNormal (B : ℝ) t) :
    t ∉ IntermediateField.adjoin ℚ ({(B : ℝ)} : Set ℝ) := by
  exact LambertDigits.Pisot.Geometry.not_mem_adjoin_of_powerOrbit_haar
    (LambertDigits.Pisot.Geometry.isPisot_natCast B hB)
    ((LambertDigits.Pisot.Geometry.haarGeneric_torusPowerOrbit_natCast_iff B hB t).mpr ht)

/-- The corresponding exclusion from the generated ℚ-algebra. -/
theorem betaNormal_integer_not_mem_algebra_adjoin (B : ℕ) (hB : 2 ≤ B) (t : ℝ)
    (ht : LambertDigits.Pisot.Geometry.IsBetaNormal (B : ℝ) t) :
    t ∉ Algebra.adjoin ℚ ({(B : ℝ)} : Set ℝ) := by
  intro hmem
  apply betaNormal_integer_not_mem_adjoin B hB t ht
  have hle : Algebra.adjoin ℚ ({(B : ℝ)} : Set ℝ) ≤
      (IntermediateField.adjoin ℚ ({(B : ℝ)} : Set ℝ)).toSubalgebra :=
    Algebra.adjoin_le (IntermediateField.subset_adjoin ℚ _)
  exact hle hmem

/-- Corollary, general additive function and arbitrary thin full
divisor perturbation, in every integer base at least two.
-/
theorem corollary_9_6_integer (B : ℕ) (hB : 2 ≤ B) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n →
      f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (c : ℕ → ℤ) (hc : IsThin c) :
    LambertDigits.Pisot.Geometry.IsBetaNormal (B : ℝ)
        (LambertDigits.Pisot.Geometry.betaSeries (B : ℝ)
          (fun n => f n + LambertDigits.Pisot.Geometry.fullDivisorSum c n)) ↔
      LambertDigits.Pisot.Geometry.ActivePrimeDivergence f := by
  have hβ : 1 < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  rw [LambertDigits.Pisot.Geometry.betaSeries_add
      (LambertDigits.Pisot.Geometry.hasSum_betaSeries_of_additive_growth hβ hf hgrowth).summable
      (LambertDigits.Pisot.Geometry.hasSum_betaSeries_fullDivisorSum hβ hc).summable,
    betaNormal_add_fullDivisorSum_integer_iff B hB c hc
      (LambertDigits.Pisot.Geometry.betaSeries (B : ℝ) f)]
  exact LambertDigits.Pisot.Geometry.theorem_E_ii_integer B hB f hf hgrowth

/-- Corollary with the ordinary digit-normality predicate.
-/
theorem corollary_9_6_integer_isNormal_iff (B : ℕ) (hB : 2 ≤ B) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n →
      f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (c : ℕ → ℤ) (hc : IsThin c) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
        (LambertDigits.Pisot.Geometry.betaSeries (B : ℝ)
          (fun n => f n + LambertDigits.Pisot.Geometry.fullDivisorSum c n)) ↔
      LambertDigits.Pisot.Geometry.ActivePrimeDivergence f := by
  rw [← LambertDigits.Pisot.Geometry.isBetaNormal_natCast_iff B hB]
  exact corollary_9_6_integer B hB f hf hgrowth c hc

/-- The normal perturbed series lies outside ℚ(B), as asserted in 9.6. -/
theorem corollary_9_6_integer_not_mem_adjoin (B : ℕ) (hB : 2 ≤ B) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n →
      f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (c : ℕ → ℤ) (hc : IsThin c) (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    LambertDigits.Pisot.Geometry.betaSeries (B : ℝ) (fun n => f n + LambertDigits.Pisot.Geometry.fullDivisorSum c n) ∉
      IntermediateField.adjoin ℚ ({(B : ℝ)} : Set ℝ) :=
  betaNormal_integer_not_mem_adjoin B hB _
    ((corollary_9_6_integer B hB f hf hgrowth c hc).mpr hdiv)

/-- The generated-algebra form of the same exclusion. -/
theorem corollary_9_6_integer_not_mem_algebra_adjoin
    (B : ℕ) (hB : 2 ≤ B) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n →
      f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (c : ℕ → ℤ) (hc : IsThin c) (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    LambertDigits.Pisot.Geometry.betaSeries (B : ℝ) (fun n => f n + LambertDigits.Pisot.Geometry.fullDivisorSum c n) ∉
      Algebra.adjoin ℚ ({(B : ℝ)} : Set ℝ) :=
  betaNormal_integer_not_mem_algebra_adjoin B hB _
    ((corollary_9_6_integer B hB f hf hgrowth c hc).mpr hdiv)

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.betaNormal_add_fullDivisorSum_integer_iff
#print axioms LambertDigits.Applications.Classical.isNormal_add_fullDivisorSum_integer_iff
#print axioms LambertDigits.Applications.Classical.betaNormal_integer_not_mem_adjoin
#print axioms LambertDigits.Applications.Classical.betaNormal_integer_not_mem_algebra_adjoin
#print axioms LambertDigits.Applications.Classical.corollary_9_6_integer
#print axioms LambertDigits.Applications.Classical.corollary_9_6_integer_isNormal_iff
#print axioms LambertDigits.Applications.Classical.corollary_9_6_integer_not_mem_adjoin
#print axioms LambertDigits.Applications.Classical.corollary_9_6_integer_not_mem_algebra_adjoin
