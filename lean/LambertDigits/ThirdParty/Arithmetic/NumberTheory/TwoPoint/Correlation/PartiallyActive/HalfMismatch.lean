/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfDefinitions
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ActiveWindows
import Mathlib.Data.Set.Finite.Lemmas

noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology
namespace LambertDigits.Correlation.Construction
open LambertDigits.Correlation.Interface

/-- Paper: eq:half-mismatch (Equation E.8), every mismatch cost is nonnegative. -/
theorem halfMismatchSum_nonneg (P₀ : Set ℕ) (A X : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : 0 ≤ halfMismatchSum P₀ A X χ := by
  exact Finset.sum_nonneg fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p)

/-- Paper: eq:half-mismatch (Equation E.8), the principal character belongs to the family. -/
theorem halfMismatchCandidates_nonempty (P₀ : Set ℕ) (A X : ℝ)
    (hQ : 1 ≤ Real.log X ^ (1 / 125 : ℝ)) :
    (halfMismatchCandidates P₀ A X).Nonempty := by
  refine ⟨halfMismatchSum P₀ A X (1 : DirichletCharacter ℂ 1),
    1, by norm_num, by simpa using hQ, 1, ?_, rfl⟩
  exact MulChar.isQuadratic_iff_sq_eq_one.mpr (by simp)

/-- Paper: eq:half-mismatch (Equation E.8), a common lower bound for all real twists. -/
theorem halfMismatchCandidates_bddBelow (P₀ : Set ℕ) (A X : ℝ) :
    BddBelow (halfMismatchCandidates P₀ A X) := by
  refine ⟨0, ?_⟩
  rintro r ⟨q, hq, hqQ, χ, hχ, rfl⟩
  exact halfMismatchSum_nonneg P₀ A X χ

/-- Paper: eq:half-mismatch (Equation E.8), only finitely many moduli and characters occur. -/
theorem halfMismatchCandidates_finite (P₀ : Set ℕ) (A X : ℝ) :
    (halfMismatchCandidates P₀ A X).Finite := by
  let Q : ℕ := ⌊Real.log X ^ (1 / 125 : ℝ)⌋₊
  let F : (Σ q : Fin (Q + 1), DirichletCharacter ℂ q.val) → ℝ :=
    fun v => halfMismatchSum P₀ A X v.2
  apply (Set.finite_range F).subset
  rintro r ⟨q, hq, hqQ, χ, hχ, rfl⟩
  have hq0 : q ≠ 0 := by omega
  have hqfloor : q ≤ Q := (Nat.le_floor_iff' hq0).mpr hqQ
  exact ⟨⟨⟨q, Nat.lt_succ_of_le hqfloor⟩, χ⟩, rfl⟩

/-- Paper: eq:half-mismatch (Equation E.8), the infimum is the displayed attained minimum. -/
theorem halfMismatch_attained (P₀ : Set ℕ) (A X : ℝ)
    (hQ : 1 ≤ Real.log X ^ (1 / 125 : ℝ)) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log X ^ (1 / 125 : ℝ) ∧
      ∃ χ : DirichletCharacter ℂ q, χ.IsQuadratic ∧
        halfMismatchSum P₀ A X χ = halfMismatch P₀ A X := by
  obtain ⟨r, hr, hleast⟩ := Set.exists_min_image
    (halfMismatchCandidates P₀ A X) id (halfMismatchCandidates_finite P₀ A X)
    (halfMismatchCandidates_nonempty P₀ A X hQ)
  have heq : halfMismatch P₀ A X = r :=
    (show IsLeast (halfMismatchCandidates P₀ A X) r from ⟨hr, hleast⟩).csInf_eq
  rw [heq]
  exact hr

/-- Paper: eq:half-mismatch (Equation E.8), nonnegativity of the actual minimum. -/
theorem halfMismatch_nonneg (P₀ : Set ℕ) (A X : ℝ)
    (hQ : 1 ≤ Real.log X ^ (1 / 125 : ℝ)) : 0 ≤ halfMismatch P₀ A X := by
  apply le_csInf (halfMismatchCandidates_nonempty P₀ A X hQ)
  rintro r ⟨q, hq, hqQ, χ, hχ, rfl⟩
  exact halfMismatchSum_nonneg P₀ A X χ

/-- Paper: eq:half-mismatch (Equation E.8), the minimum is below each admissible real twist. -/
theorem halfMismatch_le_sum (P₀ : Set ℕ) (A X : ℝ) {q : ℕ}
    (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ Real.log X ^ (1 / 125 : ℝ))
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) :
    halfMismatch P₀ A X ≤ halfMismatchSum P₀ A X χ :=
  csInf_le (halfMismatchCandidates_bddBelow P₀ A X) ⟨q, hq, hqQ, χ, hχ, rfl⟩

#print axioms halfMismatch_attained
#print axioms halfMismatch_le_sum
end LambertDigits.Correlation.Construction
