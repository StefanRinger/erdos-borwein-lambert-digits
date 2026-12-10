import LambertDigits.Thin.Composition
import LambertDigits.Applications.Classical.ThinShift
import LambertDigits.Foundations.Canonical.Pisot_Geometry.ArithmeticAssembly

/-!
# Rationality exactly for finite support

The existing finite Lambert theorem treats the original convention starting
at index two. The full series explicitly adds the rational term
`c 1 / (B - 1)`. Finite support implies thinness by the existing theorem,
so this direction needs no separate thinness assumption.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical

/-- Finite integer support is thin, independently of signs. -/
theorem isThin_of_finite_support {c : ℕ → ℤ}
    (hfin : Set.Finite {a : ℕ | c a ≠ 0}) : IsThin c :=
  LambertDigits.Averages.summable_abs_reciprocal_of_finite_support hfin

/-- The full finite Lambert expression is rational; the term at one
is explicitly added through the existing series adapter. -/
theorem exists_rat_lambertSeries_of_finite_support {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hfin : Set.Finite {a : ℕ | c a ≠ 0}) :
    ∃ r : ℚ, (r : ℝ) = lambertSeries B c := by
  obtain ⟨r, hr⟩ := LambertDigits.Averages.exists_rat_lambert_of_finite_support B hfin
  refine ⟨(c 1 : ℚ) / ((B : ℚ) - 1) + r, ?_⟩
  rw [lambertSeries_eq_one_add_lambert hB (isThin_of_finite_support hfin), hr]
  push_cast
  rfl

/-- For every thin integer sequence, the full Lambert series is rational
if and only if the original support is finite. -/
theorem rational_lambertSeries_iff_finite_support {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) :
    (∃ r : ℚ, (r : ℝ) = lambertSeries B c) ↔
      Set.Finite {a : ℕ | c a ≠ 0} := by
  constructor
  · intro hrat
    by_contra hinf
    exact prop_9_7_ii hB c hc hinf hrat
  · exact exists_rat_lambertSeries_of_finite_support hB

end LambertDigits.Thin

#print axioms LambertDigits.Thin.isThin_of_finite_support
#print axioms LambertDigits.Thin.exists_rat_lambertSeries_of_finite_support
#print axioms LambertDigits.Thin.rational_lambertSeries_iff_finite_support
