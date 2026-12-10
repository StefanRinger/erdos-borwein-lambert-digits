import LambertDigits.Thin.RationalCountBound
import LambertDigits.Thin.SparseConclusion

/-! # Full Proposition with arbitrary signs

Lemma, together with Möbius inversion and Rankin's bound, gives
the thin support. The fully proved Lemma completes the contradiction.
No named paper assumptions remain in the theorem statement.
-/

noncomputable section
open scoped BigOperators

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical

/-- Proposition, with arbitrary signs and unbounded integer
coefficients, using the definitions for thin Lambert series.
-/
theorem prop_9_7_ii
    {B : ℕ} (hB : 2 ≤ B)
    (c : ℕ → ℤ) (hc : IsThin c) (hinf : Set.Infinite {a : ℕ | c a ≠ 0}) :
    Irrational (lambertSeries B c) := by
  intro hrat
  obtain ⟨r, hr⟩ := hrat
  have hx : lambertSeries B c = (r.num : ℝ) / (r.den : ℝ) := by
    rw [← hr, Rat.cast_def]
  have hsc := thin_count_of_rational hB r.pos c hc r.num hx
  exact lemma_9_13 B c hB hc hinf hsc ⟨r, hr⟩

end LambertDigits.Thin
