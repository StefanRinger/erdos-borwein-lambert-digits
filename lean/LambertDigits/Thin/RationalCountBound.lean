import LambertDigits.Thin.Disks
import LambertDigits.Thin.CountBound

/-! # Completed endpoints: Corollary and (9.8)

The slice assumption is replaced here by the full proof of Lemma.
Rationality is the mathematical hypothesis of the argument.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical

/-- Corollary under the stated rationality hypothesis.
-/
theorem cor_9_12 {B q : ℕ} (hB : 2 ≤ B) (hq : 1 ≤ q)
    (c : ℕ → ℤ) (hc : IsThin c) (r : ℤ)
    (hx : lambertSeries B c = (r : ℝ) / q) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ a : ℕ, A₀ ≤ (a : ℝ) → c a ≠ 0 →
      ∀ p v : ℕ, p.Prime → 1 ≤ v → a.factorization p = v →
        ((p ^ v : ℕ) : ℝ) ≤ 65 * Real.logb B a :=
  thin_primepowers_of_slice_vanishing hB (lemma_9_11 B q r c hB hq hc hx)

/-- Equation (9.8), from Corollary and the fully proved Rankin theorem.
-/
theorem thin_count_of_rational {B q : ℕ} (hB : 2 ≤ B) (hq : 1 ≤ q)
    (c : ℕ → ℤ) (hc : IsThin c) (r : ℤ)
    (hx : lambertSeries B c = (r : ℝ) / q) :
    HasSparseSupport {a : ℕ | c a ≠ 0} :=
  thin_count_of_slice_vanishing hB (lemma_9_11 B q r c hB hq hc hx)

#print axioms cor_9_12
#print axioms thin_count_of_rational

end LambertDigits.Thin
