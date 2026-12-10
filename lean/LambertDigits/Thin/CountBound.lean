import LambertDigits.Thin.PrimePowers
import LambertDigits.Thin.Rankin

/-! # Corollary and (9.8) as a completed interface

The real starting point from Corollary is replaced by its natural
ceiling. Rankin's proof explicitly accounts for the finitely many smaller
support elements.
-/

noncomputable section
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical

/-- Equation (9.8), derived from actual slice vanishing. -/
theorem thin_count_of_slice_vanishing {B q : ℕ} {c : ℕ → ℤ}
    (hB : 2 ≤ B) (hslice : SliceVanishing B q c) :
    HasSparseSupport {a : ℕ | c a ≠ 0} := by
  obtain ⟨A₀, hA₀, h⟩ := thin_prime_divisors_of_slice_vanishing hB hslice
  apply thin_count_of_eventually_prime_bound B hB
  refine ⟨⌈A₀⌉₊, ?_⟩
  intro a hca ha p hp hpa
  have haR : A₀ ≤ (a : ℝ) := (Nat.le_ceil A₀).trans (Nat.cast_le.mpr ha)
  exact h a haR hca p hp hpa

end LambertDigits.Thin
