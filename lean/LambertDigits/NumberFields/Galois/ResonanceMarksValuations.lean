import Mathlib.Data.Nat.Factorization.Basic
import Lean.Elab.Tactic.Omega

/-! # Valuation adapter for the actual gcd source cap -/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.NumberFields.Galois

/-- Exceptional valuations and all repeated ordinary valuations
are preserved by the gcd cap. Large squares are excluded without reference
to an active subset of primes. -/
theorem factorization_gcd_retained {S₀ : Finset ℕ} {P k M n : ℕ}
    (hM : M ≠ 0) (hn : n ≠ 0)
    (hS : ∀ p ∈ S₀, p ≤ P)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ P →
      p ^ (k + 1) ∣ M ∧ ¬ p ^ (k + 1) ∣ n)
    (hlarge : ∀ p : ℕ, p.Prime → P < p → ¬ p ^ 2 ∣ n) :
    (Nat.gcd M n).factorization.filter
        (fun p => p ∈ S₀ ∨ 2 ≤ (Nat.gcd M n).factorization p) =
      n.factorization.filter (fun p => p ∈ S₀ ∨ 2 ≤ n.factorization p) := by
  apply Finsupp.ext
  intro p
  simp only [Finsupp.filter_apply, Nat.factorization_gcd hM hn, Finsupp.inf_apply]
  by_cases hp : Nat.Prime p
  · by_cases hpP : p ≤ P
    · have hvalM : k + 1 ≤ M.factorization p :=
        (hp.pow_dvd_iff_le_factorization hM).mp (hsmall p hp hpP).1
      have hvaln : n.factorization p < k + 1 := by
        by_contra h
        exact (hsmall p hp hpP).2 ((hp.pow_dvd_iff_le_factorization hn).mpr (by omega))
      rw [min_eq_right (by omega : n.factorization p ≤ M.factorization p)]
    · have hnotS : p ∉ S₀ := fun h => hpP (hS p h)
      have hvaln : n.factorization p < 2 := by
        by_contra h
        exact hlarge p hp (by omega) ((hp.pow_dvd_iff_le_factorization hn).mpr (by omega))
      simp only [hnotS, false_or, if_neg (by omega : ¬ 2 ≤ n.factorization p),
        if_neg (by omega : ¬ 2 ≤ min (M.factorization p) (n.factorization p))]
  · simp only [Nat.factorization_eq_zero_of_not_prime M hp,
      Nat.factorization_eq_zero_of_not_prime n hp, min_self]

#print axioms factorization_gcd_retained

end LambertDigits.NumberFields.Galois
