import LambertDigits.Applications.Classical.Definitions
import LambertDigits.Foundations.Canonical.Pisot_Geometry.ArithmeticAssembly
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Uniqueness of the full divisor coefficients at positive indices

The full divisor sum determines every positive coefficient by the
existing Möbius inversion. The artificial index zero remains free.
This affects neither finiteness of support, thinness, nor the full
Lambert series. These adapters allow an arbitrary sequence d given
by its divisor representation in the additive classification.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical

/-- The existing Möbius inversion gives uniqueness at every positive
index, with no hypothesis on the coefficients at zero. -/
theorem fullDivisorSum_injective_pos {c d : ℕ → ℤ}
    (h : ∀ n : ℕ, 0 < n → LambertDigits.Pisot.Geometry.fullDivisorSum c n = LambertDigits.Pisot.Geometry.fullDivisorSum d n) :
    ∀ n : ℕ, 0 < n → c n = d n := by
  have hc := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := c) (g := LambertDigits.Pisot.Geometry.fullDivisorSum d)).mp h
  have hd := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := d) (g := LambertDigits.Pisot.Geometry.fullDivisorSum d)).mp (fun _ _ => rfl)
  intro n hn
  exact (hc n hn).symm.trans (hd n hn)

theorem fullDivisorSum_eq_iff_eq_pos {c d : ℕ → ℤ} :
    (∀ n : ℕ, 0 < n → LambertDigits.Pisot.Geometry.fullDivisorSum c n = LambertDigits.Pisot.Geometry.fullDivisorSum d n) ↔
      ∀ n : ℕ, 0 < n → c n = d n := by
  refine ⟨fullDivisorSum_injective_pos, ?_⟩
  intro h n _hn
  exact Finset.sum_congr rfl (fun a ha => h a (Nat.pos_of_mem_divisors ha))

/-- The possible single support element zero does not change finiteness. -/
theorem finite_support_iff_of_eq_pos {c d : ℕ → ℤ}
    (h : ∀ n : ℕ, 0 < n → c n = d n) :
    Set.Finite {a : ℕ | c a ≠ 0} ↔ Set.Finite {a : ℕ | d a ≠ 0} := by
  constructor
  · intro hc
    apply (hc.insert 0).subset
    intro a ha
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · right
      change c a ≠ 0
      rw [h a (Nat.pos_of_ne_zero ha0)]
      exact ha
  · intro hd
    apply (hd.insert 0).subset
    intro a ha
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · right
      change d a ≠ 0
      rw [← h a (Nat.pos_of_ne_zero ha0)]
      exact ha

/-- The term at zero in IsThin is zero, independently of its coefficient. -/
theorem isThin_iff_of_eq_pos {c d : ℕ → ℤ}
    (h : ∀ n : ℕ, 0 < n → c n = d n) : IsThin c ↔ IsThin d := by
  have heq : (fun a : ℕ => |(c a : ℝ)| / a) = (fun a : ℕ => |(d a : ℝ)| / a) := by
    funext a
    rcases a with _ | a
    · simp
    · rw [h (a + 1) (Nat.succ_pos a)]
  unfold IsThin
  rw [heq]

/-- The full Lambert series is also independent of the choice of coefficient at zero. -/
theorem lambertSeries_eq_of_eq_pos (B : ℕ) {c d : ℕ → ℤ}
    (h : ∀ n : ℕ, 0 < n → c n = d n) : lambertSeries B c = lambertSeries B d := by
  apply tsum_congr
  intro a
  rcases a with _ | a
  · simp
  · rw [h (a + 1) (Nat.succ_pos a)]

theorem fullDivisorSum_finite_support_iff {c d : ℕ → ℤ}
    (h : ∀ n : ℕ, 0 < n → LambertDigits.Pisot.Geometry.fullDivisorSum c n = LambertDigits.Pisot.Geometry.fullDivisorSum d n) :
    Set.Finite {a : ℕ | c a ≠ 0} ↔ Set.Finite {a : ℕ | d a ≠ 0} :=
  finite_support_iff_of_eq_pos (fullDivisorSum_injective_pos h)

theorem fullDivisorSum_isThin_iff {c d : ℕ → ℤ}
    (h : ∀ n : ℕ, 0 < n → LambertDigits.Pisot.Geometry.fullDivisorSum c n = LambertDigits.Pisot.Geometry.fullDivisorSum d n) :
    IsThin c ↔ IsThin d :=
  isThin_iff_of_eq_pos (fullDivisorSum_injective_pos h)

end LambertDigits.Thin

#print axioms LambertDigits.Thin.fullDivisorSum_injective_pos
#print axioms LambertDigits.Thin.fullDivisorSum_finite_support_iff
#print axioms LambertDigits.Thin.fullDivisorSum_isThin_iff
