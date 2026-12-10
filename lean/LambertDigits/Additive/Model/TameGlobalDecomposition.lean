import LambertDigits.Additive.Model.Arithmetic
import LambertDigits.Collision.MarksDecomposition

/-!
# The actual global truncation for general f

The outer exponent sums the local values f(p^v), with their actual
multiplicities. The common good set caps the outer Omega count and
excludes large square divisors. On this set the truncation is exactly f.
The value f(0) is neither specified nor used.

HasLargeSquare includes every d>P with d^2|n, not only primes.
This slightly stronger exception already has the finite V/P bound.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

def outsideExponentF (f : ℕ → ℕ) (X u : ℝ) (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors.filter (fun p => p ∈ outsidePrimes X u),
    f (p ^ n.factorization p)

/-- The local bound controls the actual outer contribution. -/
theorem outside_exponent_f_le_omega {f : ℕ → ℕ} {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (X u : ℝ) (n : ℕ) :
    outsideExponentF f X u n ≤ C * OmegaIn (outsidePrimes X u) n := by
  by_cases hn : n = 0
  · subst n
    simp [outsideExponentF, OmegaIn]
  unfold outsideExponentF OmegaIn
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  have hpf := (mem_filter.mp hp).1
  have hprime := Nat.prime_of_mem_primeFactors hpf
  exact hC p (n.factorization p) hprime
    (hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpf))

/-- Middle primes have exponent one and therefore local value one. -/
theorem f_mean_outside {f : ℕ → ℕ} (hf : Class f) {X u : ℝ} {n : ℕ}
    (hn : n ≠ 0) (hgood : ¬LambertDigits.Digits.Laws.HasLargeSquare (P X) n) :
    f n = meanCount X u n + outsideExponentF f X u n := by
  rw [additive.eq_sum_primePowers hf.additive hn]
  have hmid : (∑ p ∈ n.primeFactors.filter
      (fun p => P X < p ∧ (p : ℝ) ≤ meanBound X u),
      f (p ^ n.factorization p)) = meanCount X u n := by
    unfold meanCount
    calc
      _ = ∑ _p ∈ n.primeFactors.filter
          (fun p => P X < p ∧ (p : ℝ) ≤ meanBound X u), (1 : ℕ) := by
        apply sum_congr rfl
        intro p hp
        have hpf := mem_filter.mp hp
        rw [factorization_eq_one_of_no_large_square hn hpf.1 hpf.2.1 hgood, pow_one]
        exact hf.prime p (Nat.prime_of_mem_primeFactors hpf.1)
      _ = _ := by simp
  have hsplit := sum_filter_add_sum_filter_not n.primeFactors
    (fun p => P X < p ∧ (p : ℝ) ≤ meanBound X u)
    (fun p => f (p ^ n.factorization p))
  rw [hmid] at hsplit
  simpa only [outsideExponentF, outsidePrimes, Set.mem_setOf_eq,
    not_and_or, not_lt, not_le] using hsplit.symm

/-- A common good set, independent of f, for all distances up to H. -/
def globalOmegaGood (X u : ℝ) (n : ℕ) : Prop :=
  ∀ b ∈ range (LambertDigits.Collision.H X + 1),
    ¬LambertDigits.Digits.Laws.HasLargeSquare (P X) (n + b) ∧
      OmegaIn (outsidePrimes X u) (n + b) ≤ w X

def remainderCapF (f : ℕ → ℕ) (C : ℕ) (X u : ℝ) (n : ℕ) : ℕ :=
  min (outsideExponentF f X u n) (C * w X)

def truncationF (f : ℕ → ℕ) (C : ℕ) (X u : ℝ) (n : ℕ) : ℕ :=
  meanCount X u n + remainderCapF f C X u n

def restDelta_f (f : ℕ → ℕ) (C : ℕ) (X u : ℝ) (n b : ℕ) : ℝ :=
  (remainderCapF f C X u (n + b) : ℝ) - (remainderCapF f C X u n : ℝ)

theorem remainder_cap_f_le (f : ℕ → ℕ) (C : ℕ) (X u : ℝ) (n : ℕ) :
    remainderCapF f C X u n ≤ C * w X := min_le_right _ _

theorem restDelta_f_abs_le (f : ℕ → ℕ) (C : ℕ) (X u : ℝ) (n b : ℕ) :
    |restDelta_f f C X u n b| ≤ (C : ℝ) * (w X : ℝ) := by
  have hn : (remainderCapF f C X u n : ℝ) ≤ (C : ℝ) * (w X : ℝ) := by
    exact_mod_cast remainder_cap_f_le f C X u n
  have hnb : (remainderCapF f C X u (n + b) : ℝ) ≤ (C : ℝ) * (w X : ℝ) := by
    exact_mod_cast remainder_cap_f_le f C X u (n + b)
  have hn0 : (0 : ℝ) ≤ remainderCapF f C X u n := Nat.cast_nonneg _
  have hnb0 : (0 : ℝ) ≤ remainderCapF f C X u (n + b) := Nat.cast_nonneg _
  unfold restDelta_f
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem remainder_cap_f_eq_on_global_omega_good {f : ℕ → ℕ} {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {X u : ℝ} {n b : ℕ} (hg : globalOmegaGood X u n) (hb : b ≤ LambertDigits.Collision.H X) :
    remainderCapF f C X u (n + b) = outsideExponentF f X u (n + b) := by
  apply min_eq_left
  exact (outside_exponent_f_le_omega hC X u (n + b)).trans
    (Nat.mul_le_mul_left C (hg b (mem_range.mpr (by omega))).2)

/-- No comparison with omega: the actual local truncation is exactly f here. -/
theorem truncation_f_eq_on_global_omega_good {f : ℕ → ℕ} (hf : Class f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {X u : ℝ} {n b : ℕ} (hn : 0 < n) (hg : globalOmegaGood X u n)
    (hb : b ≤ LambertDigits.Collision.H X) : truncationF f C X u (n + b) = f (n + b) := by
  unfold truncationF
  rw [remainder_cap_f_eq_on_global_omega_good hC hg hb]
  exact (f_mean_outside hf (by omega) (hg b (mem_range.mpr (by omega))).1).symm

/-- The plus sign is fixed: f(n+b)-f(n)+b, with a controlled remainder. -/
theorem f_plus_difference_on_global_omega_good {f : ℕ → ℕ} (hf : Class f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {X u : ℝ} {n b : ℕ} (hn : 0 < n) (hg : globalOmegaGood X u n)
    (hb : b ≤ LambertDigits.Collision.H X) :
    (f (n + b) : ℝ) - (f n : ℝ) + (b : ℝ) =
      ((meanCount X u (n + b) : ℝ) - (meanCount X u n : ℝ) + (b : ℝ)) +
        restDelta_f f C X u n b := by
  have heq0 := truncation_f_eq_on_global_omega_good hf hC hn hg (Nat.zero_le (LambertDigits.Collision.H X))
  simp only [Nat.add_zero] at heq0
  rw [← truncation_f_eq_on_global_omega_good hf hC hn hg hb, ← heq0]
  simp only [truncationF, Nat.cast_add, restDelta_f]
  ring

#print axioms outside_exponent_f_le_omega
#print axioms f_mean_outside
#print axioms restDelta_f_abs_le
#print axioms truncation_f_eq_on_global_omega_good
#check @f_plus_difference_on_global_omega_good
#print axioms f_plus_difference_on_global_omega_good

end LambertDigits.Additive.Model
