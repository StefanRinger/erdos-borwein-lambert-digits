

import LambertDigits.Additive.Model.Definitions
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.NormNum.Prime

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Applications.Extensions

/-- Paper: rem:additive-shift-scope (Remark 4.3), the literal local values
of the nonnegative CRT counterexample, including every exponent v >= 2. -/
def crtScopeLocalValue (p v : ℕ) : ℕ :=
  if 2 ≤ v then
    if p = 2 then 11025 else if p = 3 then 34300 else
      if p = 5 then 15876 else if p = 7 then 27000 else 44100
  else 44100

/-- Paper: rem:additive-shift-scope (Remark 4.3), the actual nonnegative
additive shift. Each prime contributes one value at its full exponent. -/
def crtScopeShift (n : ℕ) : ℕ := n.factorization.sum crtScopeLocalValue

/-- Paper: rem:additive-shift-scope (Remark 4.3), coprime additivity of
the literal nonnegative shift. Same finite algebra as the existing example. -/
theorem crtScopeShiftAdditive : LambertDigits.Additive.Model.additive crtScopeShift := by
  intro m n _ _ hmn
  unfold crtScopeShift
  rw [Nat.factorization_mul_of_coprime hmn]
  exact Finsupp.sum_add_index_of_disjoint
    (show Disjoint m.factorization.support n.factorization.support from
      hmn.disjoint_primeFactors) _

/-- Paper: rem:additive-shift-scope (Remark 4.3), exact prime-power values. -/
theorem crtScopeShiftPrimePower {p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v) :
    crtScopeShift (p ^ v) = crtScopeLocalValue p v := by
  simp only [crtScopeShift, Finsupp.sum, Nat.support_factorization,
    Nat.primeFactors_prime_pow (by omega : v ≠ 0) hp,
    sum_singleton, Nat.factorization_pow_self hp]

/-- Paper: rem:additive-shift-scope (Remark 4.3), every prime has the
same value M = 44100, rather than the normalization one. -/
theorem crtScopeShiftPrime (p : ℕ) (hp : p.Prime) : crtScopeShift p = 44100 := by
  have h := crtScopeShiftPrimePower hp (v := 1) le_rfl
  simpa [crtScopeLocalValue] using h

/-- Paper: rem:additive-shift-scope (Remark 4.3), the complete finite
CRT coefficient matrix, in the order 4, 9, 25, 49. -/
theorem crtScopeResidueMatrix :
    (11025 % 4 = 1 ∧ 11025 % 9 = 0 ∧ 11025 % 25 = 0 ∧ 11025 % 49 = 0) ∧
    (34300 % 4 = 0 ∧ 34300 % 9 = 1 ∧ 34300 % 25 = 0 ∧ 34300 % 49 = 0) ∧
    (15876 % 4 = 0 ∧ 15876 % 9 = 0 ∧ 15876 % 25 = 1 ∧ 15876 % 49 = 0) ∧
    (27000 % 4 = 0 ∧ 27000 % 9 = 0 ∧ 27000 % 25 = 0 ∧ 27000 % 49 = 1) ∧
    (44100 % 4 = 0 ∧ 44100 % 9 = 0 ∧ 44100 % 25 = 0 ∧ 44100 % 49 = 0) := by
  norm_num

/-- Paper: rem:additive-shift-scope (Remark 4.3), the local residue
indicator at every prime-power exponent. -/
theorem crtScopeLocalCongruence (p v q : ℕ)
    (hq : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7) :
    Nat.ModEq (q ^ 2) (crtScopeLocalValue p v)
      (if p = q ∧ 2 ≤ v then 1 else 0) := by
  rcases hq with rfl | rfl | rfl | rfl
  all_goals
    by_cases hv : 2 ≤ v
    · simp only [crtScopeLocalValue, if_pos hv, and_true]
      by_cases h2 : p = 2 <;> by_cases h3 : p = 3 <;>
        by_cases h5 : p = 5 <;> by_cases h7 : p = 7 <;>
        simp_all [Nat.ModEq]
    · simp [crtScopeLocalValue, hv, Nat.ModEq]

/-- Paper: rem:additive-shift-scope (Remark 4.3), the literal global
congruence, for the positive original sources used in the paper. -/
theorem crtScopeShiftCongruence (n q : ℕ) (hn : 0 < n)
    (hq : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7) :
    Nat.ModEq (q ^ 2) (crtScopeShift n) (if q ^ 2 ∣ n then 1 else 0) := by
  have hp : q.Prime := by
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  have hsum := Nat.ModEq.sum (s := n.factorization.support)
    (fun p _ => crtScopeLocalCongruence p (n.factorization p) q hq)
  have hcollapse :
      (∑ p ∈ n.factorization.support,
        if p = q ∧ 2 ≤ n.factorization p then 1 else 0) =
        if 2 ≤ n.factorization q then 1 else 0 := by
    rw [Finset.sum_eq_single q]
    · simp
    · intro p _ hpq
      simp [hpq]
    · intro hqnot
      have hqzero : n.factorization q = 0 := Finsupp.notMem_support_iff.mp hqnot
      simp [hqzero]
  rw [hcollapse] at hsum
  have hpow : 2 ≤ n.factorization q ↔ q ^ 2 ∣ n :=
    (hp.pow_dvd_iff_le_factorization hn.ne').symm
  simpa only [crtScopeShift, Finsupp.sum, hpow] using hsum

/-- Paper: rem:additive-shift-scope (Remark 4.3), every original height
avoids all four selected square divisors. -/
theorem crtScopeHeightAvoidsSquare (n q : ℕ) (hn : 0 < n)
    (hq : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7) :
    ¬ q ^ 2 ∣ n + crtScopeShift n := by
  have hqone : 1 < q ^ 2 := by
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  have hc := crtScopeShiftCongruence n q hn hq
  change crtScopeShift n % q ^ 2 = (if q ^ 2 ∣ n then 1 else 0) % q ^ 2 at hc
  intro hbad
  have hh := Nat.mod_eq_zero_of_dvd hbad
  rw [Nat.add_mod] at hh
  by_cases hd : q ^ 2 ∣ n
  · rw [if_pos hd, Nat.mod_eq_of_lt hqone] at hc
    rw [Nat.mod_eq_zero_of_dvd hd, hc, zero_add, Nat.mod_eq_of_lt hqone] at hh
    exact Nat.one_ne_zero hh
  · rw [if_neg hd, Nat.zero_mod] at hc
    rw [hc, add_zero, Nat.mod_mod] at hh
    exact hd (Nat.dvd_of_mod_eq_zero hh)

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.crtScopeShiftAdditive
#print axioms LambertDigits.Applications.Extensions.crtScopeShiftPrimePower
#print axioms LambertDigits.Applications.Extensions.crtScopeShiftPrime
#print axioms LambertDigits.Applications.Extensions.crtScopeResidueMatrix
#print axioms LambertDigits.Applications.Extensions.crtScopeLocalCongruence
#print axioms LambertDigits.Applications.Extensions.crtScopeShiftCongruence
#print axioms LambertDigits.Applications.Extensions.crtScopeHeightAvoidsSquare
