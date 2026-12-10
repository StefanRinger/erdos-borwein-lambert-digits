import LambertDigits.Arithmetic.Model.Mertens
import LambertDigits.Arithmetic.Model.ModelSieveAssumptions
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The weighted prime sum for large reference atoms

The weighted Mertens bound comes from the
prime base module. The real window transfer, convexity
bound and constant 14 are added here.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model

/-- A concrete real threshold for the weighted prime upper bound. -/
def modelPrimeWeightThreshold : ℝ := max 2 (Real.exp (Real.log 4 + 4))

theorem model_prime_weight_threshold_ge_two : 2 ≤ modelPrimeWeightThreshold :=
  le_max_left _ _

theorem prime_log_weight_real_le {x : ℝ} (hx : modelPrimeWeightThreshold ≤ x) :
    (∑ p ∈ (⌊x⌋₊).primesLE, Real.log (p : ℝ) / p) ≤ 2 * Real.log x := by
  have hx2 : 2 ≤ x := model_prime_weight_threshold_ge_two.trans hx
  have hfloor : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hfloorR : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast hfloor
  have hlogfloor : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log hfloorR (Nat.floor_le (by linarith))
  have hexp : Real.exp (Real.log 4 + 4) ≤ x :=
    (le_max_right _ _).trans hx
  have hc : Real.log 4 + 4 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  have h := PrimeGapNormality.Prime.mertensPrimeLogOverSum_le_log_add hfloor
  change (∑ p ∈ (⌊x⌋₊).primesLE, Real.log (p : ℝ) / p) ≤
    Real.log (⌊x⌋₊ : ℝ) + Real.log 4 + 4 at h
  linarith

theorem prime_log_weight_subset_le (P : Finset ℕ) {x : ℝ}
    (hx : modelPrimeWeightThreshold ≤ x)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ x) :
    (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ 2 * Real.log x := by
  have hx0 : 0 ≤ x := by linarith [model_prime_weight_threshold_ge_two.trans hx]
  have hsub : P ⊆ (⌊x⌋₊).primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hx0).mpr (hP p hp).2, (hP p hp).1⟩
  apply le_trans _ (prime_log_weight_real_le hx)
  apply sum_le_sum_of_subset_of_nonneg hsub
  intro p hp _
  have hprime := (Nat.mem_primesLE.mp hp).2
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
  exact div_nonneg (Real.log_nonneg hpR) (Nat.cast_nonneg p)

/-- Convexity between 0 and 2, using the established bound exp(2)<8. -/
theorem exp_small_chord_le {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    Real.exp u - 1 ≤ (7 / 2 : ℝ) * u := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
    (by linarith : 0 ≤ 1 - u / 2) (by linarith : 0 ≤ u / 2)
    (by ring : (1 - u / 2) + u / 2 = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero] at h
  have harg : u / 2 * 2 = u := by ring
  rw [harg] at h
  have hmul := mul_le_mul_of_nonneg_left (le_of_lt model_sieve_exp_two_lt_eight)
    (by linarith : 0 ≤ u / 2)
  nlinarith

/-- The entire power increment costs at most 14. This number is independent
of both the number of primes and the number of shifts. -/
theorem prime_power_increment_sum_le_fourteen (P : Finset ℕ) {x a : ℝ}
    (hx : modelPrimeWeightThreshold ≤ x) (ha : 0 ≤ a)
    (hax : a * Real.log x ≤ 2)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ x) :
    (∑ p ∈ P, ((p : ℝ) ^ a - 1) / p) ≤ 14 := by
  have hterm (p : ℕ) (hp : p ∈ P) :
      ((p : ℝ) ^ a - 1) / p ≤ (7 / 2 : ℝ) * a * (Real.log (p : ℝ) / p) := by
    have hprime := (hP p hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
    have hlu0 : 0 ≤ a * Real.log (p : ℝ) := mul_nonneg ha (Real.log_nonneg hp1)
    have hlu2 : a * Real.log (p : ℝ) ≤ 2 :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hp0 (hP p hp).2) ha).trans hax
    have he := exp_small_chord_le hlu0 hlu2
    rw [Real.rpow_def_of_pos hp0]
    rw [mul_comm (Real.log (p : ℝ)) a]
    have hdivide := div_le_div_of_nonneg_right he hp0.le
    calc
      _ ≤ ((7 / 2 : ℝ) * (a * Real.log (p : ℝ))) / p := hdivide
      _ = _ := by ring
  calc
    _ ≤ ∑ p ∈ P, (7 / 2 : ℝ) * a * (Real.log (p : ℝ) / p) := sum_le_sum hterm
    _ = (7 / 2 : ℝ) * a * ∑ p ∈ P, Real.log (p : ℝ) / p := by rw [mul_sum]
    _ ≤ (7 / 2 : ℝ) * a * (2 * Real.log x) :=
      mul_le_mul_of_nonneg_left (prime_log_weight_subset_le P hx hP) (by positivity)
    _ ≤ 14 := by nlinarith

#print axioms prime_log_weight_real_le
#print axioms exp_small_chord_le
#print axioms prime_power_increment_sum_le_fourteen

end LambertDigits.Arithmetic.Model
