import LambertDigits.Digits.Foundation.BinaryObstruction.Definitions
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! # Arithmetic source heights and their finite fibres

The two heights in interface the relevant section are literal natural-number
subtractions.  The inequalities below prove that no truncation is hidden:
for a positive source, both subtracted exponents are at most half the source.
Consequently every fibre at height `a` is contained in `[1, 2*a]`.

The mark is the quotient by the exact power of two dividing the divisor
count.  In particular a fibre may have arbitrarily many sources; none of the
definitions below replaces a fibre by a chosen representative.
-/

namespace LambertDigits.Digits.Laws

open Finset

/-- The number of distinct prime factors, with Mathlib's convention at zero. -/
def omega (n : ℕ) : ℕ := ArithmeticFunction.cardDistinctFactors n

/-- The exact binary valuation of the divisor count. -/
def vTau (n : ℕ) : ℕ := padicValNat 2 (LambertDigits.Digits.Foundation.BinaryObstruction.tau n)

/-- Unmarked source height (interfaces the relevant section).
-/
def hMinus (n : ℕ) : ℕ := n - omega n

/-- Marked divisor source height (interfaces the relevant section).
-/
def hTau (n : ℕ) : ℕ := n - vTau n

/-- The odd divisor mark `U(n)`. -/
def markU (n : ℕ) : ℕ := LambertDigits.Digits.Foundation.BinaryObstruction.tau n / 2 ^ vTau n

/-- The basic exponential inequality, including exponent zero. -/
theorem two_mul_le_two_pow (a : ℕ) : 2 * a ≤ 2 ^ a := by
  cases a with
  | zero => norm_num
  | succ a =>
      have h := Nat.mul_le_mul_left 2
        (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := a)))
      simpa [pow_succ, Nat.mul_comm] using h

/-- The coefficient bound is proved directly from prime factorization. -/
theorem two_pow_omega_le {n : ℕ} (hn : n ≠ 0) : 2 ^ omega n ≤ n := by
  have hc : omega n ≤ ArithmeticFunction.cardFactors n := by
    rw [omega, ArithmeticFunction.cardDistinctFactors_apply,
      ArithmeticFunction.cardFactors_apply]
    exact (List.dedup_sublist _).length_le
  have htotal : 2 ^ ArithmeticFunction.cardFactors n ≤ n := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization, ← prod_pow_eq_pow_sum]
    calc
      _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        apply prod_le_prod₀ (fun p hp => Nat.zero_le _)
        intro p hp
        exact Nat.pow_le_pow_left ((Nat.mem_primeFactors_of_ne_zero hn).mp hp).1.two_le _
      _ = n := by
        simpa only [Finsupp.prod, Nat.support_factorization] using
          Nat.prod_factorization_pow_eq_self hn
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans htotal

theorem tau_pos {n : ℕ} (hn : n ≠ 0) : 0 < LambertDigits.Digits.Foundation.BinaryObstruction.tau n := by
  apply Finset.card_pos.mpr
  exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩⟩

theorem two_mul_omega_le {n : ℕ} (hn : n ≠ 0) : 2 * omega n ≤ n :=
  (two_mul_le_two_pow _).trans (two_pow_omega_le hn)

theorem two_mul_vTau_le {n : ℕ} (hn : n ≠ 0) : 2 * vTau n ≤ n := by
  calc
    2 * vTau n ≤ 2 ^ vTau n := two_mul_le_two_pow _
    _ ≤ LambertDigits.Digits.Foundation.BinaryObstruction.tau n :=
      Nat.le_of_dvd (tau_pos hn) pow_padicValNat_dvd
    _ ≤ n := Nat.card_divisors_le_self n

theorem omega_le_source {n : ℕ} (hn : n ≠ 0) : omega n ≤ n := by
  have := two_mul_omega_le hn
  omega

theorem vTau_le_source {n : ℕ} (hn : n ≠ 0) : vTau n ≤ n := by
  have := two_mul_vTau_le hn
  omega

/-- A source at height `a` lies below `2*a`, with no asymptotic qualification. -/
theorem source_le_two_hMinus {n : ℕ} (hn : n ≠ 0) : n ≤ 2 * hMinus n := by
  have := two_mul_omega_le hn
  unfold hMinus
  omega

/-- A marked source at height `a` lies below `2*a`. -/
theorem source_le_two_hTau {n : ℕ} (hn : n ≠ 0) : n ≤ 2 * hTau n := by
  have := two_mul_vTau_le hn
  unfold hTau
  omega

theorem finite_fiber_hMinus (a : ℕ) :
    Set.Finite {n : ℕ | 1 ≤ n ∧ hMinus n = a} := by
  apply (Set.finite_Icc 1 (2 * a)).subset
  intro n hn
  exact ⟨hn.1, hn.2 ▸ source_le_two_hMinus (Nat.ne_of_gt hn.1)⟩

theorem finite_fiber_hTau (a : ℕ) :
    Set.Finite {n : ℕ | 1 ≤ n ∧ hTau n = a} := by
  apply (Set.finite_Icc 1 (2 * a)).subset
  intro n hn
  exact ⟨hn.1, hn.2 ▸ source_le_two_hTau (Nat.ne_of_gt hn.1)⟩

/-- Positive sources have positive unmarked heights. -/
theorem hMinus_pos {n : ℕ} (hn : n ≠ 0) : 0 < hMinus n := by
  have := source_le_two_hMinus hn
  omega

/-- Positive sources have positive divisor heights. -/
theorem hTau_pos {n : ℕ} (hn : n ≠ 0) : 0 < hTau n := by
  have := source_le_two_hTau hn
  omega

theorem hMinus_le_source (n : ℕ) : hMinus n ≤ n := Nat.sub_le _ _

theorem hTau_le_source (n : ℕ) : hTau n ≤ n := Nat.sub_le _ _

/-- The complete integral part below a height also has finite support. -/
theorem finite_sublevel_hMinus (a : ℕ) :
    Set.Finite {n : ℕ | 1 ≤ n ∧ hMinus n ≤ a} := by
  apply (Set.finite_Icc 1 (2 * a)).subset
  intro n hn
  exact ⟨hn.1, (source_le_two_hMinus (Nat.ne_of_gt hn.1)).trans (Nat.mul_le_mul_left 2 hn.2)⟩

/-- The complete marked integral part below a height has finite support. -/
theorem finite_sublevel_hTau (a : ℕ) :
    Set.Finite {n : ℕ | 1 ≤ n ∧ hTau n ≤ a} := by
  apply (Set.finite_Icc 1 (2 * a)).subset
  intro n hn
  exact ⟨hn.1, (source_le_two_hTau (Nat.ne_of_gt hn.1)).trans (Nat.mul_le_mul_left 2 hn.2)⟩

/-- The exact coefficient/valuation/mark factorization. -/
theorem tau_eq_markU_mul_pow (n : ℕ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.tau n = markU n * 2 ^ vTau n := by
  exact (Nat.div_mul_cancel pow_padicValNat_dvd).symm

/-- The quotient mark agrees with Mathlib's maximum-power complement. -/
theorem markU_eq_divMaxPow (n : ℕ) :
    markU n = (LambertDigits.Digits.Foundation.BinaryObstruction.tau n).divMaxPow 2 := by
  have h₁ := tau_eq_markU_mul_pow n
  have h₂ := Nat.divMaxPow_mul_pow_padicValNat 2 (LambertDigits.Digits.Foundation.BinaryObstruction.tau n)
  have hp : 0 < 2 ^ vTau n := pow_pos (by decide) _
  change (LambertDigits.Digits.Foundation.BinaryObstruction.tau n).divMaxPow 2 * 2 ^ vTau n = _ at h₂
  nlinarith

/-- All positive-source marks are odd; the zero-source convention is unused. -/
theorem markU_odd {n : ℕ} (hn : n ≠ 0) : Odd (markU n) := by
  rw [markU_eq_divMaxPow]
  exact Nat.not_even_iff_odd.mp (fun he =>
    Nat.not_dvd_divMaxPow (by decide : 1 < 2) (tau_pos hn).ne'
      (even_iff_two_dvd.mp he))

theorem markU_pos {n : ℕ} (hn : n ≠ 0) : 0 < markU n := by
  have h := markU_odd hn
  by_contra hnonpos
  have hz : markU n = 0 := by omega
  exact Nat.not_odd_zero (hz ▸ h)

theorem markU_le_tau (n : ℕ) : markU n ≤ LambertDigits.Digits.Foundation.BinaryObstruction.tau n :=
  Nat.div_le_self _ _

/-- Exact real summand identity for the divisor series at a positive source. -/
theorem tau_term_eq_mark_height {n : ℕ} (hn : n ≠ 0) :
    (LambertDigits.Digits.Foundation.BinaryObstruction.tau n : ℝ) / (2 : ℝ) ^ n =
      (markU n : ℝ) / (2 : ℝ) ^ hTau n := by
  have hnadd : hTau n + vTau n = n := Nat.sub_add_cancel (vTau_le_source hn)
  have hp : (2 : ℝ) ^ n = (2 : ℝ) ^ hTau n * (2 : ℝ) ^ vTau n := by
    rw [← pow_add, hnadd]
  have hc : (LambertDigits.Digits.Foundation.BinaryObstruction.tau n : ℝ) = (markU n : ℝ) * (2 : ℝ) ^ vTau n := by
    exact_mod_cast tau_eq_markU_mul_pow n
  rw [hc, hp]
  have hv : (2 : ℝ) ^ vTau n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hh : (2 : ℝ) ^ hTau n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- Exact real summand identity for the unmarked series at a positive source. -/
theorem omega_term_eq_height {n : ℕ} (hn : n ≠ 0) :
    (2 : ℝ) ^ omega n / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ hMinus n := by
  have hnadd : hMinus n + omega n = n := Nat.sub_add_cancel (omega_le_source hn)
  have hp : (2 : ℝ) ^ n = (2 : ℝ) ^ hMinus n * (2 : ℝ) ^ omega n := by
    rw [← pow_add, hnadd]
  rw [hp]
  have ho : (2 : ℝ) ^ omega n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hh : (2 : ℝ) ^ hMinus n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

end LambertDigits.Digits.Laws
