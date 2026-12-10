import LambertDigits.Primes.ShortSums.FiniteAbel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Finite dyadic decomposition with an explicitly bounded endpoint range -/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- Each dyadic block bound costs A only once per level.
The two smallest indices are paid for directly. -/
theorem norm_sum_Ioc_dyadic {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → E) {A : ℝ} {U : ℕ} (hA : 0 ≤ A)
    (hfirst : ∀ n : ℕ, 1 ≤ n → n ≤ 2 → n ≤ U → ‖f n‖ ≤ 1)
    (hblock : ∀ N R : ℕ, 2 ≤ N → N ≤ R → R ≤ 2 * N → R ≤ U →
      ‖∑ n ∈ Ioc N R, f n‖ ≤ A) :
    ∀ K M : ℕ, M ≤ U → M ≤ 2 ^ (K + 1) →
      ‖∑ n ∈ Ioc 0 M, f n‖ ≤ 2 + (K : ℝ) * A := by
  intro K
  induction K with
  | zero =>
      intro M hMU hM
      norm_num only [zero_add, pow_one, Nat.cast_zero, zero_mul, add_zero] at *
      calc
        _ ≤ ∑ n ∈ Ioc 0 M, ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Ioc 0 M, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          obtain ⟨hn0, hnM⟩ := Finset.mem_Ioc.mp hn
          exact hfirst n (by omega) (by omega) (hnM.trans hMU)
        _ = (M : ℝ) := by simp
        _ ≤ 2 := by exact_mod_cast hM
  | succ K ih =>
      intro M hMU hM
      by_cases hsmall : M ≤ 2 ^ (K + 1)
      · have hb := ih M hMU hsmall
        push_cast
        nlinarith
      have hNM : 2 ^ (K + 1) ≤ M := Nat.le_of_not_ge hsmall
      have hNU : 2 ^ (K + 1) ≤ U := hNM.trans hMU
      have hN2 : 2 ≤ 2 ^ (K + 1) := by
        have hp : 0 < (2 : ℕ) ^ K := by positivity
        rw [pow_succ]
        omega
      have htwice : M ≤ 2 * 2 ^ (K + 1) := by
        simpa only [Nat.succ_eq_add_one, pow_succ, Nat.mul_comm] using hM
      rw [← Finset.sum_Ioc_consecutive f (Nat.zero_le (2 ^ (K + 1))) hNM]
      have hb₁ := ih (2 ^ (K + 1)) hNU le_rfl
      have hb₂ := hblock (2 ^ (K + 1)) M hN2 hNM htwice hMU
      have hb := (norm_add_le _ _).trans (add_le_add hb₁ hb₂)
      push_cast
      linarith

/-- A logarithmic number of dyadic levels certainly reaches ceil(τ²). -/
theorem ceil_sq_le_dyadic {τ : ℝ} (hτ : 3 ≤ τ) :
    Nat.ceil (τ ^ (2 : ℕ)) ≤ 2 ^ (Nat.ceil (4 * Real.log τ) + 1) := by
  have hτ0 : 0 < τ := by linarith
  have hlog0 : 0 ≤ Real.log τ := Real.log_nonneg (by linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  have hceil := Nat.le_ceil (4 * Real.log τ)
  have hK0 : (0 : ℝ) ≤ Nat.ceil (4 * Real.log τ) := Nat.cast_nonneg _
  have hpower : 2 * Real.log τ ≤ (Nat.ceil (4 * Real.log τ) : ℝ) * Real.log 2 := by
    nlinarith
  have hexp := Real.exp_le_exp.mpr hpower
  have hsq : τ ^ (2 : ℕ) ≤ (2 : ℝ) ^ Nat.ceil (4 * Real.log τ) := by
    have he2 : Real.exp (2 * Real.log τ) = τ ^ (2 : ℕ) := by
      simpa only [Nat.cast_ofNat, Real.exp_log hτ0] using
        (Real.exp_nat_mul (Real.log τ) 2)
    simpa only [he2, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using hexp
  apply Nat.ceil_le.mpr
  have hcast : ((2 : ℕ) ^ Nat.ceil (4 * Real.log τ) : ℝ) ≤
      ((2 : ℕ) ^ (Nat.ceil (4 * Real.log τ) + 1) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < (2 : ℕ)) (Nat.le_succ _)
  exact hsq.trans (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast)

/-- The number of levels is at most 5 log τ in the required height range. -/
theorem dyadic_stages_le {τ : ℝ} (hlog : 1 ≤ Real.log τ) :
    (Nat.ceil (4 * Real.log τ) : ℝ) ≤ 5 * Real.log τ := by
  have hnonneg : 0 ≤ 4 * Real.log τ := by linarith
  have h := Nat.ceil_lt_add_one hnonneg
  linarith

#print axioms norm_sum_Ioc_dyadic
#print axioms ceil_sq_le_dyadic
#print axioms dyadic_stages_le

end LambertDigits.Primes.ShortSums
