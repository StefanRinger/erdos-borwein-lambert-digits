import LambertDigits.Digits.Foundation.Vendored.Prime.MertensPrimeReciprocal
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum

/-!
# An elementary sharp global Chebyshev bound

The even and odd central-binomial recurrences give `ψ(x) ≤ x log 4`
without any finite prime table. This is the first step of the table-free
divisor-density estimate.
-/

noncomputable section
open Finset Real ArithmeticFunction
open PrimeGapNormality.Prime

namespace LambertDigits.Rates

theorem psi_nat_eq_sum (N : ℕ) :
    Chebyshev.psi (N : ℝ) = ∑ d ∈ Icc 1 N, vonMangoldt d := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  symm
  apply sum_subset (fun d hd => mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hd).2⟩)
  intro d hd hnot
  have : d = 0 := by simp only [mem_Icc] at hd hnot; omega
  simp [this]

theorem mangoldt_factorial_sum_extend {m N : ℕ} (hm : m ≤ N) :
    (∑ d ∈ Icc 1 N, vonMangoldt d * ((m / d : ℕ) : ℝ)) =
      Real.log (m.factorial : ℝ) := by
  rw [mertens_log_factorial_eq_sum_vonMangoldt_mul_div]
  symm
  apply sum_subset (fun d hd => mem_Icc.mpr ⟨(mem_Icc.mp hd).1,
    (mem_Icc.mp hd).2.trans hm⟩)
  intro d hd hnot
  have hmd : m < d := by simp only [mem_Icc] at hd hnot; omega
  simp [Nat.div_eq_of_lt hmd]

theorem mangoldt_prefix_sum_extend {m N : ℕ} (hm : m ≤ N) :
    (∑ d ∈ Icc 1 N, if d ≤ m then vonMangoldt d else 0) =
      Chebyshev.psi (m : ℝ) := by
  rw [← sum_filter, psi_nat_eq_sum]
  congr 1
  ext d
  simp only [mem_filter, mem_Icc]
  omega

/-- The logarithm of a binomial coefficient is the exact sum of the
nonnegative factorial-valuation coefficients. -/
theorem log_choose_eq_mangoldt_sum (m k : ℕ) :
    Real.log ((m + k).choose k : ℝ) =
      ∑ d ∈ Icc 1 (m + k), vonMangoldt d *
        (((m + k) / d : ℕ) - (m / d : ℕ) - (k / d : ℕ) : ℝ) := by
  have hchoose : (0 : ℝ) < (m + k).choose k :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hm : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hk : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hfac : ((m + k).choose k : ℝ) * m.factorial * k.factorial =
      (m + k).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m k
  have hlog := congrArg Real.log hfac
  rw [Real.log_mul (mul_ne_zero hchoose.ne' hm.ne') hk.ne',
    Real.log_mul hchoose.ne' hm.ne'] at hlog
  simp_rw [mul_sub]
  rw [sum_sub_distrib, sum_sub_distrib,
    mangoldt_factorial_sum_extend (le_refl _),
    mangoldt_factorial_sum_extend (by omega : m ≤ m + k),
    mangoldt_factorial_sum_extend (by omega : k ≤ m + k)]
  linarith

/-- The Chebyshev increment over the upper part of a binomial interval
is bounded by the logarithm of that binomial coefficient. -/
theorem psi_add_le_psi_add_log_choose {m k : ℕ} (hkm : k ≤ m) :
    Chebyshev.psi ((m + k : ℕ) : ℝ) ≤
      Chebyshev.psi (m : ℝ) + Real.log ((m + k).choose k : ℝ) := by
  rw [psi_nat_eq_sum, log_choose_eq_mangoldt_sum,
    ← mangoldt_prefix_sum_extend (by omega : m ≤ m + k), ← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have hdiv : m / d + k / d ≤ (m + k) / d := by
    apply (Nat.le_div_iff_mul_le hd0).mpr
    nlinarith [Nat.div_mul_le_self m d, Nat.div_mul_le_self k d]
  have hdivR : ((m / d : ℕ) : ℝ) + ((k / d : ℕ) : ℝ) ≤
      (((m + k) / d : ℕ) : ℝ) := by exact_mod_cast hdiv
  by_cases hdm : d ≤ m
  · rw [if_pos hdm]
    have hnon := mul_nonneg (vonMangoldt_nonneg (n := d))
      (show (0 : ℝ) ≤ (((m + k) / d : ℕ) : ℝ) - (m / d : ℕ) - (k / d : ℕ)
        by linarith)
    linarith
  · have hmd : m < d := lt_of_not_ge hdm
    have hkd : k < d := hkm.trans_lt hmd
    have hpos : 1 ≤ (m + k) / d := Nat.div_pos (mem_Icc.mp hd).2 hd0
    rw [if_neg hdm, Nat.div_eq_of_lt hmd, Nat.div_eq_of_lt hkd]
    norm_num only [Nat.cast_zero, sub_zero, zero_add]
    simpa using mul_le_mul_of_nonneg_left
      (show (1 : ℝ) ≤ ((m + k) / d : ℕ) by exact_mod_cast hpos)
      (vonMangoldt_nonneg (n := d))

theorem log_four_eq_two_log_two : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

/-- The even central-binomial recurrence for `ψ`. -/
theorem psi_even_le (m : ℕ) :
    Chebyshev.psi ((2 * m : ℕ) : ℝ) ≤
      Chebyshev.psi (m : ℝ) + (2 * m : ℝ) * Real.log 2 := by
  have h := psi_add_le_psi_add_log_choose (m := m) (k := m) le_rfl
  have hc : ((m + m).choose m : ℝ) ≤ (4 : ℝ) ^ m := by
    exact_mod_cast (show (m + m).choose m ≤ 4 ^ m by
      simpa only [two_mul, Nat.centralBinom] using Nat.centralBinom_le_four_pow m)
  have hcp : (0 : ℝ) < (m + m).choose m :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hl := Real.log_le_log hcp hc
  rw [Real.log_pow, log_four_eq_two_log_two] at hl
  have heq : m + m = 2 * m := by omega
  rw [heq] at h hl
  push_cast at h hl ⊢
  nlinarith

/-- The odd recurrence uses the two equal middle coefficients. -/
theorem psi_odd_le (m : ℕ) :
    Chebyshev.psi ((2 * m + 1 : ℕ) : ℝ) ≤
      Chebyshev.psi ((m + 1 : ℕ) : ℝ) + (2 * m : ℝ) * Real.log 2 := by
  have h := psi_add_le_psi_add_log_choose (m := m + 1) (k := m) (by omega)
  have hc : ((2 * m + 1).choose m : ℝ) ≤ (4 : ℝ) ^ m := by
    exact_mod_cast Nat.choose_middle_le_pow m
  have hcp : (0 : ℝ) < (2 * m + 1).choose m :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hl := Real.log_le_log hcp hc
  rw [Real.log_pow, log_four_eq_two_log_two] at hl
  have heq : m + 1 + m = 2 * m + 1 := by omega
  rw [heq] at h
  push_cast at h hl ⊢
  nlinarith

/-- The sharp elementary Chebyshev bound at every natural endpoint. -/
theorem psi_nat_le_mul_log_four (n : ℕ) :
    Chebyshev.psi (n : ℝ) ≤ n * Real.log 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n ≤ 1
      · rw [Chebyshev.psi_eq_zero_of_le_one (by exact_mod_cast hn)]
        positivity
      · have hn2 : 2 ≤ n := by omega
        let m := n / 2
        have hmn : m < n := Nat.div_lt_self (by omega) (by norm_num)
        have heven : n = 2 * m ∨ n = 2 * m + 1 := by dsimp [m]; omega
        rcases heven with hneven | hnodd
        · have h0 := ih m hmn
          have h1 := psi_even_le m
          rw [hneven]
          rw [log_four_eq_two_log_two] at h0 ⊢
          push_cast at h1 ⊢
          nlinarith
        · have hsmall : m + 1 < n := by omega
          have h0 := ih (m + 1) hsmall
          have h1 := psi_odd_le m
          rw [hnodd]
          rw [log_four_eq_two_log_two] at h0 ⊢
          push_cast at h0 h1 ⊢
          nlinarith

/-- A table-free global estimate for the Erdős divisor-density bound. -/
theorem psi_le_mul_log_four {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x ≤ x * Real.log 4 := by
  rw [Chebyshev.psi_eq_psi_coe_floor]
  exact (psi_nat_le_mul_log_four _).trans
    (mul_le_mul_of_nonneg_right (Nat.floor_le hx) (Real.log_nonneg (by norm_num)))

end LambertDigits.Rates
