import LambertDigits.Rates.MertensExplicit
import LambertDigits.Rates.FactorWeight
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Global logarithmic bounds for the finite Mertens product

The constants need not be sharp in `lem:ew`; their uniformity in
all natural cutoffs is retained explicitly.
-/

noncomputable section
open Finset Filter Real
open scoped Classical Topology

namespace LambertDigits.Primes.Shifted

/-- `lem:ew`: the lower Mertens bound follows already from the harmonic prefix.
-/
theorem log_le_primeEulerProduct {T : ℕ} (hT : 1 ≤ T) :
    Real.log (T : ℝ) ≤ LambertDigits.Rates.primeEulerProduct T := by
  have hlog : Real.log (T : ℝ) ≤ Real.log ((T : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)) (by linarith)
  have hh := log_add_one_le_harmonic T
  have he := LambertDigits.Rates.sum_factorWeight_div_le (y := 1) (by norm_num) (by norm_num) T
  simp only [LambertDigits.Rates.factorWeight, one_pow, LambertDigits.Rates.factorEulerProduct,
    LambertDigits.Rates.primeEulerProduct] at he ⊢
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    Nat.cast_add, Nat.cast_one, ← one_div, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at hh
  exact hlog.trans (hh.trans he)

/-- `lem:ew`: one uniform constant bounds every finite Mertens product.
-/
theorem exists_primeEulerProduct_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 2 ≤ T →
      LambertDigits.Rates.primeEulerProduct T ≤ C * Real.log (T : ℝ) := by
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (100 : ℝ)))
  let A : ℝ := ∑ n ∈ range N, LambertDigits.Rates.primeEulerProduct n
  have hA : 0 ≤ A := sum_nonneg fun n hn => (LambertDigits.Rates.primeEulerProduct_pos n).le
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨3 + A / Real.log 2, by positivity, ?_⟩
  intro T hT
  have hlT : Real.log (2 : ℝ) ≤ Real.log (T : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hT)
  by_cases hNT : N ≤ T
  · have hb := LambertDigits.Rates.primeEulerProduct_le_three_log (hN T hNT)
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith [div_nonneg hA hl2.le]) (le_trans hl2.le hlT))
  · have hTA : LambertDigits.Rates.primeEulerProduct T ≤ A :=
      single_le_sum (fun n hn => (LambertDigits.Rates.primeEulerProduct_pos n).le)
        (mem_range.mpr (lt_of_not_ge hNT))
    have hb : A ≤ A / Real.log 2 * Real.log (T : ℝ) := by
      calc
        A = A / Real.log 2 * Real.log 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlT (div_nonneg hA hl2.le)
    refine hTA.trans (hb.trans ?_)
    have hl0 := le_trans hl2.le hlT
    nlinarith

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.log_le_primeEulerProduct
#print axioms LambertDigits.Primes.Shifted.exists_primeEulerProduct_log_bound
