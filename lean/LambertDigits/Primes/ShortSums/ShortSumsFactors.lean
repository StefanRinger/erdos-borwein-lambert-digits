import LambertDigits.Primes.ShortSums.ShortSumsPowers
import LambertDigits.Primes.ShortSums.TaylorNormalization

/-! # Elementary bounds for the four Diophantine factors -/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

theorem short_sums_korobov_factor_nonneg {k : ℕ} (m r s : ℕ) (γ : Fin k → ℝ) (j : Fin k) :
    0 ≤ korobovFactor m r s γ j := by
  unfold korobovFactor
  positivity

theorem korobov_factor_le_trivial {k : ℕ} (m r s : ℕ) (γ : Fin k → ℝ) (j : Fin k) :
    korobovFactor m r s γ j ≤ 2 * (s : ℝ) * (m : ℝ) ^ (j.val + 1) := min_le_left _ _

theorem korobov_factor_le_normalized {k m r s : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (γ : Fin k → ℝ) (j : Fin k) (hγ : γ j ≠ 0) :
    korobovFactor m r s γ j ≤
      (2 * (s : ℝ) * (m : ℝ) ^ (j.val + 1)) *
        (1 / (2 * (r : ℝ) * (m : ℝ) ^ (j.val + 1)) + |γ j| / 2 +
          1 / ((r : ℝ) * (s : ℝ) * ((m : ℝ) ^ (j.val + 1)) ^ (2 : ℕ) * |γ j|) +
          1 / ((s : ℝ) * (m : ℝ) ^ (j.val + 1))) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hg0 : |γ j| ≠ 0 := abs_ne_zero.mpr hγ
  apply (min_le_right _ _).trans_eq
  field_simp
  <;> ring

/-- After removing favorable factors r,s, only
`2/m^d + t/v^d + 8d v^d/(m^(2d)t)` remains.
The intentionally coarse bound preserves all powers. -/
theorem korobov_factor_taylor_le_elementary {k m r s : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 1 ≤ s)
    {t v : ℝ} (ht : 0 < t) (hv : 0 < v) (j : Fin k) :
    korobovFactor m r s (taylorGamma k t v) j ≤
      (2 * (s : ℝ) * (m : ℝ) ^ (j.val + 1)) *
        (2 / (m : ℝ) ^ (j.val + 1) + t / v ^ (j.val + 1) +
          8 * ((j.val + 1 : ℕ) : ℝ) * v ^ (j.val + 1) /
            (((m : ℝ) ^ (j.val + 1)) ^ (2 : ℕ) * t)) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hdR : (1 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le j.val))
  have hmpos : 0 < (m : ℝ) ^ (j.val + 1) := pow_pos (by linarith) _
  have hvpos : 0 < v ^ (j.val + 1) := pow_pos hv _
  have hpi1 : (1 : ℝ) ≤ Real.pi := (by linarith [Real.pi_gt_three])
  have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
  have hg := abs_taylorGamma t hv j
  rw [abs_of_pos ht] at hg
  have hbase := korobov_factor_le_normalized hm hr hs (taylorGamma k t v) j
    (taylorGamma_ne_zero (ne_of_gt ht) hv j)
  rw [hg] at hbase
  apply hbase.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 : 1 / (2 * (r : ℝ) * (m : ℝ) ^ (j.val + 1)) ≤
      1 / (m : ℝ) ^ (j.val + 1) := by
    apply one_div_le_one_div_of_le hmpos
    nlinarith
  have h4 : 1 / ((s : ℝ) * (m : ℝ) ^ (j.val + 1)) ≤
      1 / (m : ℝ) ^ (j.val + 1) := by
    apply one_div_le_one_div_of_le hmpos
    nlinarith
  have h2 : (t / (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) * v ^ (j.val + 1))) / 2 ≤
      t / v ^ (j.val + 1) := by
    rw [div_div]
    apply div_le_div_of_nonneg_left ht.le hvpos
    have hh : 1 ≤ 4 * Real.pi * ((j.val + 1 : ℕ) : ℝ) := by nlinarith
    nlinarith
  have h3 : 1 / ((r : ℝ) * (s : ℝ) * ((m : ℝ) ^ (j.val + 1)) ^ (2 : ℕ) *
      (t / (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) * v ^ (j.val + 1)))) ≤
        8 * ((j.val + 1 : ℕ) : ℝ) * v ^ (j.val + 1) /
          (((m : ℝ) ^ (j.val + 1)) ^ (2 : ℕ) * t) := by
    have heq : 1 / ((r : ℝ) * (s : ℝ) * ((m : ℝ) ^ (j.val + 1)) ^ (2 : ℕ) *
        (t / (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) * v ^ (j.val + 1)))) =
        (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r : ℝ) * (s : ℝ))) *
          (v ^ (j.val + 1) / (((m : ℝ) ^ (j.val + 1)) ^ (2 : ℕ) * t)) := by
      field_simp
      <;> ring
    rw [heq]
    have hrs : 1 ≤ (r : ℝ) * (s : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hrR) (sub_nonneg.mpr hsR)]
    have hc : 2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r : ℝ) * (s : ℝ)) ≤
        8 * ((j.val + 1 : ℕ) : ℝ) := by
      apply (div_le_self (by positivity) hrs).trans
      nlinarith
    have hh := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ v ^ (j.val + 1) / (((m : ℝ) ^ (j.val + 1)) ^ (2 : ℕ) * t) by positivity)
    simpa only [mul_div_assoc] using hh
  have htwo : 2 / (m : ℝ) ^ (j.val + 1) =
      1 / (m : ℝ) ^ (j.val + 1) + 1 / (m : ℝ) ^ (j.val + 1) := by ring
  rw [htwo]
  linarith

#print axioms korobov_factor_le_normalized
#print axioms korobov_factor_taylor_le_elementary

end LambertDigits.Primes.ShortSums
