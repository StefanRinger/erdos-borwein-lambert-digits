import LambertDigits.Primes.ShortSums.WeightedSums
import LambertDigits.Primes.ShortSums.CubicMaximum
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Weighted dyadic blocks up to the Hurwitz truncation height -/

noncomputable section
open Finset Complex
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- Below the height, only the explicitly supplied partial-sum bound is used. -/
theorem norm_sum_power_term_vinogradov {N R : ℕ} (hN : 2 ≤ N) (hNR : N ≤ R)
    {u σ t c C : ℝ} (hu : 0 < u) (hσ : 0 ≤ σ) (ht : 3 ≤ |t|)
    (hc : 0 < c) (hC : 0 < C)
    (hpartial : ∀ r ∈ Icc N R, ‖∑ n ∈ Ioc N r, logPhase u t n‖ ≤
      C * (N : ℝ) * Real.exp
        (-c * (Real.log (N : ℝ)) ^ (3 : ℕ) / (Real.log |t|) ^ (2 : ℕ))) :
    ‖∑ n ∈ Ioc N R, powerTerm u σ t n‖ ≤
      C * Real.exp ((1 + 1 / c) * (max 0 (1 - σ)) ^ (3 / 2 : ℝ) * Real.log |t|) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hv : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hT : 0 < Real.log |t| := Real.log_pos (by linarith)
  have hη : 0 ≤ max 0 (1 - σ) := le_max_left _ _
  have hb := norm_sum_power_term_le (by omega : 1 ≤ N) hNR hu hσ
    (by positivity : 0 ≤ C * (N : ℝ) * Real.exp
      (-c * (Real.log (N : ℝ)) ^ (3 : ℕ) / (Real.log |t|) ^ (2 : ℕ))) hpartial
  calc
    _ ≤ _ := hb
    _ = C * Real.exp ((1 - σ) * Real.log (N : ℝ) -
        c * (Real.log (N : ℝ)) ^ (3 : ℕ) / (Real.log |t|) ^ (2 : ℕ)) := by
      rw [Real.rpow_def_of_pos hN0]
      calc
        _ = C * (Real.exp (Real.log (N : ℝ) * (-σ)) * Real.exp (Real.log (N : ℝ)) *
            Real.exp (-c * (Real.log (N : ℝ)) ^ (3 : ℕ) / (Real.log |t|) ^ (2 : ℕ))) := by
          rw [Real.exp_log hN0]
          ring
        _ = _ := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
    _ ≤ C * Real.exp ((max 0 (1 - σ)) * Real.log (N : ℝ) -
        c * (Real.log (N : ℝ)) ^ (3 : ℕ) / (Real.log |t|) ^ (2 : ℕ)) := by
      gcongr
      exact le_max_right _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact Real.exp_le_exp.mpr (cubic_maximum hη hv hT hc)

/-- Above the height, the unconditional first derivative test and σ≥1/2 suffice. -/
theorem norm_sum_power_term_large_indices {N R : ℕ}
    (hN : 3 ≤ N) (hNR : N ≤ R) (hR : R ≤ 2 * N)
    {u σ t : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) (hσ : (1 / 2 : ℝ) ≤ σ)
    (ht : 3 ≤ |t|) (htN : |t| ≤ (N : ℝ))
    (hRceil : R ≤ Nat.ceil (|t| ^ (2 : ℕ))) :
    ‖∑ n ∈ Ioc N R, powerTerm u σ t n‖ ≤ 100 := by
  have ht0 : 0 < |t| := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpartial : ∀ r ∈ Icc N R, ‖∑ n ∈ Ioc N r, logPhase u t n‖ ≤ 48 * (N : ℝ) / |t| := by
    intro r hr
    obtain ⟨hrlo, hrhi⟩ := Finset.mem_Icc.mp hr
    exact norm_sum_log_phase_large_indices N r hN hrlo (hrhi.trans hR) hu hu₁ ht0 htN
  have hb := norm_sum_power_term_le (by omega : 1 ≤ N) hNR hu (by linarith : 0 ≤ σ)
    (by positivity : 0 ≤ 48 * (N : ℝ) / |t|) hpartial
  have hNceil : (N : ℝ) ≤ Nat.ceil (|t| ^ (2 : ℕ)) := by
    exact_mod_cast hNR.trans hRceil
  have hNτ : (N : ℝ) ≤ |t| ^ (2 : ℕ) + 1 :=
    hNceil.trans (Nat.ceil_lt_add_one (sq_nonneg |t|)).le
  have hpow : (N : ℝ) ^ (1 - σ) ≤ 2 * |t| := by
    calc
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = Real.sqrt (N : ℝ) := (Real.sqrt_eq_rpow _).symm
      _ ≤ _ := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have heq : (N : ℝ) ^ (-σ) * (N : ℝ) = (N : ℝ) ^ (1 - σ) := by
    rw [show (1 - σ : ℝ) = -σ + 1 by ring, Real.rpow_add hN0, Real.rpow_one]
  calc
    _ ≤ _ := hb
    _ = 48 * (N : ℝ) ^ (1 - σ) / |t| := by rw [← heq]; ring
    _ ≤ 48 * (2 * |t|) / |t| := by gcongr
    _ = 96 := by field_simp; ring
    _ ≤ 100 := by norm_num

#print axioms norm_sum_power_term_vinogradov
#print axioms norm_sum_power_term_large_indices

end LambertDigits.Primes.ShortSums
