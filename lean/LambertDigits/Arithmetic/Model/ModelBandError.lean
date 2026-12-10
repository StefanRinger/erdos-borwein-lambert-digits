import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic error control of the Bonferroni bands

The factorial bound gives a geometric
majorant with ratio 1/4 for kᵢ=k₀+2i and 2m≤k₀. The finite band
sum is controlled by 4/3; k₀!≥(k₀/e)^k₀ is then used. The two
small exponential estimates in the Hooley conclusion are included.

These are unconditional elementary auxiliary facts for the arithmetic sieve.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Arithmetic.Model.ModelBandError

theorem factorial_band_lower (k i : ℕ) :
    k.factorial * k ^ (2 * i) ≤ (k + 2 * i).factorial := by
  simpa using Nat.factorial_mul_pow_sub_le_factorial (Nat.le_add_right k (2 * i))

theorem factorial_band_lower_real (k i : ℕ) :
    (k.factorial : ℝ) * (k : ℝ) ^ (2 * i) ≤ ((k + 2 * i).factorial : ℝ) := by
  exact_mod_cast factorial_band_lower k i

/-- The coarse e-factorial bound follows from a single summand of exp k. -/
theorem factorial_e_lower (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h' := (div_le_iff₀ hf).mp h
  have he : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    simpa using Real.exp_nat_mul 1 k
  rw [he] at h'
  rw [div_pow]
  exact (div_le_iff₀ (pow_pos (Real.exp_pos 1) k)).mpr (by nlinarith)

theorem band_ratio_le_half {m k : ℕ} (hk : 0 < k) (hmk : 2 * m ≤ k) :
    (m : ℝ) / k ≤ 1 / 2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hmR : 2 * (m : ℝ) ≤ k := by exact_mod_cast hmk
  exact (div_le_iff₀ hkR).mpr (by linarith)

/-- The exact geometric majorant for each individual band. -/
theorem band_term_le_geometric {m k : ℕ} (hk : 0 < k) (hmk : 2 * m ≤ k)
    (i : ℕ) :
    (m : ℝ) ^ (k + 2 * i) / ((k + 2 * i).factorial : ℝ) ≤
      ((m : ℝ) ^ k / (k.factorial : ℝ)) * (1 / 4 : ℝ) ^ i := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hr0 : 0 ≤ (m : ℝ) / k := div_nonneg (Nat.cast_nonneg m) hkR.le
  have hr := pow_le_pow_left₀ hr0 (band_ratio_le_half hk hmk) (2 * i)
  have hquarter : (1 / 2 : ℝ) ^ (2 * i) = (1 / 4 : ℝ) ^ i := by
    rw [pow_mul]
    norm_num
  rw [hquarter] at hr
  calc
    _ ≤ (m : ℝ) ^ (k + 2 * i) / ((k.factorial : ℝ) * (k : ℝ) ^ (2 * i)) :=
      div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg m) _)
        (mul_pos hf (pow_pos hkR _)) (factorial_band_lower_real k i)
    _ = ((m : ℝ) ^ k / (k.factorial : ℝ)) * ((m : ℝ) / k) ^ (2 * i) := by
      rw [pow_add, div_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

theorem quarter_geometric_hasSum :
    HasSum (fun i : ℕ => (1 / 4 : ℝ) ^ i) (4 / 3 : ℝ) := by
  have h := hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 4 : ℝ)| < 1)
  have he : (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 := by norm_num
  rwa [he] at h

/-- Valid for every finite selection of bands, in particular i≤K. -/
theorem band_sum_le_factorial {m k : ℕ} (hk : 0 < k) (hmk : 2 * m ≤ k)
    (s : Finset ℕ) :
    (∑ i ∈ s, (m : ℝ) ^ (k + 2 * i) / ((k + 2 * i).factorial : ℝ)) ≤
      (4 / 3 : ℝ) * (m : ℝ) ^ k / (k.factorial : ℝ) := by
  have hgeom := quarter_geometric_hasSum.summable.sum_le_tsum s (fun i _ => by positivity)
  rw [quarter_geometric_hasSum.tsum_eq] at hgeom
  calc
    _ ≤ ∑ i ∈ s, ((m : ℝ) ^ k / (k.factorial : ℝ)) * (1 / 4 : ℝ) ^ i :=
      Finset.sum_le_sum (fun i _ => band_term_le_geometric hk hmk i)
    _ = ((m : ℝ) ^ k / (k.factorial : ℝ)) * ∑ i ∈ s, (1 / 4 : ℝ) ^ i := by
      rw [Finset.mul_sum]
    _ ≤ ((m : ℝ) ^ k / (k.factorial : ℝ)) * (4 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = _ := by ring

theorem pow_div_factorial_le_e_ratio (m k : ℕ) (hk : 0 < k) :
    (m : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 * m / k) ^ k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  calc
    _ ≤ (m : ℝ) ^ k / ((k : ℝ) / Real.exp 1) ^ k :=
      div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg m) _)
        (pow_pos (div_pos hkR (Real.exp_pos 1)) _) (factorial_e_lower k)
    _ = _ := by
      rw [← div_pow]
      congr 1
      field_simp

/-- The positive band errors εᵢ named in the paper. -/
def bandError (m k i : ℕ) : ℝ :=
  Real.exp (2 * (m : ℝ)) * (m : ℝ) ^ (k + 2 * i) / ((k + 2 * i).factorial : ℝ)

theorem band_error_nonneg (m k i : ℕ) : 0 ≤ bandError m k i := by
  unfold bandError
  positivity

/-- The literal 4/3 bound from appendix lines 299–301. -/
theorem band_error_sum_le {m k : ℕ} (hk : 0 < k) (hmk : 2 * m ≤ k)
    (s : Finset ℕ) :
    (∑ i ∈ s, bandError m k i) ≤
      (4 / 3 : ℝ) * Real.exp (2 * (m : ℝ)) * (Real.exp 1 * m / k) ^ k := by
  have hsum := band_sum_le_factorial hk hmk s
  have hbase := pow_div_factorial_le_e_ratio m k hk
  have hbase' := mul_le_mul_of_nonneg_left hbase (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have hscaled :
      (∑ i ∈ s, (m : ℝ) ^ (k + 2 * i) / ((k + 2 * i).factorial : ℝ)) ≤
        (4 / 3 : ℝ) * (Real.exp 1 * m / k) ^ k :=
    hsum.trans (by simpa only [mul_div_assoc] using hbase')
  have hall := mul_le_mul_of_nonneg_left hscaled
    (Real.exp_nonneg (2 * (m : ℝ)))
  simpa only [bandError, Finset.mul_sum, div_eq_mul_inv, mul_assoc, mul_left_comm,
    mul_comm] using hall

theorem band_error_sum_range_le {m k : ℕ} (hm : 0 < m) (hmk : 2 * m ≤ k)
    (K : ℕ) :
    (∑ i ∈ Finset.range (K + 1), bandError m k i) ≤
      (4 / 3 : ℝ) * Real.exp (2 * (m : ℝ)) * (Real.exp 1 * m / k) ^ k :=
  band_error_sum_le (by omega) hmk _

/-- The first small exponential estimate in the Hooley conclusion. -/
theorem exp_third_le_one_add_half {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.exp (ε / 3) ≤ 1 + ε / 2 := by
  have hd : 0 < 1 - ε / 3 := by linarith
  calc
    _ ≤ 1 / (1 - ε / 3) :=
      Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith)
    _ ≤ _ := (div_le_iff₀ hd).mpr (by nlinarith [mul_nonneg hε0 (sub_nonneg.mpr hε1)])

theorem exp_one_third_le_three_halves : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
  have h := exp_third_le_one_add_half (ε := 1) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

/-- The second estimate does not even require an upper bound on ε. -/
theorem third_mul_exp_one_third_le_half {ε : ℝ} (hε0 : 0 ≤ ε) :
    (ε / 3) * Real.exp (1 / 3 : ℝ) ≤ ε / 2 := by
  have h := mul_le_mul_of_nonneg_left exp_one_third_le_three_halves
    (div_nonneg hε0 (by norm_num : (0 : ℝ) ≤ 3))
  nlinarith

#print axioms factorial_e_lower
#print axioms band_term_le_geometric
#print axioms band_error_sum_le
#print axioms exp_third_le_one_add_half
#print axioms third_mul_exp_one_third_le_half

end LambertDigits.Arithmetic.Model.ModelBandError
