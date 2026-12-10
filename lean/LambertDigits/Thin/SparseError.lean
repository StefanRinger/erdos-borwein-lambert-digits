import LambertDigits.Thin.SparseAsymptotics
import LambertDigits.Thin.SparseWeightTail
import LambertDigits.Thin.DivisorBound

/-!
# The three error majorants tend to zero

The negative exponents are those of the paper: -7/10, -7/100, and -17/10.
The finite counting still needed is not assumed here; this file only
combines the analytic majorants already proved with the actual parameters.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

theorem logb_four_le_log {b : ℕ} (hb : 2 ≤ b) :
    0 ≤ Real.logb 2 (4 * (b : ℝ)) ∧
      Real.logb 2 (4 * (b : ℝ)) ≤ (3 / Real.log 2) * Real.log (b : ℝ) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogb : Real.log (2 : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by norm_num) (Nat.cast_le.mpr hb)
  constructor
  · apply Real.logb_nonneg (by norm_num)
    have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  · rw [Real.logb, Real.log_mul (by norm_num) hb0.ne',
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    apply (div_le_iff₀ hlog2).mpr
    field_simp
    nlinarith

theorem logb_four_mul_cutoff_le_log {b : ℕ} (hb : 2 ≤ b) :
    0 ≤ Real.logb 2 (4 * (b : ℝ) * sparseSmallPrimeCutoff b) ∧
      Real.logb 2 (4 * (b : ℝ) * sparseSmallPrimeCutoff b) ≤
        (5 / Real.log 2) * Real.log (b : ℝ) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hz := (sparseSmallPrimeCutoff_bounds (show 1 ≤ b by omega)).1
  have hz0 : (0 : ℝ) < sparseSmallPrimeCutoff b := by exact_mod_cast hz
  have hlogz := sparseSmallPrimeCutoff_log_le hb
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogb : Real.log (2 : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by norm_num) (Nat.cast_le.mpr hb)
  constructor
  · apply Real.logb_nonneg (by norm_num)
    have hbR : (2 : ℝ) ≤ b := Nat.cast_le.mpr hb
    have hzR : (1 : ℝ) ≤ sparseSmallPrimeCutoff b := by exact_mod_cast hz
    nlinarith
  · rw [Real.logb, Real.log_mul (by positivity) hz0.ne',
      Real.log_mul (by norm_num) hb0.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    apply (div_le_iff₀ hlog2).mpr
    field_simp
    nlinarith

theorem sparse_main_error_tendsto_zero {B : ℕ} (hB : 2 ≤ B) (q : ℕ)
    {c : ℕ → ℤ} (hinf : Set.Infinite {a : ℕ | c a ≠ 0})
    (hS : HasSparseSupport {a : ℕ | c a ≠ 0}) :
    Tendsto (fun K : ℕ => (residualWindowLength B q c K : ℝ) *
      (residualMinimum c K : ℝ) ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * (residualMinimum c K : ℝ))) ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_residualWindowLength_bound hB q hinf hS
  have hb : Tendsto (fun K : ℕ => (residualMinimum c K : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (residualMinimum_tendsto hinf)
  have hdecay := ((polylog_decay_tendsto_zero (by norm_num : (0 : ℝ) < 7 / 10) 3).comp hb).const_mul
    (C * (3 / Real.log 2) ^ 2)
  simp only [mul_zero] at hdecay
  apply squeeze_zero' (Eventually.of_forall (fun K => by positivity)) _ hdecay
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
  let b := residualMinimum c K
  have hbK : K < b := residualMinimum_gt hinf K
  have hb2 : 2 ≤ b := by omega
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hL := hbound K hK
  obtain ⟨hlog0, hlog⟩ := logb_four_le_log hb2
  have heq : (b : ℝ) ^ ((1 : ℝ) / 5) * (b : ℝ) ^ (-(9 : ℝ) / 10) =
      (b : ℝ) ^ (-(7 : ℝ) / 10) := by
    rw [← Real.rpow_add hb0]
    congr 1
    norm_num
  change _ ≤ (C * (3 / Real.log 2) ^ 2) * ((b : ℝ) ^ (-(7 / 10 : ℝ)) * Real.log (b : ℝ) ^ 3)
  calc
    _ ≤ (C * (b : ℝ) ^ ((1 : ℝ) / 5) * Real.log (b : ℝ)) *
        (b : ℝ) ^ (-(9 : ℝ) / 10) * ((3 / Real.log 2) * Real.log (b : ℝ)) ^ 2 := by
      gcongr
    _ = (C * (3 / Real.log 2) ^ 2) *
        ((b : ℝ) ^ ((1 : ℝ) / 5) * (b : ℝ) ^ (-(9 : ℝ) / 10)) * Real.log (b : ℝ) ^ 3 := by ring
    _ = _ := by rw [heq]; ring

theorem sparse_quotient_error_tendsto_zero {c : ℕ → ℤ}
    (hinf : Set.Infinite {a : ℕ | c a ≠ 0}) :
    Tendsto (fun K : ℕ => ((residualMinimum c K).divisors.card : ℝ) *
      (residualMinimum c K : ℝ) ^ ((1 : ℝ) / 10) *
      (sparseSmallPrimeCutoff (residualMinimum c K) : ℝ) ^ (-(9 : ℝ) / 10) *
      (Real.logb 2 (4 * (residualMinimum c K : ℝ) * sparseSmallPrimeCutoff (residualMinimum c K))) ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hτ⟩ := divisor_count_le_rpow_one_hundredth
  have hb : Tendsto (fun K : ℕ => (residualMinimum c K : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (residualMinimum_tendsto hinf)
  have hdecay := ((polylog_decay_tendsto_zero (by norm_num : (0 : ℝ) < 7 / 100) 2).comp hb).const_mul
    (C * (5 / Real.log 2) ^ 2)
  simp only [mul_zero] at hdecay
  apply squeeze_zero' (Eventually.of_forall (fun K => by positivity)) _ hdecay
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
  let b := residualMinimum c K
  let z := sparseSmallPrimeCutoff b
  have hbK : K < b := residualMinimum_gt hinf K
  have hb2 : 2 ≤ b := by omega
  have hb1 : 1 ≤ b := by omega
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hτb := hτ b hb1
  obtain ⟨hz, hzlo, hzhi⟩ := sparseSmallPrimeCutoff_bounds hb1
  obtain ⟨hlog0, hlog⟩ := logb_four_mul_cutoff_le_log hb2
  have hzpow : (z : ℝ) ^ (-(9 : ℝ) / 10) ≤ (b : ℝ) ^ (-(9 : ℝ) / 50) := by
    have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hb0 ((1 : ℝ) / 5)) hzlo
      (by norm_num : -(9 : ℝ) / 10 ≤ 0)
    rw [← Real.rpow_mul hb0.le] at h
    norm_num at h
    simpa only [z, neg_div] using h
  have heq : (b : ℝ) ^ ((1 : ℝ) / 100) * (b : ℝ) ^ ((1 : ℝ) / 10) *
      (b : ℝ) ^ (-(9 : ℝ) / 50) = (b : ℝ) ^ (-(7 : ℝ) / 100) := by
    rw [← Real.rpow_add hb0, ← Real.rpow_add hb0]
    congr 1
    norm_num
  change _ ≤ (C * (5 / Real.log 2) ^ 2) * ((b : ℝ) ^ (-(7 / 100 : ℝ)) * Real.log (b : ℝ) ^ 2)
  calc
    _ ≤ (C * (b : ℝ) ^ ((1 : ℝ) / 100)) * (b : ℝ) ^ ((1 : ℝ) / 10) *
        (b : ℝ) ^ (-(9 : ℝ) / 50) * ((5 / Real.log 2) * Real.log (b : ℝ)) ^ 2 := by
      gcongr
    _ = (C * (5 / Real.log 2) ^ 2) *
        ((b : ℝ) ^ ((1 : ℝ) / 100) * (b : ℝ) ^ ((1 : ℝ) / 10) *
          (b : ℝ) ^ (-(9 : ℝ) / 50)) * Real.log (b : ℝ) ^ 2 := by ring
    _ = _ := by rw [heq]; ring

theorem sparse_endpoint_error_tendsto_zero {B : ℕ} (hB : 2 ≤ B) (q : ℕ)
    {c : ℕ → ℤ} (hinf : Set.Infinite {a : ℕ | c a ≠ 0}) :
    Tendsto (fun K : ℕ => (2 * (residualWindowLength B q c K : ℝ) + 2) *
      (residualScale c K : ℝ) ^ (-(17 : ℝ) / 10)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_sparseWindowLength_le_log_scale hB q (reciprocalCoeffMass_nonneg c)
  have hR : Tendsto (fun K : ℕ => (residualScale c K : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (sparseScale_residual_tendsto hinf)
  have h₁ := ((polylog_decay_tendsto_zero (by norm_num : (0 : ℝ) < 17 / 10) 1).comp hR).const_mul (2 * C)
  have h₀ := ((polylog_decay_tendsto_zero (by norm_num : (0 : ℝ) < 17 / 10) 0).comp hR).const_mul 2
  have hdecay := h₁.add h₀
  simp only [mul_zero, add_zero, pow_one, pow_zero, mul_one] at hdecay
  apply squeeze_zero' (Eventually.of_forall (fun K => by positivity)) _ hdecay
  apply Eventually.of_forall
  intro K
  have hL := hbound (residualMinimum c K) (supportLcm c K) (residualPrimeProduct c K)
    (residualMinimum_pos hinf K) (supportLcm_pos c K) (smallPrimeProduct_pos _)
  change (residualWindowLength B q c K : ℝ) ≤ C * Real.log (residualScale c K : ℝ) at hL
  have hmul := mul_le_mul_of_nonneg_right (show 2 * (residualWindowLength B q c K : ℝ) + 2 ≤
      2 * C * Real.log (residualScale c K : ℝ) + 2 by linarith) (show 0 ≤
        (residualScale c K : ℝ) ^ (-(17 : ℝ) / 10) by positivity)
  calc
    _ ≤ (2 * C * Real.log (residualScale c K : ℝ) + 2) *
        (residualScale c K : ℝ) ^ (-(17 : ℝ) / 10) := hmul
    _ = _ := by simp only [Function.comp_apply, neg_div]; ring

end LambertDigits.Thin
