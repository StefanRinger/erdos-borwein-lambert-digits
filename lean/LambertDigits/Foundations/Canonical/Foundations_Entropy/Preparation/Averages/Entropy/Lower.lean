import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Basic

/-! # Entropy lower bounds from uniform atom bounds

The smoothed code in Proposition has every atom bounded by a constant times
the uniform mass. Its Shannon entropy is therefore at least its min-entropy.
-/

open Finset Real

namespace LambertDigits.Averages.Sample

variable {ι α : Type*} [DecidableEq α] (S : Sample ι)

/-- A uniform upper bound on every atom gives the min-entropy lower bound
used in Proposition.
-/
theorem H_ge_neg_logb_of_law_le (X : ι → α) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ a, S.law X a ≤ C) : -logb 2 C ≤ S.H X := by
  rw [logb, ← neg_div, div_le_iff₀ log_two_pos', S.H_mul_log_two_eq_sum]
  calc -log C = ∑ i ∈ S.s, S.w i * (-log C) := by rw [← sum_mul, S.sum_w, one_mul]
    _ ≤ ∑ i ∈ S.s, S.w i * (-log (S.law X (X i))) := by
      refine sum_le_sum fun i hi => ?_
      rcases (S.w_nonneg i hi).eq_or_lt with hwi | hwi
      · rw [← hwi, zero_mul, zero_mul]
      · have hpos : 0 < S.law X (X i) := hwi.trans_le (S.w_le_law X hi)
        exact mul_le_mul_of_nonneg_left
          (neg_le_neg ((log_le_log_iff hpos hC).mpr (hbound (X i)))) hwi.le

/-- A law with atoms at most `11/(8s₀^T)` has entropy at least `T log₂ s₀ - 1`.
-/
theorem H_ge_logb_pow_sub_one_of_law_le (X : ι → α) {s₀ T : ℕ} (hs₀ : 0 < s₀)
    (hbound : ∀ a, S.law X a ≤ (11 / 8 : ℝ) / (s₀ : ℝ) ^ T) :
    T * logb 2 s₀ - 1 ≤ S.H X := by
  have hs : (0 : ℝ) < s₀ := by exact_mod_cast hs₀
  have h := S.H_ge_neg_logb_of_law_le X (by positivity) hbound
  have hlog : logb 2 (11 / 8 : ℝ) ≤ 1 := by
    rw [logb, div_le_iff₀ log_two_pos', one_mul]
    exact log_le_log (by norm_num) (by norm_num)
  rw [logb_div (by norm_num) (pow_ne_zero _ hs.ne'), logb_pow] at h
  linarith

end LambertDigits.Averages.Sample
