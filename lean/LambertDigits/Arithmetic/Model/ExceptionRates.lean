import LambertDigits.Arithmetic.Model.ParameterRatios

/-!
# Explicit threshold rates for the exceptional events

The caps and multiplicity cutoff are exactly the parameters (3.33).
Every limit below also has an explicit epsilon/threshold statement.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Arithmetic.Model

theorem exp_negative_quadratic_tendsto {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x : ℝ => exp (b * x - a * x ^ 2)) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun x => exp (-x))
  · exact Eventually.of_forall fun x => (exp_pos _).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop ((b + 1) / a)]
      with x hx0 hx
    apply exp_le_exp.mpr
    have hc : b + 1 ≤ a * x := by
      have h := (div_le_iff₀ ha).mp hx
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hx0]
  · exact tendsto_exp_neg_atTop_nhds_zero

namespace PaperParameter

theorem log_D_upper (Y : ℝ) : Real.log (D Y) ≤ Real.sqrt (nu Y) := by
  have hd0 : (0 : ℝ) < D Y := by exact_mod_cast D_pos Y
  have hd : (D Y : ℝ) ≤ exp (sqrt (nu Y)) := Nat.floor_le (exp_pos _).le
  simpa only [log_exp] using log_le_log hd0 hd

/-- Both the polynomial number of offsets and any prescribed power of
`lambda` are absorbed by the actual cap `ceil(nu²)`. -/
theorem cap_rate_tendsto {z : ℝ} (hz : 1 < z) (A C : ℝ) :
    Tendsto (fun Y => (lambda Y) ^ (A + 3) * z ^ (-(w Y : ℝ)) * exp (C * nu Y))
      atTop (𝓝 0) := by
  have hz0 : 0 < z := lt_trans zero_lt_one hz
  have hzlog : 0 < log z := log_pos hz
  apply squeeze_zero' (g := fun Y => exp ((A + 3 + C) * nu Y - log z * nu Y ^ 2))
  · filter_upwards [lambda_tendsto.eventually_gt_atTop 0] with Y hlambda
    exact mul_nonneg (mul_nonneg (rpow_nonneg hlambda.le _) (rpow_nonneg hz0.le _)) (exp_pos _).le
  · filter_upwards [lambda_tendsto.eventually_gt_atTop 0] with Y hlambda
    have hw : nu Y ^ 2 ≤ (w Y : ℝ) := Nat.le_ceil _
    rw [rpow_def_of_pos hlambda, rpow_def_of_pos hz0, ← exp_add, ← exp_add]
    apply exp_le_exp.mpr
    change nu Y * (A + 3) + log z * (-(w Y : ℝ)) + C * nu Y ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hw hzlog.le]
  · exact (exp_negative_quadratic_tendsto hzlog (A + 3 + C)).comp nu_tendsto

theorem log_D_div_m1_tendsto :
    Tendsto (fun Y => Real.log (D Y) / m1 Y) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun Y => (nu Y) ^ (-1 / 4 : ℝ))
  · filter_upwards [nu_tendsto.eventually_ge_atTop 0] with Y hν
    exact div_nonneg (log_nonneg (by exact_mod_cast D_pos Y)) (rpow_nonneg hν _)
  · filter_upwards [nu_tendsto.eventually_gt_atTop 0] with Y hν
    calc
      _ ≤ sqrt (nu Y) / m1 Y :=
        div_le_div_of_nonneg_right (log_D_upper Y) (rpow_nonneg hν.le _)
      _ = (nu Y) ^ (-1 / 4 : ℝ) := by
        rw [m1, sqrt_eq_rpow, ← rpow_sub hν]
        norm_num
  · have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp nu_tendsto
    simpa only [neg_div, Function.comp_def] using h

theorem one_add_log_D_div_m1_tendsto :
    Tendsto (fun Y => (1 + Real.log (D Y)) / m1 Y) atTop (𝓝 0) := by
  have hm : Tendsto (fun Y => 1 / m1 Y) atTop (𝓝 0) := by
    have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp nu_tendsto
    simpa only [m1, one_div, Function.comp_def] using! h.inv_tendsto_atTop
  simpa only [add_div, zero_add] using hm.add log_D_div_m1_tendsto

theorem B1_tail_nu_tendsto {z : ℝ} (hz : 1 < z) :
    Tendsto (fun Y => z ^ (-B1 Y) * nu Y) atTop (𝓝 0) := by
  have hz0 : 0 < z := lt_trans zero_lt_one hz
  have hzlog : 0 < log z := log_pos hz
  have hshift : Tendsto (fun Y => log (2 + nu Y)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_mono (fun Y => by linarith : ∀ Y, nu Y ≤ 2 + nu Y)
      nu_tendsto)
  apply squeeze_zero' (g := fun Y => exp (log (2 + nu Y) - log z * (log (2 + nu Y)) ^ 2))
  · filter_upwards [nu_tendsto.eventually_ge_atTop 0] with Y hν
    exact mul_nonneg (rpow_nonneg hz0.le _) hν
  · filter_upwards [nu_tendsto.eventually_ge_atTop 0] with Y hν
    have hbase : 0 < 2 + nu Y := by linarith
    calc
      z ^ (-B1 Y) * nu Y ≤ z ^ (-B1 Y) * (2 + nu Y) :=
        mul_le_mul_of_nonneg_left (by linarith) (rpow_nonneg hz0.le _)
      _ = exp (log (2 + nu Y) - log z * (log (2 + nu Y)) ^ 2) := by
        rw [rpow_def_of_pos hz0]
        calc
          _ = exp (log z * (-B1 Y)) * exp (log (2 + nu Y)) := by rw [exp_log hbase]
          _ = _ := by
            rw [← exp_add]
            congr 1
            unfold B1
            ring
  · simpa only [one_mul, Function.comp_def] using
      (exp_negative_quadratic_tendsto hzlog 1).comp hshift

theorem B1_tail_log_D_sq_tendsto {z : ℝ} (hz : 1 < z) :
    Tendsto (fun Y => z ^ (-B1 Y) * (Real.log (D Y)) ^ 2) atTop (𝓝 0) := by
  have hz0 : 0 ≤ z := by linarith
  apply squeeze_zero' (g := fun Y => z ^ (-B1 Y) * nu Y)
  · exact Eventually.of_forall fun Y => mul_nonneg (rpow_nonneg hz0 _) (sq_nonneg _)
  · filter_upwards [nu_tendsto.eventually_ge_atTop 0] with Y hν
    have hlog : 0 ≤ log (D Y) := log_nonneg (by exact_mod_cast D_pos Y)
    have hbound : log (D Y) ^ 2 ≤ nu Y := by
      nlinarith [log_D_upper Y, sqrt_nonneg (nu Y), sq_sqrt hν]
    exact mul_le_mul_of_nonneg_left hbound (rpow_nonneg hz0 _)
  · exact B1_tail_nu_tendsto hz

theorem B1_tail_one_add_log_D_sq_tendsto {z : ℝ} (hz : 1 < z) :
    Tendsto (fun Y => z ^ (-B1 Y) * (1 + Real.log (D Y)) ^ 2) atTop (𝓝 0) := by
  have hz0 : 0 ≤ z := by linarith
  apply squeeze_zero' (g := fun Y => 4 * (z ^ (-B1 Y) * log (D Y) ^ 2))
  · exact Eventually.of_forall fun Y => mul_nonneg (rpow_nonneg hz0 _) (sq_nonneg _)
  · filter_upwards [nu_tendsto.eventually_ge_atTop 16] with Y hν
    have hs : 4 ≤ sqrt (nu Y) := by
      nlinarith [sqrt_nonneg (nu Y), sq_sqrt (by linarith : 0 ≤ nu Y)]
    have hl : 1 ≤ log (D Y) := by linarith [log_D_lower Y hν]
    have hbound : (1 + log (D Y)) ^ 2 ≤ 4 * log (D Y) ^ 2 := by nlinarith
    have h := mul_le_mul_of_nonneg_left hbound (rpow_nonneg hz0 (-B1 Y))
    nlinarith
  · simpa only [mul_zero] using (B1_tail_log_D_sq_tendsto hz).const_mul 4

theorem exception_rate_threshold {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y → f Y ≤ ε := by
  obtain ⟨Y1, hY1⟩ := eventually_atTop.mp ((tendsto_order.mp hf).2 ε hε)
  refine ⟨max 1 Y1, le_max_left _ _, ?_⟩
  intro Y hY
  exact (hY1 Y ((le_max_right _ _).trans hY)).le

theorem cap_rate_threshold {z : ℝ} (hz : 1 < z) (A C ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      (lambda Y) ^ (A + 3) * z ^ (-(w Y : ℝ)) * exp (C * nu Y) ≤ ε :=
  exception_rate_threshold (cap_rate_tendsto hz A C) ε hε

theorem multiplicity_rate_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      (1 + Real.log (D Y)) / m1 Y ≤ ε :=
  exception_rate_threshold one_add_log_D_div_m1_tendsto ε hε

theorem small_part_rate_threshold {z : ℝ} (hz : 1 < z) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      z ^ (-B1 Y) * (1 + Real.log (D Y)) ^ 2 ≤ ε :=
  exception_rate_threshold (B1_tail_one_add_log_D_sq_tendsto hz) ε hε

#print axioms cap_rate_threshold
#print axioms multiplicity_rate_threshold
#print axioms small_part_rate_threshold

end PaperParameter
end LambertDigits.Arithmetic.Model
