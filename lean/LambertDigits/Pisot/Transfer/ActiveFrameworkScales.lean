import LambertDigits.Pisot.Transfer.ActiveModelRates

/-! # The remaining scalar hypotheses of the measurable entropy frame -/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Pisot.Transfer

theorem active_mass_div_y_tendsto (f : ℕ → ℤ) :
    Tendsto (fun Y : ℝ => activeMass f Y / Y) atTop (𝓝 0) := by
  have hmajor := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 2
  simp only [mul_zero] at hmajor
  apply squeeze_zero' _ _ hmajor
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact div_nonneg (by linarith [active_mass_ge_two f Y]) hY.le
  · filter_upwards [eventually_active_mass_le_two_log_log f, eventually_ge_atTop (1 : ℝ)]
      with Y hA hY
    have hlog := Real.log_le_self (Real.log_nonneg hY)
    have hh := div_le_div_of_nonneg_right (show activeMass f Y ≤ 2 * Real.log Y by linarith)
      (by linarith : 0 ≤ Y)
    simpa only [mul_div_assoc, id_eq] using hh

theorem active_ell_div_y_tendsto {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y : ℝ => (activeEll f Y : ℝ) / Y) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (active_mass_div_y_tendsto f)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact div_nonneg (Nat.cast_nonneg _) hY.le
  · filter_upwards [eventually_active_length_le_mass (c := 1) (by norm_num) hdiv,
      eventually_gt_atTop (0 : ℝ)] with Y hlen hY
    have hle : (activeEll f Y : ℝ) ≤ activeMass f Y := by
      push_cast at hlen
      linarith [Nat.cast_nonneg (α := ℝ) (activeH f 1 Y)]
    exact div_le_div_of_nonneg_right hle hY.le

theorem active_d_div_n_tendsto (f : ℕ → ℤ) :
    Tendsto (fun Y : ℝ => (activeD f Y : ℝ) / activeN f Y) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  have hD : (activeD f Y : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (active_d_pos f Y)
  unfold activeN
  field_simp [hD, hY.ne']

theorem active_modulus_plus_d_div_n_tendsto {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y : ℝ =>
      ((LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) : ℝ) + (activeD f Y : ℝ)) / activeN f Y)
      atTop (𝓝 0) := by
  simpa only [add_div, add_zero] using
    (active_modulus_div_n_tendsto hdiv).add (active_d_div_n_tendsto f)

theorem active_sieve_error_tendsto {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => 4 / activeMass f Y ^ (4 : ℕ)) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, inv_pow, Function.comp_def,
    zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero] using
    ((tendsto_inv_atTop_zero.comp (active_mass_tendsto_at_top hdiv)).pow 4).const_mul 4

#print axioms active_ell_div_y_tendsto
#print axioms active_modulus_plus_d_div_n_tendsto
#print axioms active_sieve_error_tendsto

end LambertDigits.Pisot.Transfer
