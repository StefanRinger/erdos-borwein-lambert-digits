import LambertDigits.Pisot.Transfer.ActiveModelParameter

/-! # Uniform rates of the actual modulus relative to the active sample -/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Pisot.Transfer

theorem eventually_active_modulus_sqrt {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop,
      8 * (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) : ℝ) ≤ Real.sqrt (activeN f Y) := by
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
    (active_n_tendsto hdiv)
  filter_upwards [eventually_active_modulus_le hdiv, hpow.eventually_ge_atTop 8,
    eventually_gt_atTop (0 : ℝ)] with Y hQ hpowY hY
  have hN0 := active_n_pos f hY
  calc
    _ ≤ 8 * activeN f Y ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_left hQ (by norm_num)
    _ ≤ activeN f Y ^ (3 / 8 : ℝ) * activeN f Y ^ (1 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_right hpowY (Real.rpow_pos_of_pos hN0 _).le
    _ = Real.sqrt (activeN f Y) := by
      rw [← Real.rpow_add hN0, Real.sqrt_eq_rpow]
      norm_num

theorem eventually_four_active_modulus_le {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, 4 * (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) : ℝ) ≤ activeN f Y := by
  filter_upwards [eventually_active_modulus_sqrt hdiv,
    (active_n_tendsto hdiv).eventually_ge_atTop 1] with Y hQ hN
  have hs := Real.sqrt_le_self_iff.mpr (Or.inr hN)
  have hQ0 : (0 : ℝ) ≤ LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) := Nat.cast_nonneg _
  linarith

theorem active_modulus_div_n_tendsto {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) : ℝ) / activeN f Y)
      atTop (𝓝 0) := by
  have hpow := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp
    (active_n_tendsto hdiv)
  apply squeeze_zero' _ _ hpow
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact div_nonneg (Nat.cast_nonneg _) (active_n_pos f hY).le
  · filter_upwards [eventually_active_modulus_le hdiv, eventually_gt_atTop (0 : ℝ)] with Y hQ hY
    have hN0 := active_n_pos f hY
    change (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) : ℝ) / activeN f Y ≤
      activeN f Y ^ (-(7 / 8 : ℝ))
    rw [show -(7 / 8 : ℝ) = 1 / 8 - 1 by norm_num, Real.rpow_sub_one hN0.ne']
    exact div_le_div_of_nonneg_right hQ hN0.le

#print axioms eventually_four_active_modulus_le
#print axioms active_modulus_div_n_tendsto

end LambertDigits.Pisot.Transfer
