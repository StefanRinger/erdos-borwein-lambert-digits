import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.PairCrossing

/-! # The crossing-pair error is o(Y) at all scales -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Filter
open scoped Topology
namespace LambertDigits.NumberFields.Binary.Law

theorem logb_dyadic_pow_div_tendsto (n : ℕ) :
    Tendsto (fun Y : ℝ => (Real.logb 2 (2 * Y)) ^ n / Y) atTop (𝓝 0) := by
  have hh := (Real.tendsto_pow_logb_div_mul_add_atTop (b := (2 : ℝ))
    (1 / 2) 0 n (by norm_num)).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have he (Y : ℝ) : (1 / 2) * (2 * Y) + 0 = Y := by ring
  simpa only [Function.comp_def, id_eq, he] using hh

theorem logarithmic_square_bound_tendsto (A C : ℝ) :
    Tendsto (fun Y : ℝ => (A + C * Real.logb 2 (2 * Y)) ^ 2 / Y) atTop (𝓝 0) := by
  have h0 : Tendsto (fun Y : ℝ => A ^ 2 / Y) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul (A ^ 2))
  have h1 := (logb_dyadic_pow_div_tendsto 1).const_mul (2 * A * C)
  have h2 := (logb_dyadic_pow_div_tendsto 2).const_mul (C ^ 2)
  have hh := (h0.add h1).add h2
  simp only [mul_zero, add_zero] at hh
  apply hh.congr
  intro Y
  simp only [pow_one]
  ring

namespace PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem crossingPairs_div_tendsto (r R γ : ℕ) (hr : 0 < r) :
    Tendsto (fun Y : ℝ => (d.crossingPairs r R γ Y : ℝ) / Y) atTop (𝓝 0) := by
  let C := ⌈d.C⌉₊
  have hC : d.C ≤ (C : ℝ) := Nat.le_ceil _
  apply squeeze_zero' _ _ (logarithmic_square_bound_tendsto d.initialExponent C)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
    exact div_nonneg (Nat.cast_nonneg _) hY
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
    have hY0 : 0 < Y := by linarith
    have hN : 0 < ⌊2 * Y⌋₊ := Nat.floor_pos.mpr (by linarith)
    have hn := Real.natLog_le_logb ⌊2 * Y⌋₊ 2
    norm_num only [Nat.cast_ofNat] at hn
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Nat.cast_pos.mpr hN) (Nat.floor_le (by linarith : 0 ≤ 2 * Y))
    have hlog : (Nat.log 2 ⌊2 * Y⌋₊ : ℝ) ≤ Real.logb 2 (2 * Y) := hn.trans hl
    have hb : ((d.initialExponent + C * Nat.log 2 ⌊2 * Y⌋₊ : ℕ) : ℝ) ≤
        d.initialExponent + C * Real.logb 2 (2 * Y) := by
      push_cast
      gcongr
    have hb0 : 0 ≤ (d.initialExponent : ℝ) + C * Real.logb 2 (2 * Y) :=
      (Nat.cast_nonneg _).trans hb
    have hsq := sq_le_sq₀ (Nat.cast_nonneg _) hb0 |>.mpr hb
    have hc : (d.crossingPairs r R γ Y : ℝ) ≤
        ((d.initialExponent + C * Nat.log 2 ⌊2 * Y⌋₊ : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast d.crossingPairs_le r R γ C hr hC Y
    exact div_le_div_of_nonneg_right (hc.trans hsq) hY0.le

theorem collision_eq_cumulative_difference (r R γ : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    d.collision r R γ Y =
      (d.cumulativePairs r R γ (2 * Y) : ℝ) / Y -
        (d.cumulativePairs r R γ Y : ℝ) / Y - (d.crossingPairs r R γ Y : ℝ) / Y := by
  have hh := d.cumulativePairs_split r R γ hY
  have hhR : (d.cumulativePairs r R γ (2 * Y) : ℝ) =
      d.cumulativePairs r R γ Y + d.collisionCount r R γ Y + d.crossingPairs r R γ Y := by
    exact_mod_cast hh
  unfold collision
  rw [hhR]
  ring

theorem collision_tendsto_of_cumulative (r R γ : ℕ) (hr : 0 < r)
    (hlim : Tendsto (fun X : ℝ => (d.cumulativePairs r R γ X : ℝ) / X) atTop
      (𝓝 (d.collisionConstant r R γ))) :
    Tendsto (d.collision r R γ) atTop (𝓝 (d.collisionConstant r R γ)) := by
  have hd := hlim.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hd' : Tendsto (fun Y : ℝ => (d.cumulativePairs r R γ (2 * Y) : ℝ) / Y) atTop
      (𝓝 (2 * d.collisionConstant r R γ)) := by
    convert hd.const_mul 2 using 1
    funext Y
    simp only [Function.comp_def, id_eq, div_mul_eq_div_div]
    ring
  have h := (hd'.sub hlim).sub (d.crossingPairs_div_tendsto r R γ hr)
  rw [show 2 * d.collisionConstant r R γ - d.collisionConstant r R γ - 0 =
    d.collisionConstant r R γ by ring] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
  exact (d.collision_eq_cumulative_difference r R γ hY).symm

end PartiallyActiveData
end LambertDigits.NumberFields.Binary.Law
