import LambertDigits.Normality.Divergence.ActiveScales

/-! # Active mass on the actual dilated source interval

The constant in the final bound is absolute; thresholds may depend on the datum
and on the fixed dilation factor. No density parameter is used.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Normality.Divergence

/-- Paper: par:orders, active mass gained between two real
    cutoffs is bounded by the full prime reciprocal window.
-/
theorem activeMass_sub_bounds (P : Set ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ activeMass P y - activeMass P x ∧
      activeMass P y - activeMass P x ≤ LambertDigits.Arithmetic.Model.primeWindow x y := by
  let f := primeIndicator P
  have hy : 0 ≤ y := hx.trans hxy
  have hsub : LambertDigits.Pisot.Transfer.activePrimes f x ⊆ LambertDigits.Pisot.Transfer.activePrimes f y := by
    intro p hp
    obtain ⟨hpp, hpx, hfp⟩ := (LambertDigits.Pisot.Transfer.mem_active_primes hx p).mp hp
    exact (LambertDigits.Pisot.Transfer.mem_active_primes hy p).mpr ⟨hpp, hpx.trans hxy, hfp⟩
  have heq : activeMass P y - activeMass P x =
      ∑ p ∈ LambertDigits.Pisot.Transfer.activePrimes f y \ LambertDigits.Pisot.Transfer.activePrimes f x,
        (p : ℝ)⁻¹ := by
    rw [Finset.sum_sdiff_eq_sub hsub]
    rw [← primeIndicatorMass_eq P y, ← primeIndicatorMass_eq P x]
    dsimp only [LambertDigits.Pisot.Transfer.activeMass, f]
    ring
  rw [heq]
  constructor
  · exact Finset.sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  · have hcover : LambertDigits.Pisot.Transfer.activePrimes f y \ LambertDigits.Pisot.Transfer.activePrimes f x ⊆
        (⌊y⌋₊).primesLE.filter (fun p : ℕ => x < (p : ℝ)) := by
      intro p hp
      obtain ⟨hpy, hpx⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpp, hpy, hfp⟩ := (LambertDigits.Pisot.Transfer.mem_active_primes hy p).mp hpy
      have hxp : x < (p : ℝ) := by
        by_contra hnot
        exact hpx ((LambertDigits.Pisot.Transfer.mem_active_primes hx p).mpr
          ⟨hpp, le_of_not_gt hnot, hfp⟩)
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hy).mpr hpy, hpp⟩, hxp⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg hcover
      (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))

namespace MStarDataDiv

variable {a : ℕ}

/-- Paper: par:orders, every fixed multiple of the actual
    dilation is eventually at most the output scale.
-/
theorem eventually_scaled_dilation_le (d : MStarDataDiv a) (c : ℝ)
    (hc : 1 ≤ c) :
    ∀ᶠ Y : ℝ in atTop, c * (d.activeDilation Y : ℝ) ≤ Y := by
  have hc0 : 0 ≤ c := le_trans zero_le_one hc
  have hRatio : Tendsto (fun Y : ℝ => (2 * c) * Real.log Y / Y)
      atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc, id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (2 * c)
  filter_upwards [d.eventually_activeDilation_le_scale,
    d.eventually_activeScale_le_two_log_log, eventually_gt_atTop (1 : ℝ),
    hRatio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with Y hD hA hY hRatioY
  have hY0 : 0 < Y := lt_trans zero_lt_one hY
  have hLog : Real.log (Real.log Y) ≤ Real.log Y :=
    Real.log_le_self (Real.log_pos hY).le
  have hDLog : (d.activeDilation Y : ℝ) ≤ 2 * Real.log Y := by
    linarith
  calc
    c * (d.activeDilation Y : ℝ) ≤ c * (2 * Real.log Y) :=
      mul_le_mul_of_nonneg_left hDLog hc0
    _ = (2 * c) * Real.log Y := by ring
    _ ≤ Y := (div_le_one hY0).mp hRatioY.le

/-- Paper: par:orders, actual source-window geometry
    for every fixed positive multiplicative factor.
-/
theorem eventually_dilated_sample_bounds (d : MStarDataDiv a) (c : ℝ)
    (hc : 1 ≤ c) :
    ∀ᶠ Y : ℝ in atTop,
      Y ≤ c * d.activeSampleSize Y ∧
      c * d.activeSampleSize Y ≤ Y ^ (2 : ℕ) := by
  filter_upwards [d.eventually_scaled_dilation_le c hc,
    eventually_ge_atTop (0 : ℝ)] with Y hD hY
  have hYN : Y ≤ d.activeSampleSize Y :=
    LambertDigits.Pisot.Transfer.y_le_active_n (primeIndicator d.P₀) hY
  have hN0 : 0 ≤ d.activeSampleSize Y := hY.trans hYN
  constructor
  · calc
      Y ≤ d.activeSampleSize Y := hYN
      _ = 1 * d.activeSampleSize Y := by ring
      _ ≤ c * d.activeSampleSize Y := mul_le_mul_of_nonneg_right hc hN0
  · calc
      c * d.activeSampleSize Y = (c * (d.activeDilation Y : ℝ)) * Y := by
        rw [activeSampleSize_eq]
        ring
      _ ≤ Y * Y := mul_le_mul_of_nonneg_right hD hY
      _ = Y ^ (2 : ℕ) := by ring

/-- Paper: par:orders, bounded active mass gained on
    any fixed multiple of the true source sample.
-/
theorem eventually_activeScale_dilated_bounds (d : MStarDataDiv a) (c : ℝ)
    (hc : 1 ≤ c) :
    ∀ᶠ Y : ℝ in atTop,
      0 ≤ d.activeScale (c * d.activeSampleSize Y) - d.activeScale Y ∧
      d.activeScale (c * d.activeSampleSize Y) - d.activeScale Y ≤
        Real.log 2 + 1 := by
  obtain ⟨X₀, _hX₀, hM⟩ :=
    LambertDigits.Arithmetic.Model.mertens_window_threshold 1 (by norm_num)
  filter_upwards [d.eventually_dilated_sample_bounds c hc,
    eventually_ge_atTop X₀, eventually_gt_atTop (1 : ℝ)]
    with Y hBounds hYX hY
  have hY0 : 0 < Y := lt_trans zero_lt_one hY
  have hZ1 : 1 < c * d.activeSampleSize Y := hY.trans_le hBounds.1
  have hZ0 : 0 < c * d.activeSampleSize Y := lt_trans zero_lt_one hZ1
  have hLogUpper : Real.log (c * d.activeSampleSize Y) ≤ 2 * Real.log Y := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log hZ0 hBounds.2
  have hLogLog : Real.log (Real.log (c * d.activeSampleSize Y)) -
      Real.log (Real.log Y) ≤ Real.log 2 := by
    have h := Real.log_le_log (Real.log_pos hZ1) hLogUpper
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.log_pos hY).ne'] at h
    linarith
  have hWindow : LambertDigits.Arithmetic.Model.primeWindow Y (c * d.activeSampleSize Y) ≤
      Real.log 2 + 1 := by
    have h := (abs_le.mp (hM Y (c * d.activeSampleSize Y) hYX hBounds.1)).2
    linarith
  have hActive := activeMass_sub_bounds d.P₀ hY0.le hBounds.1
  exact ⟨hActive.1, hActive.2.trans hWindow⟩

/-- Paper: lem:tail (Lemma F.5), active exponential mean on the actual
    source range compared to the output scale. -/
theorem eventually_exp_activeScale_dilated_le (d : MStarDataDiv a) (c : ℝ)
    (hc : 1 ≤ c) :
    ∀ᶠ Y : ℝ in atTop,
      Real.exp (d.activeScale (c * d.activeSampleSize Y) / 2) ≤
        Real.exp ((Real.log 2 + 1) / 2) * Real.exp (d.activeScale Y / 2) := by
  filter_upwards [d.eventually_activeScale_dilated_bounds c hc] with Y hBounds
  calc
    Real.exp (d.activeScale (c * d.activeSampleSize Y) / 2) ≤
        Real.exp ((Real.log 2 + 1) / 2 + d.activeScale Y / 2) :=
      Real.exp_le_exp.mpr (by linarith [hBounds.2])
    _ = Real.exp ((Real.log 2 + 1) / 2) * Real.exp (d.activeScale Y / 2) :=
      Real.exp_add _ _

/-- Paper: par:orders, the comparison on every natural
    output scale with the exact integer sample size.
-/
theorem eventually_activeScale_dilated_nat_bounds (d : MStarDataDiv a) (c : ℝ)
    (hc : 1 ≤ c) :
    ∀ᶠ Y : ℕ in atTop,
      0 ≤ d.activeScale (c * (d.activeSampleSizeNat Y : ℝ)) -
        d.activeScale (Y : ℝ) ∧
      d.activeScale (c * (d.activeSampleSizeNat Y : ℝ)) -
        d.activeScale (Y : ℝ) ≤ Real.log 2 + 1 := by
  simpa only [activeSampleSizeNat_cast] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (d.eventually_activeScale_dilated_bounds c hc)

/-- Paper: lem:tail (Lemma F.5), exponential comparison for every
    integer output scale and its actual integer source sample. -/
theorem eventually_exp_activeScale_dilated_nat_le (d : MStarDataDiv a) (c : ℝ)
    (hc : 1 ≤ c) :
    ∀ᶠ Y : ℕ in atTop,
      Real.exp (d.activeScale (c * (d.activeSampleSizeNat Y : ℝ)) / 2) ≤
        Real.exp ((Real.log 2 + 1) / 2) * Real.exp (d.activeScale (Y : ℝ) / 2) := by
  simpa only [activeSampleSizeNat_cast] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (d.eventually_exp_activeScale_dilated_le c hc)

end MStarDataDiv
end LambertDigits.Normality.Divergence
