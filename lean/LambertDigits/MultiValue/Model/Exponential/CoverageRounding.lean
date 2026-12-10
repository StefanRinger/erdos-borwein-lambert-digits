import LambertDigits.Normality.Divergence.Exponential.WindowScales
import LambertDigits.MultiValue.Model.Exponential.SelectionParameters

/-! # Exact rounding losses with an adaptively changing angle

neither the angle nor the selected class must
converge. A fixed positive lower angle bound and the literal ceiling
and real-spacing floor estimates suffice for normalized coverage.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology

/-- The floor estimate for the actual real block step, including its
irrational nonpivot logarithmic contribution. -/
theorem real_floor_block_fraction_bounds {H step : ℝ} (hH : 0 < H) (hstep : 0 < step) :
    1 - step / H ≤ (⌊H / step⌋₊ : ℝ) * step / H ∧
      (⌊H / step⌋₊ : ℝ) * step / H ≤ 1 := by
  have hlo := Nat.lt_floor_add_one (H / step)
  have hhi := Nat.floor_le (div_nonneg hH.le hstep.le)
  have hlo' := mul_lt_mul_of_pos_right hlo hstep
  have hhi' := mul_le_mul_of_nonneg_right hhi hstep.le
  rw [div_mul_cancel₀ _ hstep.ne'] at hlo' hhi'
  constructor
  · apply (le_div_iff₀ hH).mpr
    field_simp
    nlinarith
  · exact (div_le_one hH).mpr hhi'

theorem real_floor_block_fraction_tendsto_one (H step : ℕ → ℝ)
    (hH : ∀ᶠ Y in atTop, 0 < H Y) (hstep : ∀ᶠ Y in atTop, 0 < step Y)
    (hsmall : Tendsto (fun Y => step Y / H Y) atTop (𝓝 0)) :
    Tendsto (fun Y => (⌊H Y / step Y⌋₊ : ℝ) * step Y / H Y) atTop (𝓝 1) := by
  have hlo := hsmall.const_sub 1
  simp only [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [hH, hstep] with Y hH hstep
    exact (real_floor_block_fraction_bounds hH hstep).1
  · filter_upwards [hH, hstep] with Y hH hstep
    exact (real_floor_block_fraction_bounds hH hstep).2

/-- the actual complete cells cover the angle
times the word length asymptotically, uniformly for varying angles.
-/
theorem paperCellNumbers_normalized_tendsto_one
    (angle total : ℕ → ℝ) (L H : ℕ → ℕ) {angleMin : ℝ} (hmin : 0 < angleMin)
    (hangle : ∀ᶠ Y in atTop, angleMin ≤ angle Y)
    (htotal : ∀ᶠ Y in atTop, 0 ≤ total Y)
    (hL : ∀ᶠ Y in atTop, 0 < L Y) (hH : ∀ᶠ Y in atTop, 0 < H Y)
    (htotalSmall : Tendsto (fun Y => total Y / (L Y : ℝ)) atTop (𝓝 0))
    (hheightSmall : Tendsto (fun Y => (H Y : ℝ) / (L Y : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun Y => ((paperCellNumbers (angle Y) (total Y) (L Y) (H Y)).card : ℝ) *
      H Y / (angle Y * L Y)) atTop (𝓝 1) := by
  let loss : ℕ → ℝ := fun Y => (2 * (total Y / (L Y : ℝ)) +
    5 * ((H Y : ℝ) / (L Y : ℝ))) / angleMin
  have hloss : Tendsto loss atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add, zero_div] using
      ((htotalSmall.const_mul 2).add (hheightSmall.const_mul 5)).div_const angleMin
  have hlo := hloss.const_sub 1
  simp only [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [hangle, htotal, hL, hH] with Y ha ht hL hH
    have ha' : 0 < angle Y := hmin.trans_le ha
    have hL' : (0 : ℝ) < L Y := Nat.cast_pos.mpr hL
    have hc := (LambertDigits.Normality.Divergence.Exponential.paperCellNumbers_length_bounds (L := L Y) ha'.le ht hH).1
    have hnum : 0 ≤ 2 * (total Y / (L Y : ℝ)) + 5 * ((H Y : ℝ) / (L Y : ℝ)) := by
      positivity
    have hdiv := div_le_div_of_nonneg_left hnum hmin ha
    have hbound := div_le_div_of_nonneg_right hc (mul_pos ha' hL').le
    have he : (angle Y * (L Y : ℝ) - 2 * total Y - 5 * H Y) /
        (angle Y * L Y) =
        1 - (2 * (total Y / (L Y : ℝ)) + 5 * ((H Y : ℝ) / (L Y : ℝ))) / angle Y := by
      field_simp [ha'.ne', hL'.ne']
      <;> ring
    rw [he] at hbound
    exact (sub_le_sub_left hdiv 1).trans hbound
  · filter_upwards [hangle, htotal, hL, hH] with Y ha ht hL hH
    have ha' : 0 < angle Y := hmin.trans_le ha
    have hL' : (0 : ℝ) < L Y := Nat.cast_pos.mpr hL
    exact (div_le_one (mul_pos ha' hL')).mpr
      (LambertDigits.Normality.Divergence.Exponential.paperCellNumbers_length_bounds (L := L Y) ha'.le ht hH).2

/-- both literal roundings together lose a
vanishing fraction, even when the pivot and its angle vary with Y.
-/
theorem full_bottom_fraction_tendsto_one
    (angle total step : ℕ → ℝ) (L H : ℕ → ℕ) {angleMin : ℝ} (hmin : 0 < angleMin)
    (hangle : ∀ᶠ Y in atTop, angleMin ≤ angle Y)
    (htotal : ∀ᶠ Y in atTop, 0 ≤ total Y)
    (hL : ∀ᶠ Y in atTop, 0 < L Y) (hH : ∀ᶠ Y in atTop, 0 < H Y)
    (hstep : ∀ᶠ Y in atTop, 0 < step Y)
    (htotalSmall : Tendsto (fun Y => total Y / (L Y : ℝ)) atTop (𝓝 0))
    (hheightSmall : Tendsto (fun Y => (H Y : ℝ) / (L Y : ℝ)) atTop (𝓝 0))
    (hstepSmall : Tendsto (fun Y => step Y / (H Y : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun Y => ((paperCellNumbers (angle Y) (total Y) (L Y) (H Y)).card : ℝ) *
      (⌊(H Y : ℝ) / step Y⌋₊ : ℝ) * step Y / (angle Y * L Y)) atTop (𝓝 1) := by
  have hc := paperCellNumbers_normalized_tendsto_one angle total L H hmin hangle htotal hL hH
    htotalSmall hheightSmall
  have hf := real_floor_block_fraction_tendsto_one (fun Y => (H Y : ℝ)) step
    (hH.mono (fun _ h => Nat.cast_pos.mpr h)) hstep hstepSmall
  have hh := hc.mul hf
  simp only [one_mul] at hh
  apply hh.congr'
  filter_upwards [hH] with Y hY
  have hne : (H Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hY.ne'
  field_simp [hne]

#print axioms real_floor_block_fraction_bounds
#print axioms full_bottom_fraction_tendsto_one

end LambertDigits.MultiValue.Model.Exponential
