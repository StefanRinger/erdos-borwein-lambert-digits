import LambertDigits.Correlation.Natural.Definitions

/-!
# A small shift of the half-threshold

Pure real inequalities for frequency extrapolation. Variables `L` and `l`
later represent `λ(Z)` and `λ(X)` on a root scale.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Correlation.Natural

/-- The half-threshold change is absorbed by `L^(-9/8)` when the two
logarithmic parameters differ by at most `L^(1/8)`. -/
theorem half_threshold_buffer {L l : ℝ} (hL : 0 < L) (hl : 0 < l)
    (hlo : L / 2 ≤ l) (hhi : l ≤ L) (hdiff : L - l ≤ L ^ (1 / 8 : ℝ)) :
    (1 / 2 : ℝ) * l ^ (-1 / 4 : ℝ) ≤
      (1 / 2 : ℝ) * L ^ (-1 / 4 : ℝ) + L ^ (-9 / 8 : ℝ) := by
  have hr : 1 ≤ L / l := (le_div_iff₀ hl).mpr (by simpa using hhi)
  have hrpow : (L / l) ^ (1 / 4 : ℝ) ≤ L / l := by
    calc
      (L / l) ^ (1 / 4 : ℝ) ≤ (L / l) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
      _ = L / l := Real.rpow_one _
  have hid : l ^ (-1 / 4 : ℝ) =
      L ^ (-1 / 4 : ℝ) * (L / l) ^ (1 / 4 : ℝ) := by
    rw [Real.div_rpow hL.le hl.le]
    rw [neg_div, Real.rpow_neg hl.le, Real.rpow_neg hL.le]
    field_simp [(Real.rpow_pos_of_pos hL (1 / 4 : ℝ)).ne']
  have hbasic : l ^ (-1 / 4 : ℝ) ≤ L ^ (-1 / 4 : ℝ) * (L / l) := by
    rw [hid]
    exact mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hL.le _)
  have hratio : L / l - 1 ≤ 2 * (L - l) / L := by
    have hnonneg : 0 ≤ L - l := sub_nonneg.mpr hhi
    have hdiv : (L - l) / l ≤ (L - l) / (L / 2) :=
      div_le_div_of_nonneg_left hnonneg (by positivity) hlo
    have heq₁ : L / l - 1 = (L - l) / l := by field_simp
    have heq₂ : (L - l) / (L / 2) = 2 * (L - l) / L := by field_simp
    rwa [← heq₁, heq₂] at hdiv
  have hmajor : (1 / 2 : ℝ) * L ^ (-1 / 4 : ℝ) * (L / l - 1) ≤
      L ^ (-1 / 4 : ℝ) * L ^ (1 / 8 : ℝ) / L := by
    calc
      (1 / 2 : ℝ) * L ^ (-1 / 4 : ℝ) * (L / l - 1) ≤
          (1 / 2 : ℝ) * L ^ (-1 / 4 : ℝ) * (2 * (L - l) / L) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = L ^ (-1 / 4 : ℝ) * (L - l) / L := by ring
      _ ≤ L ^ (-1 / 4 : ℝ) * L ^ (1 / 8 : ℝ) / L :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiff (by positivity)) hL.le
  have hrate : L ^ (-1 / 4 : ℝ) * L ^ (1 / 8 : ℝ) / L = L ^ (-9 / 8 : ℝ) := by
    rw [← Real.rpow_add hL, ← Real.rpow_sub_one hL.ne']
    norm_num
  rw [hrate] at hmajor
  nlinarith only [hbasic, hmajor]

/-- Every purely scalar assumption of the 32-step extrapolation holds
eventually. The threshold is independent of functions and frequencies. -/
theorem eventually_fine_phases_bounds :
    ∀ᶠ L : ℝ in atTop,
      4 ≤ L ∧ 3 * Real.log L ≤ L ^ (1 / 8 : ℝ) ∧
      (L / 2) ^ (-1 / 4 : ℝ) + 32 * L ^ (-9 / 8 : ℝ) ≤ 1 := by
  have hlog : Tendsto (fun L : ℝ => Real.log L / L ^ (1 / 8 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero
  have hdiv : Tendsto (fun L : ℝ => L / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hfirst := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hdiv
  have hsecond := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 8)).const_mul (32 : ℝ)
  have hsum : Tendsto (fun L : ℝ =>
      (L / 2) ^ (-1 / 4 : ℝ) + 32 * L ^ (-9 / 8 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div, mul_zero, add_zero, Function.comp_apply] using hfirst.add hsecond
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    hlog.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
    hsum.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hlog hsum
  refine ⟨hL, ?_, hsum⟩
  have hp : 0 < L ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have := (div_le_iff₀ hp).mp hlog
  linarith

#print axioms half_threshold_buffer
#print axioms eventually_fine_phases_bounds

end LambertDigits.Correlation.Natural
