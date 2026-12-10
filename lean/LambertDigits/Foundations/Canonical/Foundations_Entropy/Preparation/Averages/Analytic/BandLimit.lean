import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.AsymptoticParameters

/-! # Vanishing of the band-CRT rounding term

All band parameters are fixed before `N` tends to infinity. The logarithmic
factor has arbitrary fixed real exponent and is dominated by `N^(7/8)`.
This supplies the remaining analytic threshold in Proposition.
-/

open Real Filter
open scoped Topology

namespace LambertDigits.Averages

/-- The prime cutoff tends to infinity for every fixed positive cutoff parameter. -/
theorem tendsto_primeCutoff_atTop {u : ℝ} (hu : 0 < u) :
    Tendsto (fun N : ℝ => N ^ (1 / u)) atTop atTop :=
  tendsto_rpow_atTop (by positivity)

/-- The logarithmic factor in Lemma is negligible compared with `N^(7/8)`,
for every fixed real exponent.
-/
theorem tendsto_band_log_factor (G : ℝ) :
    Tendsto (fun N : ℝ => (log (6 * N ^ (1 / 8 : ℝ))) ^ G /
      N ^ (7 / 8 : ℝ)) atTop (𝓝 0) := by
  have hx : Tendsto (fun N : ℝ => 6 * N ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 6)).mpr
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8))
  have hlog := isLittleO_log_rpow_rpow_atTop G (by norm_num : (0 : ℝ) < 7)
  have ht := (hlog.tendsto_div_nhds_zero.comp hx).const_mul ((6 : ℝ) ^ (7 : ℝ))
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  have hden : (6 * N ^ (1 / 8 : ℝ)) ^ (7 : ℝ) =
      (6 : ℝ) ^ (7 : ℝ) * N ^ (7 / 8 : ℝ) := by
    rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (rpow_nonneg hN.le _),
      ← rpow_mul hN.le]
    norm_num
  dsimp only [Function.comp_def]
  rw [hden]
  have h6 : (6 : ℝ) ^ (7 : ℝ) ≠ 0 := (rpow_pos_of_pos (by norm_num) _).ne'
  field_simp

/-- The exact rounding term of Lemma tends to zero with `L,G,C` fixed.
In particular the threshold may depend on `L`, while the previously chosen
band parameters remain independent of it.
-/
theorem tendsto_bandCRT_rounding (L : ℕ) (G C : ℝ) :
    Tendsto (fun N : ℝ => (24 * L / N ^ (7 / 8 : ℝ)) * exp (C * G) *
      (log (6 * N ^ (1 / 8 : ℝ))) ^ G) atTop (𝓝 0) := by
  have h := (tendsto_band_log_factor G).const_mul (24 * L * exp (C * G))
  simp only [mul_zero] at h
  convert h using 1
  funext N
  ring

end LambertDigits.Averages
