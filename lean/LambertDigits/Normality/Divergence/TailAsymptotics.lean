import LambertDigits.Normality.Divergence.ExponentialGeometry

/-! Final elementary scale estimates for the actual common tail. -/

noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Normality.Divergence.MStarDataDiv
variable {a : ℕ}

/-- Paper: lem:tail (Lemma F.5), the actual AP classes are eventually large. -/
theorem eventually_two_modulusNat_le_sampleSize (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, 2 * d.modulusNat Y ≤ d.activeSampleSizeNat Y := by
  filter_upwards [d.activeSampleSizeNat_tendsto.eventually_gt_atTop 0,
    d.modulusNat_div_sampleSize_tendsto_zero.eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 2)] with Y hN hratio
  have hNpos : (0 : ℝ) < d.activeSampleSizeNat Y := Nat.cast_pos.mpr hN
  change (d.modulusNat Y : ℝ) / (d.activeSampleSizeNat Y : ℝ) ≤ 1 / 2 at hratio
  have hmul := (div_le_iff₀ hNpos).mp hratio
  exact_mod_cast (show (2 : ℝ) * (d.modulusNat Y : ℝ) ≤
    (d.activeSampleSizeNat Y : ℝ) by linarith)

/-- Paper: lem:tail (Lemma F.5), a polynomial source cost is absorbed
    by the literal active padding, with no speed of active divergence. -/
theorem activeExponentialAbsorption (d : MStarDataDiv a) (C : ℝ) :
    Tendsto (fun Y : ℕ =>
      (C * d.activeScale (Y : ℝ) ^ (2 : ℕ) *
          Real.exp (d.activeScale (Y : ℝ) / 2) + d.activeScale (Y : ℝ)) *
        Real.exp (-4 * d.activeScale (Y : ℝ))) atTop (nhds 0) := by
  have hA : Tendsto (fun Y : ℕ => d.activeScale (Y : ℝ)) atTop atTop :=
    d.activeScale_tendsto.comp tendsto_natCast_atTop_atTop
  have hfirst : Tendsto (fun Y : ℕ =>
      d.activeScale (Y : ℝ) ^ (2 : ℕ) *
        Real.exp (-(7 / 2 : ℝ) * d.activeScale (Y : ℝ))) atTop (nhds 0) := by
    simpa only [Real.rpow_two, Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) (7 / 2)
        (by norm_num)).comp hA
  have hsecond : Tendsto (fun Y : ℕ =>
      d.activeScale (Y : ℝ) * Real.exp (-(4 : ℝ) * d.activeScale (Y : ℝ)))
      atTop (nhds 0) := by
    simpa only [Real.rpow_one, Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 4 (by norm_num)).comp hA
  have hlim := (hfirst.const_mul C).add hsecond
  simp only [mul_zero, add_zero] at hlim
  have hid (Y : ℕ) :
      (C * d.activeScale (Y : ℝ) ^ (2 : ℕ) *
          Real.exp (d.activeScale (Y : ℝ) / 2) + d.activeScale (Y : ℝ)) *
        Real.exp (-4 * d.activeScale (Y : ℝ)) =
      C * (d.activeScale (Y : ℝ) ^ (2 : ℕ) *
        Real.exp (-(7 / 2 : ℝ) * d.activeScale (Y : ℝ))) +
        d.activeScale (Y : ℝ) * Real.exp (-(4 : ℝ) * d.activeScale (Y : ℝ)) := by
    have he : Real.exp (d.activeScale (Y : ℝ) / 2) *
        Real.exp (-4 * d.activeScale (Y : ℝ)) =
        Real.exp (-(7 / 2 : ℝ) * d.activeScale (Y : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = C * (d.activeScale (Y : ℝ) ^ (2 : ℕ) *
          (Real.exp (d.activeScale (Y : ℝ) / 2) *
            Real.exp (-4 * d.activeScale (Y : ℝ)))) +
          d.activeScale (Y : ℝ) * Real.exp (-4 * d.activeScale (Y : ℝ)) := by ring
      _ = _ := by rw [he]
  simpa only [hid] using hlim

set_option pp.fullNames true
#check @eventually_two_modulusNat_le_sampleSize
#print axioms eventually_two_modulusNat_le_sampleSize
#check @activeExponentialAbsorption
#print axioms activeExponentialAbsorption
end LambertDigits.Normality.Divergence.MStarDataDiv
