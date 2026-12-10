import LambertDigits.Correlation.Scale.DilationIntegral
import LambertDigits.Correlation.Logarithmic.SignedDilation

noncomputable section
open Filter MeasureTheory LambertDigits.Collision
open scoped Topology ENNReal

namespace LambertDigits.Correlation.Scale

theorem small_abs_mean {B : ℝ → ℝ} (hm : Measurable B)
    (hloc : localBoundedFromOne B) (hS : smallDilationIntervals B)
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop, -ε ≤ B Y) :
    LambertDigits.Probability.logScalesPaperSmall (fun _ Y => |B Y|) := by
  intro R
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ δ := by
    by_cases htop : δ = ∞
    · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
    · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  have he : 0 < ε / 4 := by positivity
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (hlow (ε / 4) he)
  filter_upwards [hS (ε / 4) he,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).eventually
      (eventually_ge_atTop Y₀), eventually_gt_atTop (1 : ℝ)] with X hS hxy hX
  let a := X ^ (3 / 5 : ℝ)
  let b := X ^ (9 / 10 : ℝ)
  have ha : 1 < a := Real.one_lt_rpow hX (by norm_num)
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hab : a ≤ b := Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num)
  have hlog : Real.log (b / a) = (3 / 10) * Real.log X := by
    dsimp only [a, b]
    rw [Real.log_div (by positivity) (by positivity), Real.log_rpow (by linarith),
      Real.log_rpow (by linarith)]
    ring
  obtain ⟨C, hC, hbound⟩ := hloc b
  have hbound' (u : ℝ) (hu : u ∈ Set.Icc a b) : |B u| ≤ C :=
    hbound u ⟨ha.le.trans hu.1, hu.2⟩
  have hi := weighted_integrable_on_of_local_bound hm ha.le hC hbound'
  have hmabs : Measurable (fun u => |B u|) := by
    simpa only [Real.norm_eq_abs] using hm.norm
  have hiabs := weighted_integrable_on_of_local_bound hmabs ha.le hC
    (fun u hu => by simpa only [abs_abs] using hbound' u hu)
  have hll : ∀ u ∈ Set.Icc a b, -(ε / 4) ≤ B u := fun u hu => hY₀ u (hxy.trans hu.1)
  have hmass : (∫ u in Set.Icc a b, |B u| / u) ≤ ε * Real.log X := by
    have hSigned : (∫ u in Set.Icc a b, B u / u) ≤ ε * Real.log (b / a) := by
      rw [hlog]
      have hs := le_abs_self (∫ u in Set.Icc a b, B u / u) |>.trans hS
      nlinarith [mul_nonneg hε.le (Real.log_pos hX).le]
    have hbnd := LambertDigits.Correlation.Logarithmic.integral_abs_div_le_of_signed_and_lower ha0 hab
      (η := ε / 4) (δ := ε) he.le hi hiabs hll hSigned
    rw [hlog] at hbnd
    nlinarith [mul_nonneg hε.le (Real.log_pos hX).le]
  change (∫⁻ u in Set.Ioc a b, ENNReal.ofReal (|B u| / u)) /
    ENNReal.ofReal (Real.log X) ≤ δ
  have hiabs' : IntegrableOn (fun u => |B u| / u) (Set.Ioc a b) :=
    hiabs.mono_set Set.Ioc_subset_Icc_self
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] fun u => |B u| / u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact div_nonneg (abs_nonneg _) (ha0.trans hu.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal hiabs' hae, ← integral_Icc_eq_integral_Ioc]
  calc
    _ ≤ ENNReal.ofReal (ε * Real.log X) / ENNReal.ofReal (Real.log X) :=
      ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hmass) _
    _ = ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_mul hε.le, ENNReal.mul_div_cancel_right
        (ENNReal.ofReal_ne_zero_iff.mpr (Real.log_pos hX)) ENNReal.ofReal_ne_top]
    _ ≤ δ := hεδ

#check @small_abs_mean
#print axioms small_abs_mean
end LambertDigits.Correlation.Scale
