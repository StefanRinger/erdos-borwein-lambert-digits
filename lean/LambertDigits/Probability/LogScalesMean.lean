import LambertDigits.Probability.LogScalesBasis

/-!
# Good logarithmic scales carry the full logarithmic average

The estimate holds in every real Banach space, in particular for
complex-valued tests. Exceptional measure is used at the actual endpoint X,
not merely along a selected sequence.
-/
noncomputable section
open scoped Classical Topology
open MeasureTheory Set Filter
namespace LambertDigits.Probability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- An explicit finite error estimate: the initial part, good scales and exceptions. -/
theorem log_scales_mean_error {Y : Set ℝ} (hY : MeasurableSet Y)
    {G : ℝ → E} (hG : StronglyMeasurable G) {B : ℝ}
    (hB : ∀ u, 1 ≤ u → ‖G u‖ ≤ B) (b : E) {ε T X : ℝ}
    (hε : 0 ≤ ε) (hT : 1 < T) (hTX : T ≤ X)
    (hgut : ∀ u, T ≤ u → u ∈ Y → ‖G u - b‖ ≤ ε) :
    ‖logScalesMean G X - b‖ ≤ ε + (B + ‖b‖) *
      (Real.log T / Real.log X + logScalesException Y X / Real.log X) := by
  let C : ℝ := B + ‖b‖
  have hB0 : 0 ≤ B := (norm_nonneg (G 1)).trans (hB 1 le_rfl)
  have hC : 0 ≤ C := add_nonneg hB0 (norm_nonneg b)
  have hX : 1 < X := hT.trans_le hTX
  have hlog : 0 < Real.log X := Real.log_pos hX
  have hcenter (u : ℝ) (hu : 1 ≤ u) : ‖G u - b‖ ≤ C := by
    dsimp only [C]
    linarith only [norm_sub_le (G u) b, hB u hu]
  have hw := log_scales_weight_integrable X
  have hc := log_scales_integrand_integrable (hG.sub stronglyMeasurable_const) hcenter X
  have ha : IntegrableOn ((Iic T).indicator (fun u : ℝ => u⁻¹)) (Ioc (1 : ℝ) X) :=
    hw.indicator measurableSet_Iic
  have hb := log_scales_exception_integrable hY X
  have hmajor : IntegrableOn (fun u : ℝ => ε * u⁻¹ +
      C * ((Iic T).indicator (fun u : ℝ => u⁻¹) u + Yᶜ.indicator (fun u : ℝ => u⁻¹) u))
      (Ioc (1 : ℝ) X) := (hw.const_mul ε).add ((ha.add hb).const_mul C)
  have hpoint (u : ℝ) (hu : u ∈ Ioc (1 : ℝ) X) :
      ‖u⁻¹ • (G u - b)‖ ≤ ε * u⁻¹ +
        C * ((Iic T).indicator (fun u : ℝ => u⁻¹) u + Yᶜ.indicator (fun u : ℝ => u⁻¹) u) := by
    have hi : 0 ≤ u⁻¹ := inv_nonneg.mpr (by linarith [hu.1])
    have hs : ‖G u - b‖ ≤ ε + C * (if u ≤ T then 1 else 0) +
        C * (if u ∈ Y then 0 else 1) := by
      by_cases huT : u ≤ T
      · by_cases huY : u ∈ Y <;> simp only [huT, huY, if_true, if_false, mul_one, mul_zero,
          add_zero] <;> linarith [hcenter u hu.1.le]
      · by_cases huY : u ∈ Y
        · simp only [huT, huY, if_false, if_true, mul_zero, add_zero]
          exact hgut u (le_of_not_ge huT) huY
        · simp only [huT, huY, if_false, mul_zero, mul_one, add_zero]
          linarith [hcenter u hu.1.le]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hi]
    calc
      _ ≤ u⁻¹ * (ε + C * (if u ≤ T then 1 else 0) + C * (if u ∈ Y then 0 else 1)) :=
        mul_le_mul_of_nonneg_left hs hi
      _ = _ := by
        by_cases huT : u ≤ T <;> by_cases huY : u ∈ Y <;>
          simp [Set.indicator_apply, huT, huY] <;> ring
  have hmono := setIntegral_mono_on hc.norm hmajor measurableSet_Ioc hpoint
  have hsplit := integral_add (hw.const_mul ε) ((ha.add hb).const_mul C)
  have hsplit' := integral_add ha hb
  dsimp only [Pi.add_apply] at hsplit hsplit'
  rw [hsplit, integral_const_mul, integral_const_mul, hsplit', log_scales_weight_integral hX.le,
    log_scales_initial_integral hT.le hTX] at hmono
  have hnorm : ‖∫ u in Ioc (1 : ℝ) X, u⁻¹ • (G u - b)‖ ≤
      ε * Real.log X + C * (Real.log T + logScalesException Y X) :=
    (norm_integral_le_integral_norm _).trans hmono
  rw [log_scales_mean_sub hG hB b hX, logScalesMean, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos hlog]
  calc
    _ ≤ (Real.log X)⁻¹ * (ε * Real.log X + C * (Real.log T + logScalesException Y X)) :=
      mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hlog.le)
    _ = _ := by
      dsimp only [C]
      field_simp [hlog.ne']

/-- Logarithmic density one and convergence on good scales suffice for the full average. -/
theorem log_scales_mean_tendsto {Y : Set ℝ} (hY : MeasurableSet Y) (hd : logDensityOne Y)
    {G : ℝ → E} (hG : StronglyMeasurable G) {B : ℝ}
    (hB : ∀ u, 1 ≤ u → ‖G u‖ ≤ B) (b : E)
    (hgut : Tendsto G (atTop ⊓ 𝓟 Y) (𝓝 b)) :
    Tendsto (logScalesMean G) atTop (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 2 := by linarith
  have hg := eventually_inf_principal.mp ((Metric.tendsto_nhds.mp hgut) (ε / 2) he)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hg
  let T : ℝ := max 2 T₀
  have hT : 1 < T := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hgood (u : ℝ) (hu : T ≤ u) (huY : u ∈ Y) : ‖G u - b‖ ≤ ε / 2 := by
    have h := hT₀ u ((le_max_right _ _).trans hu) huY
    exact (show ‖G u - b‖ < ε / 2 by simpa only [dist_eq_norm] using h).le
  have hfixed : Tendsto (fun X : ℝ => Real.log T / Real.log X) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := Real.log T)).mul
        (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  have hrest : Tendsto (fun X : ℝ => (B + ‖b‖) *
      (Real.log T / Real.log X + logScalesException Y X / Real.log X)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hfixed.add hd).const_mul (B + ‖b‖)
  have hsmall := hrest.eventually (Iio_mem_nhds he)
  filter_upwards [hsmall, eventually_ge_atTop T] with X hsmall hTX
  have hbound := log_scales_mean_error hY hG hB b he.le hT hTX hgood
  rw [dist_eq_norm]
  linarith

#print axioms log_scales_mean_error
#print axioms log_scales_mean_tendsto
end LambertDigits.Probability
