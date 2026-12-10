import LambertDigits.Probability.LogScalesBasis

/-! An exact adapter between the paper starting points one and two. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped Classical Topology
open MeasureTheory Set Filter
namespace LambertDigits.Probability

/-- The literal exceptional mass on [2,X] outside the good scales. -/
def logScalesExceptionFromTwo (Y : Set ℝ) (X : ℝ) : ℝ :=
  ∫ u in Icc (2 : ℝ) X \ Y, u⁻¹

def logDensityOneFromTwo (Y : Set ℝ) : Prop :=
  Tendsto (fun X : ℝ => logScalesExceptionFromTwo Y X / Real.log X) atTop (𝓝 0)

theorem log_scales_exception_from_two_indicator {Y : Set ℝ} (hY : MeasurableSet Y) (X : ℝ) :
    logScalesExceptionFromTwo Y X =
      ∫ u in Ioc (2 : ℝ) X, Yᶜ.indicator (fun u : ℝ => u⁻¹) u := by
  rw [logScalesExceptionFromTwo, ← integral_Icc_eq_integral_Ioc,
    integral_indicator hY.compl, Measure.restrict_restrict hY.compl]
  have hs : Icc (2 : ℝ) X \ Y = Yᶜ ∩ Icc (2 : ℝ) X := by
    ext u
    simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff, and_comm]
  rw [hs]

/-- Changing the fixed starting point costs exactly one constant initial term. -/
theorem log_scales_exception_initial {Y : Set ℝ} (hY : MeasurableSet Y) {X : ℝ} (hX : 2 ≤ X) :
    logScalesException Y X = logScalesException Y 2 + logScalesExceptionFromTwo Y X := by
  rw [log_scales_exception_from_two_indicator hY]
  unfold logScalesException
  rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (1 : ℝ) ≤ 2) hX]
  apply setIntegral_union
  · apply Set.disjoint_left.mpr
    intro u hu1 hu2
    exact (not_lt_of_ge hu1.2) hu2.1
  · exact measurableSet_Ioc
  · exact log_scales_exception_integrable hY 2
  · exact (log_scales_exception_integrable hY X).mono_set
      (Ioc_subset_Ioc_left (by norm_num : (1 : ℝ) ≤ 2))

theorem log_scales_exception_initial_vanishes {Y : Set ℝ} (hY : MeasurableSet Y) :
    Tendsto (fun X : ℝ => logScalesException Y X / Real.log X -
      logScalesExceptionFromTwo Y X / Real.log X) atTop (𝓝 0) := by
  have hc : Tendsto (fun X : ℝ => logScalesException Y 2 / Real.log X) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := logScalesException Y 2)).mul
        (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  apply hc.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
  rw [log_scales_exception_initial hY hX]
  ring

/-- Both density-one definitions are equivalent without an additional assumption. -/
theorem log_density_one_iff_from_two {Y : Set ℝ} (hY : MeasurableSet Y) :
    logDensityOne Y ↔ logDensityOneFromTwo Y := by
  unfold logDensityOne logDensityOneFromTwo
  have he := log_scales_exception_initial_vanishes hY
  constructor
  · intro h
    have ht : Tendsto (fun X : ℝ =>
        logScalesException Y X / Real.log X -
          (logScalesException Y X / Real.log X - logScalesExceptionFromTwo Y X / Real.log X))
        atTop (𝓝 (0 : ℝ)) := by simpa only [sub_self] using h.sub he
    apply ht.congr'
    exact Eventually.of_forall (fun X => by ring)
  · intro h
    have ht := he.add h
    simpa only [sub_add_cancel, zero_add] using ht

#print axioms log_density_one_iff_from_two
end LambertDigits.Probability
