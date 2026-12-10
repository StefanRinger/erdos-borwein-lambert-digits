import LambertDigits.Foundations.Analytic.RealZeroSieveScales

noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:zero:laws (Lemma F.23), a fixed logarithmic power is absorbed on the original real source.
-/
theorem realLogPowerNegativeRpowTendsto (m:ℕ) {a:ℝ} (ha:0<a) :
    Tendsto (fun N:ℝ=>Real.log N^m*N^(-a)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (m:ℝ) ha).tendsto_div_nhds_zero
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with N hN
  simp only [Real.rpow_natCast,Real.rpow_neg hN,div_eq_mul_inv]

/-- Paper: lem:zero:laws (Lemma F.23), the double logarithm estimate retains real N.
-/
theorem realLogLogPowerNegativeRpowTendsto (m:ℕ) {a:ℝ} (ha:0<a) :
    Tendsto (fun N:ℝ=>Real.log (Real.log N)^m*N^(-a)) atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (realLogPowerNegativeRpowTendsto m ha)
  · filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 0,
      eventually_ge_atTop (1:ℝ)] with N hlog hN
    exact mul_nonneg (pow_nonneg hlog _) (Real.rpow_nonneg (zero_le_one.trans hN) _)
  · filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 0,
      eventually_ge_atTop (1:ℝ)] with N hlog hN
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zero_le_one.trans hN) _)
    exact pow_le_pow_left₀ hlog (Real.log_le_self (Real.log_nonneg hN)) m

/-- Paper: lem:zero:laws (Lemma F.23), any logarithmically bounded integer window is harmless on the original real source.
-/
theorem realBoundedWindowPowerNegativeRpowTendsto
    (S:ℝ→ℕ) (A:ℝ) (hA:0≤A) (m:ℕ) {a:ℝ} (ha:0<a)
    (hS:∀ᶠN:ℝ in atTop,(S N:ℝ)≤A*Real.log (Real.log N)) :
    Tendsto (fun N:ℝ=>(S N:ℝ)^m*N^(-a)) atTop (𝓝 0) := by
  have hlim := (realLogLogPowerNegativeRpowTendsto m ha).const_mul (A^m)
  simp only [mul_zero] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with N hN
    positivity
  · filter_upwards [hS,eventually_ge_atTop (0:ℝ)] with N hs hN
    calc
      _ ≤ (A*Real.log (Real.log N))^m*N^(-a) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs m)
          (Real.rpow_nonneg hN _)
      _ = _ := by rw [mul_pow]; ring

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.realLogPowerNegativeRpowTendsto
#print axioms LambertDigits.Foundations.Analytic.realLogLogPowerNegativeRpowTendsto
#print axioms LambertDigits.Foundations.Analytic.realBoundedWindowPowerNegativeRpowTendsto
