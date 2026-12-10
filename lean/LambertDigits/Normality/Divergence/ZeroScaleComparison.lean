import LambertDigits.Normality.Divergence.ActiveScaleComparison

/-! # The active mass on a fixed multiple of the resonant scale -/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Normality.Divergence

/-- Paper: app:zero-blocks (Appendix F.4), the full prime reciprocal
mass on a fixed multiplicative window tends to zero.
-/
theorem fixedPrimeWindow_tendsto_zero {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun x : ℝ => LambertDigits.Arithmetic.Model.primeWindow x (c * x)) atTop (𝓝 0) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hquot : Tendsto (fun x : ℝ => Real.log (c * x) / Real.log x)
      atTop (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => 1 + Real.log c / Real.log x)
        atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        (Real.tendsto_log_atTop.const_div_atTop (Real.log c))
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [Real.log_mul hc0.ne' hx0.ne']
    field_simp [(Real.log_pos hx).ne']
    ring
  have hlog : Tendsto (fun x : ℝ => Real.log (Real.log (c * x)) -
      Real.log (Real.log x)) atTop (𝓝 0) := by
    have h := hquot.log one_ne_zero
    simp only [Real.log_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hcx : 1 < c * x := hx.trans_le (by nlinarith)
    exact Real.log_div (Real.log_pos hcx).ne' (Real.log_pos hx).ne'
  have hM := LambertDigits.Arithmetic.Model.mertens_window_tendsto (fun x : ℝ => x)
    (fun x : ℝ => c * x) tendsto_id
    (Filter.Tendsto.const_mul_atTop hc0 tendsto_id)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; nlinarith)
  have h := hM.add hlog
  simpa only [sub_add_cancel, add_zero] using h

/-- Paper: app:zero-blocks (Appendix F.4), the literal identity
A(cN)=A(N)+o(1) for every fixed c≥1, for an arbitrary active set.
-/
theorem activeMass_fixedDifference_tendsto_zero (P : Set ℕ) {c : ℝ}
    (hc : 1 ≤ c) :
    Tendsto (fun x : ℝ => activeMass P (c * x) - activeMass P x)
      atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (fixedPrimeWindow_tendsto_zero hc)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (activeMass_sub_bounds P hx (by nlinarith)).1
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (activeMass_sub_bounds P hx (by nlinarith)).2

/-- Paper: app:zero-blocks (Appendix F.4), the same active comparison
on every natural scale, with no density or divergence-rate hypothesis.
-/
theorem activeMass_fixedDifference_nat_tendsto_zero (P : Set ℕ) {c : ℝ}
    (hc : 1 ≤ c) :
    Tendsto (fun N : ℕ => activeMass P (c * (N : ℝ)) - activeMass P (N : ℝ))
      atTop (𝓝 0) :=
  (activeMass_fixedDifference_tendsto_zero P hc).comp tendsto_natCast_atTop_atTop

/-- Paper: app:zero-blocks (Appendix F.4), transfer of the active
fractional-moment factor to the true output scale.
-/
theorem eventually_exp_activeMass_fixed_le (P : Set ℕ) {c ε : ℝ}
    (hc : 1 ≤ c) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      Real.exp (activeMass P (c * (N : ℝ)) / 2) ≤
        Real.exp (ε / 2) * Real.exp (activeMass P (N : ℝ) / 2) := by
  filter_upwards [(activeMass_fixedDifference_nat_tendsto_zero P hc).eventually
    (gt_mem_nhds hε)] with N hN
  calc
    _ ≤ Real.exp (ε / 2 + activeMass P (N : ℝ) / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = _ := Real.exp_add _ _

#check fixedPrimeWindow_tendsto_zero
#check activeMass_fixedDifference_tendsto_zero
#check activeMass_fixedDifference_nat_tendsto_zero
#check eventually_exp_activeMass_fixed_le
#print axioms fixedPrimeWindow_tendsto_zero
#print axioms activeMass_fixedDifference_tendsto_zero
#print axioms activeMass_fixedDifference_nat_tendsto_zero
#print axioms eventually_exp_activeMass_fixed_le

end LambertDigits.Normality.Divergence
