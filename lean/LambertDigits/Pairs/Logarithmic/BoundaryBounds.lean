import LambertDigits.Pairs.Logarithmic.Counting

/-! # Vanishing counting boundaries and cumulative limits

Inputs are solely the finite identities
written out in the preceding module and the existing standard limits
for the logarithm and natural floor.
-/

noncomputable section
open Filter
open scoped Topology Classical

namespace LambertDigits.Pairs.Logarithmic

/-- The natural floor does not change the linear main term. -/
theorem floor_div_tendsto :
    Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop

/-- The source boundary is sublinear at all real scales. -/
theorem D_div_tendsto :
    Tendsto (fun x : ℝ => (D x : ℝ) / x) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.logb 2 x / x) atTop (𝓝 0) := by
    simpa only [id_eq] using
      (Real.isLittleO_logb_id_atTop (b := (2 : ℝ))).tendsto_div_nhds_zero
  apply squeeze_zero' ?_ ?_ hlog
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_le_div_of_nonneg_right (D_le_logb hx) (by linarith)

/-- The quadratic logarithmic cross boundary vanishes relative to the scale. -/
theorem logb_sq_div_tendsto :
    Tendsto (fun x : ℝ => (Real.logb 2 x) ^ 2 / x) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h := hlog.div_const (Real.log 2 ^ 2)
  simp only [zero_div] at h
  convert h using 1
  ext x
  simp only [Real.logb, div_pow]
  ring

theorem Q_div_tendsto :
    Tendsto (fun u : ℝ => (Q u : ℝ) / u) atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ logb_sq_div_tendsto
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    exact div_le_div_of_nonneg_right (Q_le_logb_sq hu) (by linarith)

/-- The N1 limit follows on every scale filter from singleton density.
The count-law threshold is not made uniform over filters or functions. -/
theorem N1_tendsto_of_singletons {l : Filter ℝ} (hl : l ≤ atTop)
    (hS : Tendsto (fun x : ℝ => (Sk 1 x : ℝ) / x) l (𝓝 (Real.exp (-1)))) :
    Tendsto (fun x : ℝ => (N1 x : ℝ) / x) l (𝓝 (1 - Real.exp (-1))) := by
  have h := ((floor_div_tendsto.mono_left hl).sub hS).sub
    (D_div_tendsto.mono_left hl)
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [(eventually_ge_atTop (0 : ℝ)).filter_mono hl] with x hx
  rw [N1_eq_floor_sub_S1_sub_D hx]
  ring

/-- The cumulative all-scale limit gives collision density at each
individual source scale. Cross pairs are removed first. -/
theorem Cplus_tendsto_of_N2_tendsto
    (hN : Tendsto (fun x : ℝ => (N2 x : ℝ) / x) atTop (𝓝 (1 / 2))) :
    Tendsto LambertDigits.Arithmetic.Model.Cplus atTop (𝓝 (1 / 2)) := by
  have hdouble : Tendsto (fun u : ℝ => (N2 (2 * u) : ℝ) / (2 * u))
      atTop (𝓝 (1 / 2)) :=
    hN.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h := ((hdouble.const_mul 2).sub hN).sub Q_div_tendsto
  
  have hlim : Tendsto (fun u : ℝ =>
      2 * ((N2 (2 * u) : ℝ) / (2 * u)) - (N2 u : ℝ) / u - (Q u : ℝ) / u)
      atTop (𝓝 (1 / 2)) := by
    convert h using 1 <;> norm_num
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have heq := N2_increment_eq hu
  calc
    2 * ((N2 (2 * u) : ℝ) / (2 * u)) - (N2 u : ℝ) / u - (Q u : ℝ) / u =
        ((N2 (2 * u) : ℝ) - (N2 u : ℝ) - (Q u : ℝ)) / u := by
      field_simp [hu.ne'] <;> ring
    _ = LambertDigits.Arithmetic.Model.Cplus u := by
      apply (div_eq_iff hu.ne').mpr
      nlinarith [heq]

#print axioms floor_div_tendsto
#print axioms D_div_tendsto
#print axioms logb_sq_div_tendsto
#print axioms Q_div_tendsto
#print axioms N1_tendsto_of_singletons
#print axioms Cplus_tendsto_of_N2_tendsto

end LambertDigits.Pairs.Logarithmic
