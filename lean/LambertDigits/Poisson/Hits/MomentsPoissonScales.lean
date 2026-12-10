import LambertDigits.Poisson.Hits.MomentsPoissonMasses

/-! # Real scale point masses and logarithmic Poisson densities

Scalar characteristic convergence on scales gives the exact Poisson
mass for every natural hit count. The original scale set is retained.
The final logarithmic transfer is the established theorem from
LambertDigits.Digits.Laws and holds at every real endpoint.
-/

noncomputable section
open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Topology ENNReal NNReal

namespace LambertDigits.Poisson.Hits
set_option backward.isDefEq.respectTransparency false

private theorem poissonProbe_nonempty {Y : ℝ} (hY : 1 ≤ Y) :
    (LambertDigits.Arithmetic.Model.sample Y).Nonempty := by
  have he := (abs_lt.mp (LambertDigits.Arithmetic.Model.sample_card_error (by linarith : 0 ≤ Y))).1
  apply card_pos.mp
  exact_mod_cast (show (0 : ℝ) < (LambertDigits.Arithmetic.Model.sample Y).card by linarith)

/-- At actual scales, the unchanged discrete experiment; small scales
are added solely for totalization. -/
def scalesCountDistribution (a : ℕ → ℕ) (Y : ℝ) : ProbabilityMeasure ℝ :=
  if hY : 1 ≤ Y then
    finsetCountDistribution (LambertDigits.Arithmetic.Model.sample Y) (poissonProbe_nonempty hY) a
  else poissonOneDistribution

theorem scales_count_distribution_char_error (a : ℕ → ℕ) (theta : ℝ)
    {Y : ℝ} (hY : 1 ≤ Y) :
    ‖charFun (scalesCountDistribution a Y : Measure ℝ) theta -
      LambertDigits.Digits.Laws.scaleMean (fun n => LambertDigits.Digits.Laws.expI (theta * a n)) Y‖ ≤ 1 / Y := by
  rw [scalesCountDistribution, dif_pos hY, finset_count_distribution_char_fun]
  exact norm_uniformC_sub_scaleMean_le _ (fun n => (LambertDigits.Digits.Laws.norm_expI _).le) hY

/-- The actual scalar hit count law converges weakly to Poisson(1). -/
theorem scales_count_distribution_weak (a : ℕ → ℕ)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hchar : ∀ theta : ℝ,
      Tendsto (LambertDigits.Digits.Laws.scaleMean (fun n => LambertDigits.Digits.Laws.expI (theta * a n))) l
        (𝓝 (Complex.exp (LambertDigits.Digits.Laws.expI theta - 1)))) :
    Tendsto (scalesCountDistribution a) l (𝓝 poissonOneDistribution) := by
  apply count_weak_of_characteristic
  intro theta
  have hrate : Tendsto (fun Y : ℝ => 1 / Y) l (𝓝 0) := by
    simpa only [one_div] using
      ((tendsto_inv_atTop_zero : Tendsto (fun Y : ℝ => Y⁻¹) atTop (𝓝 0)).mono_left hl)
  have he : Tendsto (fun Y =>
      charFun (scalesCountDistribution a Y : Measure ℝ) theta -
        LambertDigits.Digits.Laws.scaleMean (fun n => LambertDigits.Digits.Laws.expI (theta * a n)) Y) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hrate
    filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono hl] with Y hY
    exact scales_count_distribution_char_error a theta hY
  have hout := (hchar theta).add he
  simpa only [add_sub_cancel, add_zero] using hout

/-- The individual Poisson mass follows from the continuity set with half-integer boundary. -/
theorem scales_count_distribution_point_mass_tendsto (a : ℕ → ℕ)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hchar : ∀ theta : ℝ,
      Tendsto (LambertDigits.Digits.Laws.scaleMean (fun n => LambertDigits.Digits.Laws.expI (theta * a n))) l
        (𝓝 (Complex.exp (LambertDigits.Digits.Laws.expI theta - 1)))) (k : ℕ) :
    Tendsto (fun Y => (scalesCountDistribution a Y : Measure ℝ).real
      (Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2))) l
        (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) := by
  have hm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (scales_count_distribution_weak a hl hchar) (poisson_one_distribution_zero_boundary k)
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (poissonOneDistribution : Measure ℝ)
    (Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)))).comp hm
  change Tendsto (fun Y => (scalesCountDistribution a Y : Measure ℝ).real
    (Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2))) l
    (𝓝 ((poissonOneDistribution : Measure ℝ).real
      (Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)))) at hreal
  rwa [poisson_one_distribution_point_mass] at hreal

/-- Exact transfer to the original scale mass normalized by Y. -/
theorem poisson_point_mass_scales_c (a : ℕ → ℕ)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hchar : ∀ theta : ℝ,
      Tendsto (LambertDigits.Digits.Laws.scaleMean (fun n => LambertDigits.Digits.Laws.expI (theta * a n))) l
        (𝓝 (Complex.exp (LambertDigits.Digits.Laws.expI theta - 1)))) (k : ℕ) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean (fun n => if a n = k then 1 else 0)) l
      (𝓝 ((Real.exp (-1) / (Nat.factorial k : ℝ) : ℝ) : ℂ)) := by
  let E := Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)
  have hmass := (Complex.continuous_ofReal.tendsto _).comp
    (scales_count_distribution_point_mass_tendsto a hl hchar k)
  change Tendsto (fun Y => (((scalesCountDistribution a Y : Measure ℝ).real E) : ℂ))
    l (𝓝 ((Real.exp (-1) / (Nat.factorial k : ℝ) : ℝ) : ℂ)) at hmass
  have hrate : Tendsto (fun Y : ℝ => 1 / Y) l (𝓝 0) := by
    simpa only [one_div] using
      ((tendsto_inv_atTop_zero : Tendsto (fun Y : ℝ => Y⁻¹) atTop (𝓝 0)).mono_left hl)
  have he : Tendsto (fun Y =>
      LambertDigits.Digits.Laws.scaleMean (fun n => if a n = k then 1 else 0) Y -
        (((scalesCountDistribution a Y : Measure ℝ).real E) : ℂ)) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hrate
    filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono hl] with Y hY
    rw [scalesCountDistribution, dif_pos hY]
    change ‖LambertDigits.Digits.Laws.scaleMean (fun n => if a n = k then 1 else 0) Y -
      (((finsetCountDistribution (LambertDigits.Arithmetic.Model.sample Y) (poissonProbe_nonempty hY) a :
        Measure ℝ).real (Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2))) : ℂ)‖ ≤ _
    rw [finset_count_distribution_point_mass, norm_sub_rev]
    apply norm_uniformC_sub_scaleMean_le _ _ hY
    intro n
    split_ifs <;> norm_num
  have hout := hmass.add he
  simpa only [add_sub_cancel, add_zero] using hout

/-- At the count scale, every k has exactly Poisson mass e⁻¹/k!. -/
theorem poisson_point_mass_scales (a : ℕ → ℕ)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hchar : ∀ theta : ℝ,
      Tendsto (LambertDigits.Digits.Laws.scaleMean (fun n => LambertDigits.Digits.Laws.expI (theta * a n))) l
        (𝓝 (Complex.exp (LambertDigits.Digits.Laws.expI theta - 1)))) (k : ℕ) :
    Tendsto (LambertDigits.Digits.Laws.realScaleMean (fun n => if a n = k then 1 else 0)) l
      (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) := by
  have h := Complex.continuous_re.tendsto _ |>.comp (poisson_point_mass_scales_c a hl hchar k)
  change Tendsto (fun Y => (∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
    if a n = k then (1 : ℝ) else 0) / Y) l _
  simpa only [Function.comp_def, LambertDigits.Digits.Laws.scaleMean, Complex.div_ofReal_re,
    Complex.re_sum, apply_ite, Complex.one_re, Complex.zero_re, Complex.ofReal_re] using h

/-- Corollary applied to an arbitrary natural Poisson count.
-/
theorem poisson_log_density_of_characteristic (a : ℕ → ℕ)
    {Ys : Set ℝ} (hYs : LambertDigits.Digits.Laws.LogFullScaleSet Ys)
    (hchar : ∀ theta : ℝ,
      Tendsto (LambertDigits.Digits.Laws.scaleMean (fun n => LambertDigits.Digits.Laws.expI (theta * a n)))
        (atTop ⊓ 𝓟 Ys) (𝓝 (Complex.exp (LambertDigits.Digits.Laws.expI theta - 1)))) (k : ℕ) :
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Icc 1 ⌊X⌋₊, if a n = k then (1 : ℝ) / n else 0) / Real.log X)
        atTop (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) := by
  have hscale := poisson_point_mass_scales a inf_le_left hchar k
  have h := LambertDigits.Digits.Laws.scale_to_realLogMean (fun n => if a n = k then 1 else 0)
    (C := 1) (by norm_num) (fun n => by split_ifs <;> norm_num) hYs hscale
  simpa only [ite_div, one_div, zero_div] using h

/-- A fixed initial shift does not change the scalar limit.
The error 2j/Y is accounted for before taking the limit. -/
theorem scales_limit_of_shift (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {l : Filter ℝ} (hl : l ≤ atTop) (j : ℕ) (b : ℂ)
    (hshift : Tendsto (LambertDigits.Digits.Laws.scaleMean (fun n => a (n + j))) l (𝓝 b)) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean a) l (𝓝 b) := by
  have hrate : Tendsto (fun Y : ℝ => 2 * j / Y) l (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv] using
      (((tendsto_inv_atTop_zero : Tendsto (fun Y : ℝ => Y⁻¹) atTop (𝓝 0)).mono_left hl).const_mul
        (2 * (j : ℝ)))
  have he : Tendsto (fun Y => LambertDigits.Digits.Laws.scaleMean (fun n => a (n + j)) Y -
      LambertDigits.Digits.Laws.scaleMean a Y) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hrate
    filter_upwards [(eventually_gt_atTop (0 : ℝ)).filter_mono hl] with Y hY
    exact norm_scaleMean_shift_sub_le a ha hY j
  have hout := hshift.sub he
  simpa only [sub_sub_cancel, sub_zero] using hout

/-- The window convention j+1 is explicitly reduced to the count at m;
the logarithmic density then holds at every real endpoint. -/
theorem poisson_log_density_of_one_step_characteristic (a : ℕ → ℕ)
    {Ys : Set ℝ} (hYs : LambertDigits.Digits.Laws.LogFullScaleSet Ys)
    (hchar : ∀ theta : ℝ,
      Tendsto (LambertDigits.Digits.Laws.scaleMean (fun n => LambertDigits.Digits.Laws.expI (theta * a (n + 1))))
        (atTop ⊓ 𝓟 Ys) (𝓝 (Complex.exp (LambertDigits.Digits.Laws.expI theta - 1)))) (k : ℕ) :
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Icc 1 ⌊X⌋₊, if a n = k then (1 : ℝ) / n else 0) / Real.log X)
        atTop (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) := by
  apply poisson_log_density_of_characteristic a hYs _ k
  intro theta
  exact scales_limit_of_shift _ (fun n => (LambertDigits.Digits.Laws.norm_expI _).le)
    inf_le_left 1 _ (hchar theta)

#print axioms scales_count_distribution_weak
#print axioms poisson_point_mass_scales
#print axioms poisson_log_density_of_characteristic
#print axioms poisson_log_density_of_one_step_characteristic

end LambertDigits.Poisson.Hits
