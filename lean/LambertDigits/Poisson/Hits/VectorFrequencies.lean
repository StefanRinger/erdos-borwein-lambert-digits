import LambertDigits.Poisson.Hits.VectorPointMasses
import LambertDigits.Poisson.Hits.MomentsVectorScales

/-!
# Joint Poisson masses in the original scale and logarithmic normalization

The concrete empirical event identity is imported from the moment
branch. The ball cell represents exactly the indicator a(m)=v.
-/

noncomputable section
open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Topology ENNReal NNReal

namespace LambertDigits.Poisson.Hits
set_option backward.isDefEq.respectTransparency false

theorem vector_point_mass_scales_c_of_weak {r : ℕ}
    (a : ℕ → Fin r → ℕ) (mu : Fin r → ℝ≥0)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hweak : Tendsto (scalesVectorDistribution a) l
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution mu))) (v : Fin r → ℕ) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean (fun n => if a n = v then 1 else 0)) l
      (𝓝 ((∏ j : Fin r, Real.exp (-(mu j : ℝ)) * (mu j : ℝ) ^ (v j) /
        (Nat.factorial (v j) : ℝ) : ℝ) : ℂ)) := by
  have hmass := (Complex.continuous_ofReal.tendsto _).comp
    (poisson_vector_cell_tendsto_of_weak (scalesVectorDistribution a) mu v hweak)
  have hrate : Tendsto (fun Y : ℝ => 1 / Y) l (𝓝 0) := by
    simpa only [one_div] using
      ((tendsto_inv_atTop_zero : Tendsto (fun Y : ℝ => Y⁻¹) atTop (𝓝 0)).mono_left hl)
  have he : Tendsto (fun Y =>
      LambertDigits.Digits.Laws.scaleMean (fun n => if a n = v then 1 else 0) Y -
        (((scalesVectorDistribution a Y : Measure (EuclideanSpace ℝ (Fin r))).real
          (poissonVectorCell v)) : ℂ)) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hrate
    filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono hl] with Y hY
    rw [scales_vector_distribution_event_c a (poissonVectorCell v) measurableSet_ball hY]
    simp only [nat_count_vector_mem_poisson_vector_cell_iff]
    rw [norm_sub_rev]
    apply norm_uniformC_sub_scaleMean_le _ _ hY
    intro n
    split_ifs <;> norm_num
  have hout := hmass.add he
  simpa only [Function.comp_def, add_sub_cancel, add_zero] using hout

theorem vector_point_mass_scales_of_weak {r : ℕ}
    (a : ℕ → Fin r → ℕ) (mu : Fin r → ℝ≥0)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hweak : Tendsto (scalesVectorDistribution a) l
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution mu))) (v : Fin r → ℕ) :
    Tendsto (LambertDigits.Digits.Laws.realScaleMean (fun n => if a n = v then 1 else 0)) l
      (𝓝 (∏ j : Fin r, Real.exp (-(mu j : ℝ)) * (mu j : ℝ) ^ (v j) /
        (Nat.factorial (v j) : ℝ))) := by
  have h := Complex.continuous_re.tendsto _ |>.comp
    (vector_point_mass_scales_c_of_weak a mu hl hweak v)
  change Tendsto (fun Y => (∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
    if a n = v then (1 : ℝ) else 0) / Y) l _
  simpa only [Function.comp_def, LambertDigits.Digits.Laws.scaleMean, Complex.div_ofReal_re,
    Complex.re_sum, apply_ite, Complex.one_re, Complex.zero_re, Complex.ofReal_re] using h

theorem vector_log_density_of_weak {r : ℕ}
    (a : ℕ → Fin r → ℕ) (mu : Fin r → ℝ≥0)
    {Ys : Set ℝ} (hYs : LambertDigits.Digits.Laws.LogFullScaleSet Ys)
    (hweak : Tendsto (scalesVectorDistribution a) (atTop ⊓ 𝓟 Ys)
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution mu))) (v : Fin r → ℕ) :
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Icc 1 ⌊X⌋₊, if a n = v then (1 : ℝ) / n else 0) / Real.log X)
      atTop (𝓝 (∏ j : Fin r, Real.exp (-(mu j : ℝ)) * (mu j : ℝ) ^ (v j) /
        (Nat.factorial (v j) : ℝ))) := by
  have hscale := vector_point_mass_scales_of_weak a mu inf_le_left hweak v
  have h := LambertDigits.Digits.Laws.scale_to_realLogMean (fun n => if a n = v then 1 else 0)
    (C := 1) (by norm_num) (fun n => by split_ifs <;> norm_num) hYs hscale
  simpa only [ite_div, one_div, zero_div] using h

/-- Direct transfer from a joint characteristic limit formula to the
original real scale frequency of each fixed vector. -/
theorem vector_point_mass_scales {r : ℕ}
    (a : ℕ → Fin r → ℕ) (mu : Fin r → ℝ≥0)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hchar : ∀ theta : Fin r → ℝ,
      Tendsto (LambertDigits.Digits.Laws.scaleMean (fun n => windowVectorTest theta (a n))) l
        (𝓝 (poissonVectorCF mu theta))) (v : Fin r → ℕ) :
    Tendsto (LambertDigits.Digits.Laws.realScaleMean (fun n => if a n = v then 1 else 0)) l
      (𝓝 (∏ j : Fin r, Real.exp (-(mu j : ℝ)) * (mu j : ℝ) ^ (v j) /
        (Nat.factorial (v j) : ℝ))) :=
  vector_point_mass_scales_of_weak a mu hl
    (scales_vector_distribution_weak a mu hl hchar) v

/-- The joint logarithmic frequency of the fixed vector at every real
endpoint, with exactly the independent product mass. -/
theorem vector_log_density_of_characteristic {r : ℕ}
    (a : ℕ → Fin r → ℕ) (mu : Fin r → ℝ≥0)
    {Ys : Set ℝ} (hYs : LambertDigits.Digits.Laws.LogFullScaleSet Ys)
    (hchar : ∀ theta : Fin r → ℝ,
      Tendsto (LambertDigits.Digits.Laws.scaleMean (fun n => windowVectorTest theta (a n)))
        (atTop ⊓ 𝓟 Ys) (𝓝 (poissonVectorCF mu theta))) (v : Fin r → ℕ) :
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Icc 1 ⌊X⌋₊, if a n = v then (1 : ℝ) / n else 0) / Real.log X)
      atTop (𝓝 (∏ j : Fin r, Real.exp (-(mu j : ℝ)) * (mu j : ℝ) ^ (v j) /
        (Nat.factorial (v j) : ℝ))) :=
  vector_log_density_of_weak a mu hYs
    (scales_vector_distribution_weak a mu inf_le_left hchar) v

#print axioms vector_point_mass_scales_c_of_weak
#print axioms vector_point_mass_scales_of_weak
#print axioms vector_log_density_of_weak
#print axioms vector_point_mass_scales
#print axioms vector_log_density_of_characteristic

end LambertDigits.Poisson.Hits
