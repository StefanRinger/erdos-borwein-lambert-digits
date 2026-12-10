import LambertDigits.Digits.Laws.CompoundCharacteristic

/-!
# The literal independent Poisson realization of marks

For every exact natural mark u, an independent Poisson variable of
intensity πᵤ is constructed on an actual product measure. The weighted
series is almost surely absolutely convergent and in L¹; its law is
identified with the existing compound Poisson column.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology NNReal

namespace LambertDigits.Digits.Laws

noncomputable section

/-- The first moment of a Poisson distribution, including rate zero. -/
theorem hasSum_poisson_firstMoment (r : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ)^n /
      (n.factorial : ℝ) * (n : ℝ)) (r : ℝ) := by
  have hbase : HasSum (fun n : ℕ => (r : ℝ) *
      (Real.exp (-(r : ℝ)) * (r : ℝ)^n / (n.factorial : ℝ))) (r : ℝ) := by
    simpa only [mul_one] using (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  have hsucc : HasSum (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ)^(n+1) /
      ((n+1).factorial : ℝ) * ((n+1 : ℕ) : ℝ)) (r : ℝ) := by
    apply hbase.congr_fun
    intro n
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  have h := (hasSum_nat_add_iff (f := fun n : ℕ =>
    Real.exp (-(r : ℝ)) * (r : ℝ)^n / (n.factorial : ℝ) * (n : ℝ)) 1).mp hsucc
  simpa using h

theorem integrable_poisson_natCast (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa only [Real.norm_natCast] using (hasSum_poisson_firstMoment r).summable

theorem integral_poisson_natCast (r : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r) = (r : ℝ) := by
  rw [integral_poissonMeasure]
  simpa only [smul_eq_mul] using (hasSum_poisson_firstMoment r).tsum_eq

/-- Nonnegative intensity of each exact integer mark, obtained from its actual density. -/
def integerMarkRate (π : MarkDensity) (hπ : marksDensities π) (u : ℕ) : ℝ≥0 :=
  ⟨integerMarkDensity π hπ u, integerMarkDensity_nonneg π hπ u⟩

@[simp] theorem integerMarkRate_coe (π : MarkDensity) (hπ : marksDensities π) (u : ℕ) :
    (integerMarkRate π hπ u : ℝ) = integerMarkDensity π hπ u := rfl

/-- A genuine countable independent family `Pᵤ ~ Pois(πᵤ)`. -/
def independentMarkPoissonLaw (π : MarkDensity) (hπ : marksDensities π) : Measure BinarySample :=
  Measure.infinitePi (fun u : ℕ => poissonMeasure (integerMarkRate π hπ u))

instance independentMarkPoissonLaw_probability (π : MarkDensity) (hπ : marksDensities π) :
    IsProbabilityMeasure (independentMarkPoissonLaw π hπ) := by
  unfold independentMarkPoissonLaw
  infer_instance

theorem hasLaw_markPoisson (π : MarkDensity) (hπ : marksDensities π) (u : ℕ) :
    HasLaw (fun ω : BinarySample => ω u) (poissonMeasure (integerMarkRate π hπ u))
      (independentMarkPoissonLaw π hπ) :=
  (measurePreserving_eval_infinitePi
    (fun u : ℕ => poissonMeasure (integerMarkRate π hπ u)) u).hasLaw

theorem independent_markPoisson (π : MarkDensity) (hπ : marksDensities π) :
    iIndepFun (fun u : ℕ => fun ω : BinarySample => ω u) (independentMarkPoissonLaw π hπ) :=
  iIndepFun_infinitePi (fun _ : ℕ => measurable_id)

def weightedMarkPoissonTerm (u : ℕ) (ω : BinarySample) : ℝ := (u : ℝ) * (ω u : ℝ)

/-- The literal real-valued weighted series `Σᵤ u Pᵤ`. -/
def weightedMarkPoissonSeries (ω : BinarySample) : ℝ := ∑' u : ℕ, weightedMarkPoissonTerm u ω

@[fun_prop] theorem measurable_weightedMarkPoissonTerm (u : ℕ) :
    Measurable (weightedMarkPoissonTerm u) := by
  unfold weightedMarkPoissonTerm
  fun_prop

@[fun_prop] theorem measurable_weightedMarkPoissonSeries : Measurable weightedMarkPoissonSeries :=
  Measurable.tsum measurable_weightedMarkPoissonTerm

theorem weightedMarkPoissonTerm_nonneg (u : ℕ) (ω : BinarySample) :
    0 ≤ weightedMarkPoissonTerm u ω := by
  unfold weightedMarkPoissonTerm
  positivity

theorem integrable_weightedMarkPoissonTerm (π : MarkDensity) (hπ : marksDensities π) (u : ℕ) :
    Integrable (weightedMarkPoissonTerm u) (independentMarkPoissonLaw π hπ) := by
  have h := (measurePreserving_eval_infinitePi
    (fun u : ℕ => poissonMeasure (integerMarkRate π hπ u)) u).integrable_comp_of_integrable
      (integrable_poisson_natCast (integerMarkRate π hπ u))
  exact h.const_mul (u : ℝ)

theorem integral_weightedMarkPoissonTerm (π : MarkDensity) (hπ : marksDensities π) (u : ℕ) :
    (∫ ω, weightedMarkPoissonTerm u ω ∂independentMarkPoissonLaw π hπ) =
      (u : ℝ) * integerMarkDensity π hπ u := by
  unfold weightedMarkPoissonTerm
  rw [integral_const_mul]
  congr 1
  calc
    (∫ ω : BinarySample, (ω u : ℝ) ∂independentMarkPoissonLaw π hπ) =
        ∫ n : ℕ, (n : ℝ) ∂poissonMeasure (integerMarkRate π hπ u) :=
      (hasLaw_markPoisson π hπ u).integral_comp (f := fun n : ℕ => (n : ℝ)) (by fun_prop)
    _ = integerMarkDensity π hπ u := integral_poisson_natCast _

theorem summable_weightedMarkPoissonTerm_ae (π : MarkDensity) (hπ : marksDensities π) :
    ∀ᵐ ω ∂independentMarkPoissonLaw π hπ, Summable (fun u => weightedMarkPoissonTerm u ω) := by
  apply nonnegativeSeries_summable_ae (integrable_weightedMarkPoissonTerm π hπ)
    weightedMarkPoissonTerm_nonneg
  simp_rw [integral_weightedMarkPoissonTerm]
  exact summable_integerMarkDensity_moment π hπ

theorem integrable_weightedMarkPoissonSeries (π : MarkDensity) (hπ : marksDensities π) :
    Integrable weightedMarkPoissonSeries (independentMarkPoissonLaw π hπ) := by
  apply nonnegativeSeries_integrable (integrable_weightedMarkPoissonTerm π hπ)
    weightedMarkPoissonTerm_nonneg
  simp_rw [integral_weightedMarkPoissonTerm]
  exact summable_integerMarkDensity_moment π hπ

theorem integral_weightedMarkPoissonSeries (π : MarkDensity) (hπ : marksDensities π) :
    (∫ ω, weightedMarkPoissonSeries ω ∂independentMarkPoissonLaw π hπ) =
      ∑' u : ℕ, (u : ℝ) * integerMarkDensity π hπ u := by
  unfold weightedMarkPoissonSeries
  rw [← integral_tsum_of_summable_integral_norm (integrable_weightedMarkPoissonTerm π hπ)]
  · simp only [integral_weightedMarkPoissonTerm]
  · simp only [Real.norm_of_nonneg (weightedMarkPoissonTerm_nonneg _ _),
      integral_weightedMarkPoissonTerm]
    exact summable_integerMarkDensity_moment π hπ

theorem integral_weightedMarkPoissonSeries_le_four (π : MarkDensity) (hπ : marksDensities π) :
    (∫ ω, weightedMarkPoissonSeries ω ∂independentMarkPoissonLaw π hπ) ≤ 4 := by
  rw [integral_weightedMarkPoissonSeries]
  exact integerMarkDensity_moment_le_four π hπ

/-- Real law of the literal independent-Poisson weighted series. -/
def weightedMarkPoissonRealLaw (π : MarkDensity) (hπ : marksDensities π) : Measure ℝ :=
  (independentMarkPoissonLaw π hπ).map weightedMarkPoissonSeries

instance weightedMarkPoissonRealLaw_probability (π : MarkDensity) (hπ : marksDensities π) :
    IsProbabilityMeasure (weightedMarkPoissonRealLaw π hπ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_weightedMarkPoissonSeries.aemeasurable).mpr inferInstance

/-- The exact Poisson characteristic function in the paper's `e(t)` convention. -/
theorem integral_poisson_phaseChar (r : ℝ≥0) (t : ℝ) :
    (∫ n : ℕ, phaseChar (t * (n : ℝ)) ∂poissonMeasure r) =
      Complex.exp ((r : ℂ) * (phaseChar t - 1)) := by
  calc
    _ = charFun ((poissonMeasure r).map (fun n : ℕ => (n : ℝ))) (2 * Real.pi * t) := by
      rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro n
      dsimp only
      unfold phaseChar
      congr 1
      push_cast
      ring
    _ = Complex.exp ((r : ℂ) * (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) - 1)) :=
      charFun_map_cast_poissonMeasure r (2 * Real.pi * t)
    _ = _ := by
      unfold phaseChar
      rw [mul_comm (((2 * Real.pi * t : ℝ) : ℂ)) Complex.I]

/-- Finite independence gives the complete finite marked Poisson product. -/
theorem integral_weightedMarkPoissonPartial_phase (π : MarkDensity) (hπ : marksDensities π)
    (t : ℝ) (R : ℕ) :
    (∫ ω, phaseChar (t * ∑ u ∈ range R, weightedMarkPoissonTerm u ω)
        ∂independentMarkPoissonLaw π hπ) =
      Complex.exp (∑ u ∈ range R, (integerMarkDensity π hπ u : ℂ) *
        (phaseChar (t * (u : ℝ)) - 1)) := by
  have hX : iIndepFun (fun u : Fin R => fun ω : BinarySample => ω u)
      (independentMarkPoissonLaw π hπ) :=
    (independent_markPoisson π hπ).precomp (g := fun u : Fin R => (u : ℕ)) Fin.val_injective
  calc
    _ = ∫ ω, ∏ u : Fin R, phaseChar ((t * (u.val : ℝ)) * (ω u : ℝ))
        ∂independentMarkPoissonLaw π hπ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ω
      dsimp only
      rw [mul_sum, phaseChar_sum]
      rw [Fin.prod_univ_eq_prod_range
        (fun u : ℕ => phaseChar ((t * (u : ℝ)) * (ω u : ℝ))) R]
      apply prod_congr rfl
      intro u _
      congr 1
      unfold weightedMarkPoissonTerm
      ring
    _ = ∏ u : Fin R, ∫ ω, phaseChar ((t * (u.val : ℝ)) * (ω u : ℝ))
        ∂independentMarkPoissonLaw π hπ :=
      hX.integral_fun_prod_comp
        (f := fun (u : Fin R) (n : ℕ) => phaseChar ((t * (u.val : ℝ)) * (n : ℝ)))
        (fun u => (measurable_pi_apply (u : ℕ)).aemeasurable)
        (fun _ => Measurable.of_discrete.aestronglyMeasurable)
    _ = ∏ u : Fin R, Complex.exp ((integerMarkDensity π hπ u.val : ℂ) *
        (phaseChar (t * (u.val : ℝ)) - 1)) := by
      apply prod_congr rfl
      intro u _
      calc
        _ = ∫ n : ℕ, phaseChar ((t * (u.val : ℝ)) * (n : ℝ))
            ∂poissonMeasure (integerMarkRate π hπ u) :=
          (hasLaw_markPoisson π hπ u).integral_comp
            (f := fun n : ℕ => phaseChar ((t * (u.val : ℝ)) * (n : ℝ)))
            Measurable.of_discrete.aestronglyMeasurable
        _ = _ := integral_poisson_phaseChar _ _
    _ = _ := by
      rw [← Complex.exp_sum, Fin.sum_univ_eq_sum_range
        (fun u : ℕ => (integerMarkDensity π hπ u : ℂ) * (phaseChar (t * (u : ℝ)) - 1)) R]

/-- Dominated convergence identifies the characteristic function of the actual convergent sum. -/
theorem weightedMarkPoissonSeries_characteristic (π : MarkDensity) (hπ : marksDensities π)
    (t : ℝ) :
    (∫ ω, phaseChar (t * weightedMarkPoissonSeries ω) ∂independentMarkPoissonLaw π hπ) =
      Complex.exp (∑' u : ℕ, (integerMarkDensity π hπ u : ℂ) *
        (phaseChar (t * (u : ℝ)) - 1)) := by
  have hlim : Tendsto (fun R : ℕ =>
      ∫ ω, phaseChar (t * ∑ u ∈ range R, weightedMarkPoissonTerm u ω)
        ∂independentMarkPoissonLaw π hπ) atTop
      (𝓝 (∫ ω, phaseChar (t * weightedMarkPoissonSeries ω)
        ∂independentMarkPoissonLaw π hπ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro R
      apply Measurable.aestronglyMeasurable
      apply continuous_phaseChar.measurable.comp
      fun_prop
    · exact integrable_const 1
    · intro R
      exact Eventually.of_forall (fun ω => (norm_phaseChar _).le)
    · filter_upwards [summable_weightedMarkPoissonTerm_ae π hπ] with ω hω
      exact (continuous_phaseChar.tendsto _).comp (hω.hasSum.tendsto_sum_nat.const_mul t)
  have hexp := (Complex.continuous_exp.tendsto _).comp
    (hasSum_integerMarkDensity_characteristic_sub_one π hπ t).summable.hasSum.tendsto_sum_nat
  simp only [integral_weightedMarkPoissonPartial_phase] at hlim
  exact tendsto_nhds_unique hlim hexp

theorem weightedMarkPoissonRealLaw_characteristic (π : MarkDensity) (hπ : marksDensities π)
    (t : ℝ) :
    (∫ x : ℝ, phaseChar (t * x) ∂weightedMarkPoissonRealLaw π hπ) =
      ∫ u : ℕ, phaseChar (t * (u : ℝ)) ∂tauColumnLaw π hπ := by
  have hm : Measurable (fun x : ℝ => phaseChar (t * x)) :=
    (continuous_phaseChar.comp (continuous_const.mul continuous_id)).measurable
  rw [weightedMarkPoissonRealLaw,
    integral_map measurable_weightedMarkPoissonSeries.aemeasurable hm.aestronglyMeasurable,
    weightedMarkPoissonSeries_characteristic, tauColumnLaw_characteristic]

/-- Conversion between ordinary real characteristic functions and the `2π` convention. -/
theorem real_charFun_eq_phaseChar_integral (μ : Measure ℝ) (t : ℝ) :
    charFun μ t = ∫ x : ℝ, phaseChar ((t / (2 * Real.pi)) * x) ∂μ := by
  rw [charFun_apply_real]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only
  unfold phaseChar
  have heq : 2 * Real.pi * (t / (2 * Real.pi) * x) = t * x := by
    field_simp
  rw [heq]
  congr 1
  push_cast
  ring

/-- The literal independent `Pᵤ` model has exactly the existing compound-Poisson real law. -/
theorem weightedMarkPoissonRealLaw_eq_tauColumnLaw (π : MarkDensity) (hπ : marksDensities π) :
    weightedMarkPoissonRealLaw π hπ = (tauColumnLaw π hπ).map (fun u : ℕ => (u : ℝ)) := by
  let : IsProbabilityMeasure ((tauColumnLaw π hπ).map (fun u : ℕ => (u : ℝ))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  apply Measure.ext_of_charFun
  funext t
  have hm : Measurable (fun x : ℝ => phaseChar ((t / (2 * Real.pi)) * x)) :=
    (continuous_phaseChar.comp (continuous_const.mul continuous_id)).measurable
  rw [real_charFun_eq_phaseChar_integral, real_charFun_eq_phaseChar_integral,
    integral_map (by fun_prop) hm.aestronglyMeasurable]
  exact weightedMarkPoissonRealLaw_characteristic π hπ (t / (2 * Real.pi))

end
end LambertDigits.Digits.Laws

#print axioms LambertDigits.Digits.Laws.hasLaw_markPoisson
#print axioms LambertDigits.Digits.Laws.independent_markPoisson
#print axioms LambertDigits.Digits.Laws.summable_weightedMarkPoissonTerm_ae
#print axioms LambertDigits.Digits.Laws.integrable_weightedMarkPoissonSeries
#print axioms LambertDigits.Digits.Laws.integral_weightedMarkPoissonSeries_le_four
#print axioms LambertDigits.Digits.Laws.weightedMarkPoissonSeries_characteristic
#print axioms LambertDigits.Digits.Laws.weightedMarkPoissonRealLaw_eq_tauColumnLaw
