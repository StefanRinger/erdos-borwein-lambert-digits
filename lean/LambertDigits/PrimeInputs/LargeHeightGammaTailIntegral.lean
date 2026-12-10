import LambertDigits.PrimeInputs.LargeHeightGammaTail

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace LambertDigits.PrimeInputs

/-- Both tails avoid all Gamma poles, even when the vertical line crosses zero. -/
theorem continuousOn_Gamma_tail (σ : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    ContinuousOn (fun t : ℝ => Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I))
      {t : ℝ | T < |t|} := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  apply (Complex.continuousAt_Gamma _ ?_).comp
  · fun_prop
  · intro n hn
    have hh := congrArg Complex.im hn
    have ht0 : t ≠ 0 := by intro h; subst t; simp only [abs_zero, mem_ofPred_eq] at ht; linarith
    have hEq : t = 0 := by simpa using hh
    exact ht0 hEq

/-- Pure exponential decay is integrable on the entire real line. -/
theorem integrable_exp_neg_abs : Integrable (fun t : ℝ => Real.exp (-|t|)) := by
  have hdom := integrable_poly_exp_abs (c := 1) zero_lt_one
  apply hdom.mono' (by fun_prop)
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hp : (1 : ℝ) ≤ (1 + |t|) ^ (2 : ℕ) := by nlinarith [abs_nonneg t]
  have hm := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-|t|)).le
  simpa only [one_mul, neg_one_mul] using hm

/-- Exact value of the two exponential tails. -/
theorem integral_exp_abs_tail {T : ℝ} (hT : 0 ≤ T) :
    (∫ t : ℝ in {t : ℝ | T < |t|}, Real.exp (-|t|)) = 2 * Real.exp (-T) := by
  have heq : {t : ℝ | T < |t|} = Iio (-T) ∪ Ioi T := by
    ext t
    simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint (Iio (-T)) (Ioi T) := by
    apply disjoint_left.mpr
    intro t ht hn
    have h1 : t < -T := ht
    have h2 : T < t := hn
    linarith
  have hpos : (∫ t : ℝ in Ioi T, Real.exp (-|t|)) = Real.exp (-T) := by
    rw [← integral_exp_neg_Ioi T]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [abs_of_pos (lt_of_le_of_lt hT ht)]
  have hneg : (∫ t : ℝ in Iio (-T), Real.exp (-|t|)) = Real.exp (-T) := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi T]
    simpa only [abs_neg] using hpos
  rw [heq, setIntegral_union hdisj measurableSet_Ioi
    integrable_exp_neg_abs.integrableOn integrable_exp_neg_abs.integrableOn,
    hneg, hpos]
  ring

/-- Gamma is absolutely integrable on the two truncated tails, uniformly
in the permitted closed strip. -/
theorem Gamma_integrableOn_tail {σ T : ℝ} (hσlo : -(1 / 8 : ℝ) ≤ σ)
    (hσhi : σ ≤ 1) (hT : 1 ≤ T) :
    IntegrableOn (fun t : ℝ => Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I))
      {t : ℝ | T < |t|} := by
  obtain ⟨C, hC, hbound⟩ := exists_Gamma_strip_exp_bound
  have hdom := (integrable_exp_neg_abs.const_mul C).integrableOn
    (s := {t : ℝ | T < |t|})
  have hmeas : MeasurableSet {t : ℝ | T < |t|} := by measurability
  apply hdom.mono' ((continuousOn_Gamma_tail σ hT).aestronglyMeasurable hmeas)
  filter_upwards [ae_restrict_mem hmeas] with t ht
  exact hbound σ t hσlo hσhi (hT.trans (le_of_lt (show T < |t| from ht)))

/-- Uniform two-sided Gamma-tail estimate with the same fixed exponential
rate used for the truncation height T=4λ. -/
theorem exists_Gamma_tail_integral_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ,
      -(1 / 8 : ℝ) ≤ σ → σ ≤ 1 → 1 ≤ T →
      (∫ t : ℝ in {t : ℝ | T < |t|},
        ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤
          2 * C * Real.exp (-T) := by
  obtain ⟨C, hC, hbound⟩ := exists_Gamma_strip_exp_bound
  refine ⟨C, hC, ?_⟩
  intro σ T hσlo hσhi hT
  calc
    _ ≤ ∫ t : ℝ in {t : ℝ | T < |t|}, C * Real.exp (-|t|) := by
      apply setIntegral_mono_of_nonneg
      · intro t _ht
        exact norm_nonneg _
      · intro t ht
        exact hbound σ t hσlo hσhi (hT.trans (le_of_lt (show T < |t| from ht)))
      · exact (integrable_exp_neg_abs.const_mul C).integrableOn
    _ = _ := by
      rw [integral_const_mul, integral_exp_abs_tail (by linarith : 0 ≤ T)]
      ring

#print axioms exists_Gamma_tail_integral_bound
#print axioms Gamma_integrableOn_tail

end LambertDigits.PrimeInputs
