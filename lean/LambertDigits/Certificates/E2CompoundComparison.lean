import LambertDigits.Certificates.E2HeadParity

/-!
# Comparing mark laws and compound Poisson laws

A one-sided normalized test takes values in `[0,1]`. For `J` independent
coordinates, the comparison increases by at most a factor of `J`.
For an independent Poisson count of mean one, integrating over the
count removes this factor again.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

namespace LambertDigits.Certificates

noncomputable section

/-- Comparison of all `[0,1]`-valued tests on the discrete mark space. -/
def UnitTestClose (μ ν : Measure ℕ) (ε : ℝ) : Prop :=
  ∀ f : ℕ → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ ε

theorem integrable_unitTest {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (hfm : Measurable f)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable f μ := by
  apply (integrable_const (1 : ℝ)).mono' hfm.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf x).1] using (hf x).2

theorem integral_unitTest_bounds {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) (hfm : Measurable f)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ (∫ x, f x ∂μ) ∧ (∫ x, f x ∂μ) ≤ 1 := by
  refine ⟨integral_nonneg fun x => (hf x).1, ?_⟩
  have h := integral_mono (integrable_unitTest μ f hfm hf)
    (integrable_const (1 : ℝ)) (fun x => (hf x).2)
  simpa only [integral_const, probReal_univ, one_smul] using h

theorem UnitTestClose.nonneg {μ ν : Measure ℕ} {ε : ℝ}
    (h : UnitTestClose μ ν ε) : 0 ≤ ε := by
  simpa using h (fun _ => 0) (fun _ => by norm_num)

theorem UnitTestClose.symm {μ ν : Measure ℕ} {ε : ℝ}
    (h : UnitTestClose μ ν ε) : UnitTestClose ν μ ε := by
  intro f hf
  simpa only [abs_sub_comm] using h f hf

theorem finiteColumnLaw_integral_cons (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (J : ℕ) (f : (Fin (J + 1) → ℕ) → ℝ)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    (∫ a, f a ∂finiteColumnLaw ρ (J + 1)) =
      ∫ n : ℕ, ∫ a, f (Fin.cons n a) ∂finiteColumnLaw ρ J ∂ρ := by
  let F : ℕ × (Fin J → ℕ) → ℝ := fun z => f (Fin.cons z.1 z.2)
  have hFm : Measurable F := measurable_of_countable _
  have hFi := integrable_unitTest (ρ.prod (finiteColumnLaw ρ J)) F hFm
    (fun z => hf (Fin.cons z.1 z.2))
  calc
    _ = ∫ a, F (a 0, Fin.tail a) ∂finiteColumnLaw ρ (J + 1) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun a => by simp only [F, Fin.cons_self_tail]
    _ = ∫ z, F z ∂ρ.prod (finiteColumnLaw ρ J) := by
      simpa only [Function.comp_apply] using
        (finiteColumnLaw_head_tail ρ J).hasLaw.integral_comp hFm.aestronglyMeasurable
    _ = _ := integral_prod F hFi

/-- A coordinate replacement costs at most `ε`; exactly `J` replacements occur. -/
theorem UnitTestClose.finiteColumns {μ ν : Measure ℕ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ}
    (h : UnitTestClose μ ν ε) (J : ℕ) (f : (Fin J → ℕ) → ℝ)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    |(∫ a, f a ∂finiteColumnLaw μ J) -
        ∫ a, f a ∂finiteColumnLaw ν J| ≤ (J : ℝ) * ε := by
  induction J with
  | zero =>
      have heq : f = fun _ => f (fun i : Fin 0 => Fin.elim0 i) := by
        funext a
        exact congrArg f (Subsingleton.elim _ _)
      rw [heq]
      simp
  | succ J ih =>
      rw [finiteColumnLaw_integral_cons μ J f hf,
        finiteColumnLaw_integral_cons ν J f hf]
      let gμ : ℕ → ℝ := fun n => ∫ a, f (Fin.cons n a) ∂finiteColumnLaw μ J
      let gν : ℕ → ℝ := fun n => ∫ a, f (Fin.cons n a) ∂finiteColumnLaw ν J
      have hgμ : ∀ n, 0 ≤ gμ n ∧ gμ n ≤ 1 := fun n =>
        integral_unitTest_bounds _ _ (measurable_of_countable _) (fun a => hf _)
      have hgν : ∀ n, 0 ≤ gν n ∧ gν n ≤ 1 := fun n =>
        integral_unitTest_bounds _ _ (measurable_of_countable _) (fun a => hf _)
      have hμi : Integrable gμ μ := integrable_unitTest μ gμ (measurable_of_countable _) hgμ
      have hνi : Integrable gν μ := integrable_unitTest μ gν (measurable_of_countable _) hgν
      have hfirst : |(∫ n, gμ n ∂μ) - ∫ n, gν n ∂μ| ≤ (J : ℝ) * ε := by
        rw [← integral_sub hμi hνi]
        have hbound : ∀ᵐ n ∂μ, ‖gμ n - gν n‖ ≤ (J : ℝ) * ε :=
          Eventually.of_forall fun n => by
            simpa only [Real.norm_eq_abs, gμ, gν] using
              ih (fun a => f (Fin.cons n a)) (fun a => hf _)
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
          norm_integral_le_of_norm_le_const hbound
      have hsecond := h gν hgν
      change |(∫ n, gμ n ∂μ) - ∫ n, gν n ∂ν| ≤ _
      calc
        _ ≤ |(∫ n, gμ n ∂μ) - ∫ n, gν n ∂μ| +
            |(∫ n, gν n ∂μ) - ∫ n, gν n ∂ν| := abs_sub_le _ _ _
        _ ≤ (J : ℝ) * ε + ε := add_le_add hfirst hsecond
        _ = _ := by push_cast; ring

theorem UnitTestClose.prefixCarryEven {μ ν : Measure ℕ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ}
    (h : UnitTestClose μ ν ε) (J : ℕ) :
    |prefixCarryEvenProbability μ J - prefixCarryEvenProbability ν J| ≤ (J : ℝ) * ε := by
  rw [prefixCarryEvenProbability_eq_integral, prefixCarryEvenProbability_eq_integral]
  apply h.finiteColumns J
  intro a
  unfold prefixCarryEvenIndicator
  split_ifs <;> norm_num

/-- Conditioning a bounded test on the actual Poisson count gives finite products. -/
theorem compoundPoissonLaw_integral_unitTest (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (f : ℕ → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    (∫ y, f y ∂LambertDigits.Digits.Laws.compoundPoissonLaw ν) =
      ∫ n : ℕ, ∫ a : Fin n → ℕ, f (∑ j, a j) ∂finiteColumnLaw ν n
        ∂LambertDigits.Digits.Laws.poissonOne := by
  have hfm : Measurable f := measurable_of_countable _
  rw [LambertDigits.Digits.Laws.compoundPoissonLaw,
    integral_map LambertDigits.Digits.Laws.measurable_compoundPoissonValue.aemeasurable
      hfm.aestronglyMeasurable]
  have hFi : Integrable (fun z => f (LambertDigits.Digits.Laws.compoundPoissonValue z))
      (LambertDigits.Digits.Laws.compoundSampleMeasure ν) :=
    integrable_unitTest _ _ (hfm.comp LambertDigits.Digits.Laws.measurable_compoundPoissonValue)
      (fun z => hf _)
  rw [LambertDigits.Digits.Laws.compoundSampleMeasure, integral_prod _ hFi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro n
  have hmp : MeasurePreserving
      (fun (ω : LambertDigits.Digits.Laws.BinarySample) (j : Fin n) => ω j.val)
      (LambertDigits.Digits.Laws.columnProduct ν) (finiteColumnLaw ν n) :=
    ⟨by fun_prop, columnProduct_map_finiteColumns ν n⟩
  have hm : Measurable (fun a : Fin n → ℕ => f (∑ j, a j)) := measurable_of_countable _
  simpa only [Function.comp_apply, LambertDigits.Digits.Laws.compoundPoissonValue,
    Fin.sum_univ_eq_sum_range] using hmp.hasLaw.integral_comp hm.aestronglyMeasurable

/-- Rate one costs exactly the mark-test error, since the Poisson count has mean one. -/
theorem UnitTestClose.compoundPoisson {μ ν : Measure ℕ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ}
    (h : UnitTestClose μ ν ε) :
    UnitTestClose (LambertDigits.Digits.Laws.compoundPoissonLaw μ) (LambertDigits.Digits.Laws.compoundPoissonLaw ν) ε := by
  intro f hf
  rw [compoundPoissonLaw_integral_unitTest μ f hf,
    compoundPoissonLaw_integral_unitTest ν f hf]
  let gμ : ℕ → ℝ := fun n => ∫ a : Fin n → ℕ, f (∑ j, a j) ∂finiteColumnLaw μ n
  let gν : ℕ → ℝ := fun n => ∫ a : Fin n → ℕ, f (∑ j, a j) ∂finiteColumnLaw ν n
  have hgμ : ∀ n, 0 ≤ gμ n ∧ gμ n ≤ 1 := fun n =>
    integral_unitTest_bounds _ _ (measurable_of_countable _) (fun a => hf _)
  have hgν : ∀ n, 0 ≤ gν n ∧ gν n ≤ 1 := fun n =>
    integral_unitTest_bounds _ _ (measurable_of_countable _) (fun a => hf _)
  have hμi := integrable_unitTest LambertDigits.Digits.Laws.poissonOne gμ (measurable_of_countable _) hgμ
  have hνi := integrable_unitTest LambertDigits.Digits.Laws.poissonOne gν (measurable_of_countable _) hgν
  change |(∫ n, gμ n ∂LambertDigits.Digits.Laws.poissonOne) - ∫ n, gν n ∂LambertDigits.Digits.Laws.poissonOne| ≤ ε
  rw [← integral_sub hμi hνi]
  have hb : ∀ᵐ n ∂LambertDigits.Digits.Laws.poissonOne, ‖gμ n - gν n‖ ≤ (n : ℝ) * ε :=
    Eventually.of_forall fun n => by
      simpa only [Real.norm_eq_abs, gμ, gν] using
        h.finiteColumns n (fun a => f (∑ j, a j)) (fun a => hf _)
  have hnorm := norm_integral_le_of_norm_le
    (LambertDigits.Digits.Laws.integrable_poissonOne_natCast.mul_const ε) hb
  simpa only [Real.norm_eq_abs, integral_mul_const,
    LambertDigits.Digits.Laws.integral_poissonOne_natCast, one_mul] using hnorm

end
end LambertDigits.Certificates

#check @LambertDigits.Certificates.UnitTestClose.finiteColumns
#print axioms LambertDigits.Certificates.UnitTestClose.finiteColumns
#check @LambertDigits.Certificates.UnitTestClose.compoundPoisson
#print axioms LambertDigits.Certificates.UnitTestClose.compoundPoisson
#check @LambertDigits.Certificates.UnitTestClose.prefixCarryEven
#print axioms LambertDigits.Certificates.UnitTestClose.prefixCarryEven
