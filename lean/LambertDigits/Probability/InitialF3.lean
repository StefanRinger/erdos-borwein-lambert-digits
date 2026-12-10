import LambertDigits.Probability.InitialF1F2

/-! F3 with the unchanged random cell set over a measurable initial space. -/
noncomputable section
open scoped BigOperators Classical
open Finset MeasureTheory
namespace LambertDigits.Probability
namespace MeasurableReadField
variable {Ω : Type*} [MeasurableSpace Ω] {J k : ℕ} (F : MeasurableReadField Ω J k)
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Every fixed finite path observable has an integrable fiber expectation. -/
theorem expectation_constant_integrable (f : path J k → ℝ) :
    Integrable (fun s => expectation ((F.field s).P ()) f) μ := by
  apply integrable_of_abs_bound μ
    (F.expectation_measurable (fun _ => f) (fun _ => measurable_const)) (∑ x, |f x|)
  intro s
  exact abs_expectation_le_constant ((F.field s).law ()) f _
    (fun x => Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ x))

theorem P2_integrable : Integrable (fun s => (F.field s).P2) μ := by
  simp only [ReadField.P2, Fintype.sum_unique, F.unit_π, one_mul]
  exact integrable_finset_sum _ (fun a _ =>
    F.expectation_constant_integrable μ (fun x => N x a * (N x a - 1)))

theorem target_abs_le (lam : Ω → Fin J → ℝ) {L : ℝ}
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L)
    (s : Ω) (a : Fin J) : |lam s a| ≤ |L| := by
  rw [abs_of_nonneg (hlam0 s a)]
  exact (hlamL s a).trans (le_abs_self L)

theorem target_integrable (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a)) {L : ℝ}
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L) (a : Fin J) :
    Integrable (fun s => lam s a) μ :=
  integrable_of_abs_bound μ (hlam a) |L| (fun s => target_abs_le lam hlam0 hlamL s a)

theorem Flambda_integrable (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a)) {L : ℝ}
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L) :
    Integrable (fun s => (F.field s).Flambda (fun _ => lam s)) μ := by
  simp only [ReadField.Flambda, Fintype.sum_unique, F.unit_π, one_mul]
  apply integrable_finset_sum
  intro a _
  exact (F.expectation_constant_integrable μ (fun x => N x a)).bdd_mul
    (hlam a).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun s => by
      simpa only [Real.norm_eq_abs] using target_abs_le lam hlam0 hlamL s a))

theorem Qlambda_integrable (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a)) {L : ℝ}
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L) :
    Integrable (fun s => (F.field s).Qlambda (fun _ => lam s)) μ := by
  simp only [ReadField.Qlambda, Fintype.sum_unique, F.unit_π, one_mul]
  apply integrable_finset_sum
  intro a _
  simpa only [pow_two] using (target_integrable μ lam hlam hlam0 hlamL a).mul_bdd
    (hlam a).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun s => by
      simpa only [Real.norm_eq_abs] using target_abs_le lam hlam0 hlamL s a))

/-- The random stopping decision remains inside the path expectation. -/
theorem stop_error_measurable (A L : ℝ) (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a)) :
    Measurable (fun s => (F.field s).stopError A L (fun _ => lam s)) := by
  simp only [ReadField.stop_error_eq, Fintype.sum_unique, F.unit_π, one_mul]
  apply Finset.measurable_sum
  intro a _
  apply F.expectation_measurable
  intro x
  change Measurable (fun s => if a ∈ (F.field s).stopCells A () x
    then (A - 1 - L)^2 else ((F.field s).Lambda () x a - lam s a)^2)
  have hm : MeasurableSet {s : Ω | a ∈ (F.field s).stopCells A () x} := by
    simpa only [ReadField.stopCells, Finset.mem_filter, Finset.mem_univ, true_and] using
      measurableSet_lt measurable_const (F.lambda_measurable x a)
  exact Measurable.ite hm measurable_const (((F.lambda_measurable x a).sub (hlam a)).pow_const 2)

/-- F3 before the DV conclusion, pointwise in the initial data. -/
theorem stopped_fiber_without_dv (A L : ℝ) (lam : Ω → Fin J → ℝ)
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L)
    (hA : L + 1 < A) (s : Ω) :
    (F.field s).stopError A L (fun _ => lam s) + 2 * F.innovationResponse A lam s ≤
      (F.field s).P2 - 2 * (F.field s).Flambda (fun _ => lam s) +
        (F.field s).Qlambda (fun _ => lam s) + (F.field s).S2 := by
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin J)))
    (fun a _ => (F.field s).stopped_cell A L (lam s a) () a
      (hlam0 s a) (hlamL s a) hA)
  simpa only [ReadField.stop_error_eq, ReadField.P2, ReadField.Flambda,
    ReadField.Qlambda, ReadField.S2, ReadField.s2At, Fintype.sum_unique,
    F.unit_π, one_mul, innovationResponse, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc] using h

theorem stop_error_integrable (A L : ℝ) (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a))
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L)
    (hA : L + 1 < A) :
    Integrable (fun s => (F.field s).stopError A L (fun _ => lam s)) μ := by
  apply integrable_of_le_of_le (F.stop_error_measurable A L lam hlam).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun s => (F.field s).stop_error_nonneg A L (fun _ => lam s)))
    (Filter.Eventually.of_forall (fun s =>
      show (F.field s).stopError A L (fun _ => lam s) ≤
        (F.field s).P2 - 2 * (F.field s).Flambda (fun _ => lam s) +
        (F.field s).Qlambda (fun _ => lam s) + (F.field s).S2 -
        2 * F.innovationResponse A lam s from by
          have h := F.stopped_fiber_without_dv A L lam hlam0 hlamL hA s
          linarith)) (integrable_const 0)
  exact (((F.P2_integrable μ).sub ((F.Flambda_integrable μ lam hlam hlam0 hlamL).const_mul 2)).add
    (F.Qlambda_integrable μ lam hlam hlam0 hlamL)).add (F.S2_integrable μ) |>.sub
      ((F.innovation_response_integrable μ A lam).const_mul 2)

/-- The averaged ordered factorial pair count. -/
def p2Mean : ℝ := ∫ s, (F.field s).P2 ∂μ

/-- The averaged target-weighted first moment. -/
def flambdaMean (lam : Ω → Fin J → ℝ) : ℝ :=
  ∫ s, (F.field s).Flambda (fun _ => lam s) ∂μ

/-- The averaged square of the targets chosen in advance. -/
def qlambdaMean (lam : Ω → Fin J → ℝ) : ℝ :=
  ∫ s, (F.field s).Qlambda (fun _ => lam s) ∂μ

/-- F3 with an actual measurable initial mixture and the same explicit constants. -/
theorem stopped_cell_inequality_mean {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ)
    {A L : ℝ} (hA0 : 0 < A) (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a))
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L)
    (hA : L + 1 < A) :
    (∫ s, (F.field s).stopError A L (fun _ => lam s) ∂μ) ≤
      F.p2Mean μ - 2 * F.flambdaMean μ lam + F.qlambdaMean μ lam + F.s2Mean μ +
      2 * ((c : ℝ) * F.kMean μ + 2 * Real.sqrt ((c : ℝ) * A * I * F.kMean μ)) := by
  have hP := F.P2_integrable μ
  have hF := F.Flambda_integrable μ lam hlam hlam0 hlamL
  have hQ := F.Qlambda_integrable μ lam hlam hlam0 hlamL
  have hS := F.S2_integrable μ
  have hR := F.innovation_response_integrable μ A lam
  have hSt := F.stop_error_integrable μ A L lam hlam hlam0 hlamL hA
  have h := integral_mono (hSt.add (hR.const_mul 2))
    (((hP.sub (hF.const_mul 2)).add hQ).add hS)
    (F.stopped_fiber_without_dv A L lam hlam0 hlamL hA)
  change (∫ s, (F.field s).stopError A L (fun _ => lam s) +
    2 * F.innovationResponse A lam s ∂μ) ≤
    (∫ s, (F.field s).P2 - 2 * (F.field s).Flambda (fun _ => lam s) +
      (F.field s).Qlambda (fun _ => lam s) + (F.field s).S2 ∂μ) at h
  rw [integral_add hSt (hR.const_mul 2), integral_const_mul] at h
  have e1 : (∫ s, (F.field s).P2 - 2 * (F.field s).Flambda (fun _ => lam s) ∂μ) =
      (∫ s, (F.field s).P2 ∂μ) - 2 * (∫ s, (F.field s).Flambda (fun _ => lam s) ∂μ) := by
    rw [integral_sub hP (hF.const_mul 2), integral_const_mul]
  have e2 : (∫ s, (F.field s).P2 - 2 * (F.field s).Flambda (fun _ => lam s) +
      (F.field s).Qlambda (fun _ => lam s) ∂μ) =
      (∫ s, (F.field s).P2 - 2 * (F.field s).Flambda (fun _ => lam s) ∂μ) +
      (∫ s, (F.field s).Qlambda (fun _ => lam s) ∂μ) := by
    exact integral_add (hP.sub (hF.const_mul 2)) hQ
  have e3 : (∫ s, (F.field s).P2 - 2 * (F.field s).Flambda (fun _ => lam s) +
      (F.field s).Qlambda (fun _ => lam s) + (F.field s).S2 ∂μ) =
      (∫ s, (F.field s).P2 - 2 * (F.field s).Flambda (fun _ => lam s) +
        (F.field s).Qlambda (fun _ => lam s) ∂μ) + (∫ s, (F.field s).S2 ∂μ) := by
    exact integral_add ((hP.sub (hF.const_mul 2)).add hQ) hS
  rw [e3, e2, e1] at h
  have hD := (abs_le.mp (F.thinning_mean μ G hK hA0 lam)).1
  change _ ≤ F.p2Mean μ - 2 * F.flambdaMean μ lam + F.qlambdaMean μ lam +
    F.s2Mean μ at h
  linarith

#print axioms stopped_fiber_without_dv
#print axioms stop_error_integrable
#print axioms stopped_cell_inequality_mean
end MeasurableReadField
end LambertDigits.Probability
