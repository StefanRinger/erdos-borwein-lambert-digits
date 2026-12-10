import LambertDigits.Probability.InitialWindowMeasurable
import LambertDigits.Probability.Subfamily

/-!
# Measurable cell subfamilies under the original filtration

T is chosen solely by the measurable initial value. All rates, compensators
and stopping events come unchanged from `F.field s`. Neither a projection
of target lists nor new conditioning is performed.
-/
noncomputable section
open scoped BigOperators Classical
open Finset MeasureTheory
namespace LambertDigits.Probability

/-- A measurably selected finite partial sum is integrable under a bound
on the selected summands; no bound is required outside T. -/
theorem partial_sum_integrable_of_bound {Ω : Type*} [MeasurableSpace Ω] {J : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → targetList J)
    (hT : ∀ a, MeasurableSet {s | a ∈ T s}) (f : Ω → Fin J → ℝ)
    (hf : ∀ a, Measurable (fun s => f s a)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ s a, a ∈ T s → |f s a| ≤ C) :
    Integrable (fun s => ∑ a ∈ T s, f s a) μ := by
  apply integrable_of_abs_bound μ (measurable_finset_sum T hT f hf) ((J : ℝ) * C)
  intro s
  calc
    _ ≤ ∑ a ∈ T s, |f s a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ T s, C := Finset.sum_le_sum (fun a ha => hbound s a ha)
    _ ≤ ∑ _a : Fin J, C :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => hC)
    _ = _ := by simp

/-- A cell can be hit at at most k sites. -/
theorem count_abs_le_sites {J k : ℕ} (x : path J k) (a : Fin J) :
    |N x a| ≤ (k : ℝ) := by
  rw [abs_of_nonneg (N_nonneg x a)]
  calc
    _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hits_le_one x i a)
    _ = _ := by simp

namespace MeasurableReadField
variable {Ω : Type*} [MeasurableSpace Ω] {J k : ℕ} (F : MeasurableReadField Ω J k)
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The F2 response on the subfamily fixed by s. -/
def partialInnovationResponse (T : Ω → targetList J) (A : ℝ)
    (lam : Ω → Fin J → ℝ) (s : Ω) : ℝ :=
  ∑ a ∈ T s, expectation ((F.field s).P ()) (fun x =>
    ((F.field s).Lambda () x a - lam s a) * (F.field s).mBefore A () x a)

/-- The fixed target centering vanishes before integration over the initial space. -/
theorem partial_innovation_response_zero_target (T : Ω → targetList J) (A : ℝ)
    (lam : Ω → Fin J → ℝ) (s : Ω) :
    F.partialInnovationResponse T A lam s = F.partialInnovationResponse T A (fun _ _ => 0) s := by
  unfold partialInnovationResponse
  apply Finset.sum_congr rfl
  intro a _
  rw [(F.field s).thinning_cell_identity A () a (lam s a),
    (F.field s).thinning_cell_identity A () a 0]

/-- Because centering is exact, F2 needs no measurability of the targets. -/
theorem partial_innovation_response_measurable (T : Ω → targetList J)
    (hT : ∀ a, MeasurableSet {s | a ∈ T s}) (A : ℝ) (lam : Ω → Fin J → ℝ) :
    Measurable (F.partialInnovationResponse T A lam) := by
  have he : F.partialInnovationResponse T A lam = F.partialInnovationResponse T A (fun _ _ => 0) :=
    funext (F.partial_innovation_response_zero_target T A lam)
  rw [he]
  unfold partialInnovationResponse
  apply measurable_finset_sum T hT
  intro a
  apply F.expectation_measurable
  intro x
  exact ((F.lambda_measurable x a).sub measurable_const).mul (F.m_before_measurable A x a)

/-- Integrability of the F2 response likewise requires no target assumption. -/
theorem partial_innovation_response_integrable (T : Ω → targetList J)
    (hT : ∀ a, MeasurableSet {s | a ∈ T s}) (A : ℝ) (lam : Ω → Fin J → ℝ) :
    Integrable (F.partialInnovationResponse T A lam) μ := by
  have he : F.partialInnovationResponse T A lam = F.partialInnovationResponse T A (fun _ _ => 0) :=
    funext (F.partial_innovation_response_zero_target T A lam)
  rw [he]
  unfold partialInnovationResponse
  refine partial_sum_integrable_of_bound μ T hT _ ?_ ((k : ℝ)^2) (sq_nonneg _) ?_
  · intro a
    apply F.expectation_measurable
    intro x
    exact ((F.lambda_measurable x a).sub measurable_const).mul (F.m_before_measurable A x a)
  · intro s a _
    apply abs_expectation_le_constant ((F.field s).law ())
    intro x
    simp only [sub_zero, abs_mul, abs_of_nonneg (F.lambda_bounds s x a).1]
    calc
      _ ≤ (k : ℝ) * k := mul_le_mul (F.lambda_bounds s x a).2
        (F.m_before_abs_le A s x a) (abs_nonneg _) (Nat.cast_nonneg k)
      _ = _ := by ring

/-- The fiberwise stopped partial error: random selection remains inside E. -/
def partialStopFiber (T : Ω → targetList J) (A L : ℝ)
    (lam : Ω → Fin J → ℝ) (s : Ω) : ℝ :=
  expectation ((F.field s).P ()) (fun x => ∑ a ∈ T s,
    if a ∈ (F.field s).stopCells A () x then (A - 1 - L)^2
    else ((F.field s).Lambda () x a - lam s a)^2)

def partialP2Fiber (T : Ω → targetList J) (s : Ω) : ℝ :=
  ∑ a ∈ T s, expectation ((F.field s).P ()) (fun x => N x a * (N x a - 1))

def partialFlambdaFiber (T : Ω → targetList J) (lam : Ω → Fin J → ℝ) (s : Ω) : ℝ :=
  ∑ a ∈ T s, lam s a * expectation ((F.field s).P ()) (fun x => N x a)

def partialQlambdaFiber (_F : MeasurableReadField Ω J k) (T : Ω → targetList J) (lam : Ω → Fin J → ℝ) (s : Ω) : ℝ :=
  ∑ a ∈ T s, (lam s a)^2

/-- The squares explicitly use the original conditional rates. -/
def partialS2Fiber (T : Ω → targetList J) (s : Ω) : ℝ :=
  ∑ a ∈ T s, expectation ((F.field s).P ()) (fun x => ∑ i, ((F.field s).p () i x a)^2)

theorem partial_stop_fiber_eq (T : Ω → targetList J) (A L : ℝ)
    (lam : Ω → Fin J → ℝ) (s : Ω) :
    F.partialStopFiber T A L lam s = ∑ a ∈ T s,
      expectation ((F.field s).P ()) (fun x =>
        if a ∈ (F.field s).stopCells A () x then (A - 1 - L)^2
        else ((F.field s).Lambda () x a - lam s a)^2) :=
  expectation_sum_finset _ _ _

theorem partial_stop_fiber_nonneg (T : Ω → targetList J) (A L : ℝ)
    (lam : Ω → Fin J → ℝ) (s : Ω) : 0 ≤ F.partialStopFiber T A L lam s := by
  apply expectation_nonneg ((F.field s).P_nonneg ())
  intro x
  apply Finset.sum_nonneg
  intro a _
  split_ifs <;> exact sq_nonneg _

theorem partial_s2_fiber_nonneg (T : Ω → targetList J) (s : Ω) :
    0 ≤ F.partialS2Fiber T s := by
  apply Finset.sum_nonneg
  intro a _
  apply expectation_nonneg ((F.field s).P_nonneg ())
  intro x
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem partial_s2_fiber_le (T : Ω → targetList J) (s : Ω) :
    F.partialS2Fiber T s ≤ (F.field s).S2 := by
  simpa only [ReadField.partialS2, Fintype.sum_unique, F.unit_π, one_mul,
    partialS2Fiber] using (F.field s).partial_s2_le (fun _ => T s)

theorem partial_s2_fiber_measurable (T : Ω → targetList J)
    (hT : ∀ a, MeasurableSet {s | a ∈ T s}) : Measurable (F.partialS2Fiber T) := by
  unfold partialS2Fiber
  apply measurable_finset_sum T hT
  intro a
  apply F.expectation_measurable
  intro x
  exact Finset.measurable_sum _ (fun i _ => (F.p_measurable i x a).pow_const 2)

theorem partial_s2_fiber_integrable (T : Ω → targetList J)
    (hT : ∀ a, MeasurableSet {s | a ∈ T s}) : Integrable (F.partialS2Fiber T) μ := by
  exact integrable_of_le_of_le (F.partial_s2_fiber_measurable T hT).aestronglyMeasurable
    (Filter.Eventually.of_forall (F.partial_s2_fiber_nonneg T))
    (Filter.Eventually.of_forall (F.partial_s2_fiber_le T))
    (integrable_const 0) (F.S2_integrable μ)

theorem partial_p2_fiber_integrable (T : Ω → targetList J)
    (hT : ∀ a, MeasurableSet {s | a ∈ T s}) : Integrable (F.partialP2Fiber T) μ := by
  unfold partialP2Fiber
  refine partial_sum_integrable_of_bound μ T hT _ ?_
    ((k : ℝ) * ((k : ℝ) + 1)) (by positivity) ?_
  · intro a
    exact F.expectation_measurable _ (fun _ => measurable_const)
  · intro s a _
    apply abs_expectation_le_constant ((F.field s).law ())
    intro x
    rw [abs_mul]
    have hn := count_abs_le_sites x a
    have hs : |N x a - 1| ≤ (k : ℝ) + 1 := by
      have h := (abs_le.mp hn)
      apply abs_le.mpr
      constructor <;> linarith
    exact mul_le_mul hn hs (abs_nonneg _) (Nat.cast_nonneg k)

/-- Target bounds are needed only on the actually selected subfamily. -/
theorem partial_target_abs_le (T : Ω → targetList J) (lam : Ω → Fin J → ℝ) {L : ℝ}
    (hlam0 : ∀ s a, a ∈ T s → 0 ≤ lam s a)
    (hlamL : ∀ s a, a ∈ T s → lam s a ≤ L) (s : Ω) (a : Fin J) (ha : a ∈ T s) :
    |lam s a| ≤ |L| := by
  rw [abs_of_nonneg (hlam0 s a ha)]
  exact (hlamL s a ha).trans (le_abs_self L)

theorem partial_flambda_fiber_integrable (T : Ω → targetList J)
    (hT : ∀ a, MeasurableSet {s | a ∈ T s}) (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a)) {L : ℝ}
    (hlam0 : ∀ s a, a ∈ T s → 0 ≤ lam s a)
    (hlamL : ∀ s a, a ∈ T s → lam s a ≤ L) :
    Integrable (F.partialFlambdaFiber T lam) μ := by
  unfold partialFlambdaFiber
  refine partial_sum_integrable_of_bound μ T hT _ ?_ (|L| * (k : ℝ)) (by positivity) ?_
  · intro a
    exact (hlam a).mul (F.expectation_measurable _ (fun _ => measurable_const))
  · intro s a ha
    rw [abs_mul]
    exact mul_le_mul (partial_target_abs_le T lam hlam0 hlamL s a ha)
      (abs_expectation_le_constant ((F.field s).law ()) _ (k : ℝ)
        (fun x => count_abs_le_sites x a)) (abs_nonneg _) (abs_nonneg _)

theorem partial_qlambda_fiber_integrable (T : Ω → targetList J)
    (hT : ∀ a, MeasurableSet {s | a ∈ T s}) (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a)) {L : ℝ}
    (hlam0 : ∀ s a, a ∈ T s → 0 ≤ lam s a)
    (hlamL : ∀ s a, a ∈ T s → lam s a ≤ L) :
    Integrable (F.partialQlambdaFiber T lam) μ := by
  unfold partialQlambdaFiber
  refine partial_sum_integrable_of_bound μ T hT _ ?_ (|L|^2) (sq_nonneg _) ?_
  · intro a
    exact (hlam a).pow_const 2
  · intro s a ha
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (partial_target_abs_le T lam hlam0 hlamL s a ha) 2

theorem partial_stop_fiber_measurable (T : Ω → targetList J)
    (hT : ∀ a, MeasurableSet {s | a ∈ T s}) (A L : ℝ) (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a)) :
    Measurable (F.partialStopFiber T A L lam) := by
  change Measurable (fun s => F.partialStopFiber T A L lam s)
  simp_rw [F.partial_stop_fiber_eq]
  apply measurable_finset_sum T hT
  intro a
  apply F.expectation_measurable
  intro x
  have hm : MeasurableSet {s : Ω | a ∈ (F.field s).stopCells A () x} := by
    simpa only [ReadField.stopCells, Finset.mem_filter, Finset.mem_univ, true_and] using
      measurableSet_lt measurable_const (F.lambda_measurable x a)
  exact Measurable.ite hm measurable_const (((F.lambda_measurable x a).sub (hlam a)).pow_const 2)

/-- Fiberwise F3 before the DV step, with the original stopping decision. -/
theorem partial_stopped_fiber_without_dv (T : Ω → targetList J) (A L : ℝ)
    (lam : Ω → Fin J → ℝ)
    (hlam0 : ∀ s a, a ∈ T s → 0 ≤ lam s a)
    (hlamL : ∀ s a, a ∈ T s → lam s a ≤ L) (hA : L + 1 < A) (s : Ω) :
    F.partialStopFiber T A L lam s + 2 * F.partialInnovationResponse T A lam s ≤
      F.partialP2Fiber T s - 2 * F.partialFlambdaFiber T lam s +
        F.partialQlambdaFiber T lam s + F.partialS2Fiber T s := by
  have h := Finset.sum_le_sum (s := T s) (fun a ha =>
    (F.field s).stopped_cell A L (lam s a) () a (hlam0 s a ha) (hlamL s a ha) hA)
  simpa only [partialStopFiber, expectation_sum_finset, partialInnovationResponse,
    partialP2Fiber, partialFlambdaFiber, partialQlambdaFiber, partialS2Fiber,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc] using h

theorem partial_stop_fiber_integrable (T : Ω → targetList J)
    (hT : ∀ a, MeasurableSet {s | a ∈ T s}) (A L : ℝ) (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a))
    (hlam0 : ∀ s a, a ∈ T s → 0 ≤ lam s a)
    (hlamL : ∀ s a, a ∈ T s → lam s a ≤ L) (hA : L + 1 < A) :
    Integrable (F.partialStopFiber T A L lam) μ := by
  apply integrable_of_le_of_le (F.partial_stop_fiber_measurable T hT A L lam hlam).aestronglyMeasurable
    (Filter.Eventually.of_forall (F.partial_stop_fiber_nonneg T A L lam))
    (Filter.Eventually.of_forall (fun s =>
      show F.partialStopFiber T A L lam s ≤
        F.partialP2Fiber T s - 2 * F.partialFlambdaFiber T lam s + F.partialQlambdaFiber T lam s +
          F.partialS2Fiber T s - 2 * F.partialInnovationResponse T A lam s from by
        have h := F.partial_stopped_fiber_without_dv T A L lam hlam0 hlamL hA s
        linarith)) (integrable_const 0)
  exact (((F.partial_p2_fiber_integrable μ T hT).sub
    ((F.partial_flambda_fiber_integrable μ T hT lam hlam hlam0 hlamL).const_mul 2)).add
    (F.partial_qlambda_fiber_integrable μ T hT lam hlam hlam0 hlamL)).add
    (F.partial_s2_fiber_integrable μ T hT) |>.sub
      ((F.partial_innovation_response_integrable μ T hT A lam).const_mul 2)

#print axioms partial_innovation_response_integrable
#print axioms partial_s2_fiber_le
#print axioms partial_stopped_fiber_without_dv
#print axioms partial_stop_fiber_integrable
end MeasurableReadField
end LambertDigits.Probability
