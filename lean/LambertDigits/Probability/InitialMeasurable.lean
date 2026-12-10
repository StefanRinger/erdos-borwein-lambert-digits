import LambertDigits.Probability.VoidFinite
import LambertDigits.Probability.Collision
import LambertDigits.Probability.MassBridge

/-!
# Measurable families of finite reading fields

The initial space may be arbitrary. J and k remain fixed finite parameters.
Each fiber is an already checked reading field with a trivial inner initial
space. Only the original path and reference coordinates must be measurable;
measurability of the conditional rates is derived from these assumptions.
-/
noncomputable section
open scoped BigOperators Classical
open Finset MeasureTheory
namespace LambertDigits.Probability

/-- A measurable family of the unchanged finite core. -/
structure MeasurableReadField (Ω : Type*) [MeasurableSpace Ω] (J k : ℕ) where
  field : Ω → ReadField Unit J k
  pMeasurable : ∀ x, Measurable (fun s => (field s).P () x)
  qMeasurable : ∀ i z, Measurable (fun s => (field s).q () i z)

/-- A measurable uniformly bounded real test is integrable. -/
theorem integrable_of_abs_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ s, |f s| ≤ C) : Integrable f μ := by
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun s => by simpa only [Real.norm_eq_abs] using hC s))

/-- Finite expectation preserves an absolute constant bound. -/
theorem abs_expectation_le_constant {α : Type*} [Fintype α] (p : Law α)
    (f : α → ℝ) (C : ℝ) (hC : ∀ a, |f a| ≤ C) : |expectation p.mass f| ≤ C := by
  apply abs_le.mpr
  constructor
  · have h := expectation_mono p.nonneg (fun a => (abs_le.mp (hC a)).1)
    simpa only [expectation_constant] using h
  · have h := expectation_mono p.nonneg (fun a => (abs_le.mp (hC a)).2)
    simpa only [expectation_constant] using h

namespace MeasurableReadField
variable {Ω : Type*} [MeasurableSpace Ω] {J k : ℕ} (F : MeasurableReadField Ω J k)

@[simp] theorem unit_π (s : Ω) : (F.field s).π () = 1 := by
  simpa using (F.field s).π_sum

@[simp] theorem unit_kbar (s : Ω) : (F.field s).Kbar = (F.field s).K () := by
  simp [ReadField.Kbar]

@[simp] theorem unit_s2 (s : Ω) : (F.field s).S2 = (F.field s).s2At () := by
  simp [ReadField.S2]

/-- Measurability of arbitrary finite conditional expectations in the initial variable. -/
theorem expectation_measurable (f : Ω → path J k → ℝ)
    (hf : ∀ x, Measurable (fun s => f s x)) :
    Measurable (fun s => expectation ((F.field s).P ()) (f s)) := by
  unfold expectation
  exact Finset.measurable_sum _ (fun x _ => (F.pMeasurable x).mul (hf x))

theorem prefix_measurable (n : ℕ) (x : path J k) :
    Measurable (fun s => prefixMass ((F.field s).P ()) n x) := by
  unfold prefixMass
  apply Finset.measurable_sum
  intro y _
  by_cases h : equalTo n x y
  · simpa [h] using F.pMeasurable y
  · simpa only [h, if_false] using (measurable_const : Measurable (fun _ : Ω => (0 : ℝ)))

theorem rows_mass_measurable (i : Fin k) (x : path J k) (z : targetList J) :
    Measurable (fun s => rowsMass ((F.field s).P ()) i x z) := by
  unfold rowsMass
  apply Finset.measurable_sum
  intro y _
  by_cases h : equalTo i.val x y ∧ y i = z
  · simpa [h] using F.pMeasurable y
  · simpa only [h, if_false] using (measurable_const : Measurable (fun _ : Ω => (0 : ℝ)))

theorem w_measurable (i : Fin k) (x : path J k) (z : targetList J) :
    Measurable (fun s => (F.field s).w () i x z) := by
  unfold ReadField.w conditionalRow
  exact Measurable.ite (measurableSet_eq_fun (F.prefix_measurable i.val x) measurable_const)
    (F.qMeasurable i z) ((F.rows_mass_measurable i x z).div (F.prefix_measurable i.val x))

theorem p_measurable (i : Fin k) (x : path J k) (a : Fin J) :
    Measurable (fun s => (F.field s).p () i x a) := by
  unfold ReadField.p
  apply Finset.measurable_sum
  intro z _
  by_cases ha : a ∈ z
  · simpa only [ha, if_true] using F.w_measurable i x z
  · simpa only [ha, if_false] using (measurable_const : Measurable (fun _ : Ω => (0 : ℝ)))

theorem lambda_measurable (x : path J k) (a : Fin J) :
    Measurable (fun s => (F.field s).Lambda () x a) :=
  Finset.measurable_sum _ (fun i _ => F.p_measurable i x a)

theorem cumulative_rate_measurable (x : path J k) (a : Fin J) (i : Fin k) :
    Measurable (fun s => (F.field s).cumulativeRate () x a i) :=
  Finset.measurable_sum _ (fun j _ => F.p_measurable j x a)

theorem m_before_measurable (A : ℝ) (x : path J k) (a : Fin J) :
    Measurable (fun s => (F.field s).mBefore A () x a) := by
  simp_rw [ReadField.m_before_eq_weighted_sum]
  apply Finset.measurable_sum
  intro i _
  apply Measurable.mul
  · exact Measurable.ite
      (measurableSet_le (F.cumulative_rate_measurable x a i) measurable_const)
      measurable_const measurable_const
  · exact measurable_const.sub (F.p_measurable i x a)

theorem k_measurable : Measurable (fun s => (F.field s).K ()) := by
  unfold ReadField.K kl ReadField.reference
  apply Finset.measurable_sum
  intro x _
  apply (F.pMeasurable x).mul
  apply Measurable.log
  apply (F.pMeasurable x).div
  exact Finset.measurable_prod _ (fun i _ => F.qMeasurable i (x i))

theorem s2_measurable : Measurable (fun s => (F.field s).S2) := by
  simp_rw [F.unit_s2]
  unfold ReadField.s2At
  apply Finset.measurable_sum
  intro a _
  apply F.expectation_measurable
  intro x
  exact Finset.measurable_sum _ (fun i _ => (F.p_measurable i x a).pow_const 2)

/-- The actual conditional square sum is already bounded by Jk. -/
theorem s2_bound (s : Ω) : (F.field s).S2 ≤ (J : ℝ) * k := by
  rw [F.unit_s2]
  unfold ReadField.s2At
  calc
    _ ≤ ∑ _a : Fin J, (k : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      have hp (x : path J k) : (∑ i, ((F.field s).p () i x a)^2) ≤ (k : ℝ) := by
        calc
          _ ≤ ∑ _i : Fin k, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            have h0 := (F.field s).p_nonneg () i x a
            have h1 := (F.field s).p_le_one () i x a
            nlinarith
          _ = k := by simp
      exact (expectation_mono ((F.field s).P_nonneg ()) hp).trans_eq
        (by simpa only [ReadField.law] using expectation_constant ((F.field s).law ()) (k : ℝ))
    _ = (J : ℝ) * k := by simp

theorem S2_integrable (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable (fun s => (F.field s).S2) μ :=
  integrable_of_abs_bound μ F.s2_measurable ((J : ℝ) * k)
    (fun s => by rw [abs_of_nonneg (F.field s).S2_nonneg]; exact F.s2_bound s)

/-- The budget is the integral of the original fiber KL values. -/
def kMean (μ : Measure Ω) : ℝ := ∫ s, (F.field s).K () ∂μ

/-- The separate average of squares of the actual conditional hit probabilities. -/
def s2Mean (μ : Measure Ω) : ℝ := ∫ s, (F.field s).S2 ∂μ

theorem k_mean_nonneg (μ : Measure Ω) : 0 ≤ F.kMean μ :=
  integral_nonneg (fun s => (F.field s).K_nonneg ())

theorem s2_mean_nonneg (μ : Measure Ω) : 0 ≤ F.s2Mean μ :=
  integral_nonneg (fun s => (F.field s).S2_nonneg)

#print axioms w_measurable
#print axioms S2_integrable
end MeasurableReadField
end LambertDigits.Probability
