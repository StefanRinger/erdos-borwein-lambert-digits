import LambertDigits.Entropy.ExponentialMoment
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Finite observations: integrals, representative errors and Gibbs transfer

Masses are the actual fiber masses of a measurable finite observation.
A pointwise representative error `ω` costs at most `ω` in the first
moment and, for values in `[-1,1]`, at most `2ω` in the second moment.
Thus Gibbs transfer needs neither conditional Haar integrals nor
measurability of a representative choice in an additional parameter.
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical Topology BigOperators

namespace LambertDigits.Entropy

/-- The actual real mass of an observation fiber. -/
def finiteObservationMass {X α : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (F : X → α) (a : α) : ℝ :=
  (ν : Measure X).real (F ⁻¹' {a})

theorem finiteObservationMass_nonneg {X α : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (F : X → α) (a : α) :
    0 ≤ finiteObservationMass ν F a := measureReal_nonneg

theorem finiteObservationMass_sum {X α : Type*} [MeasurableSpace X]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : ProbabilityMeasure X) (F : X → α) (hF : Measurable F) :
    (∑ a, finiteObservationMass ν F a) = 1 := by
  have h := sum_measureReal_preimage_singleton (μ := (ν : Measure X))
    (Finset.univ : Finset α) (fun a _ => hF (measurableSet_singleton a))
  simpa only [finiteObservationMass, Finset.coe_univ, Set.preimage_univ,
    probReal_univ] using h

/-- Every real function of a finite measurable observation is integrable
under a probability measure. -/
theorem integrable_finiteObservation {X α : Type*} [MeasurableSpace X]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : ProbabilityMeasure X) (F : X → α) (hF : Measurable F) (g : α → ℝ) :
    Integrable (fun x => g (F x)) (ν : Measure X) := by
  have hg : Measurable g := measurable_of_finite g
  have hi : Integrable g (Measure.map F (ν : Measure X)) := Integrable.of_finite
  exact (integrable_map_measure hg.aestronglyMeasurable hF.aemeasurable).mp hi

/-- The exact integration adapter to the actual fiber masses. -/
theorem integral_finiteObservation {X α : Type*} [MeasurableSpace X]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : ProbabilityMeasure X) (F : X → α) (hF : Measurable F) (g : α → ℝ) :
    (∫ x, g (F x) ∂(ν : Measure X)) =
      ∑ a, finiteObservationMass ν F a * g a := by
  have hg : Measurable g := measurable_of_finite g
  calc
    _ = ∫ a, g a ∂Measure.map F (ν : Measure X) :=
      (integral_map hF.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∑ a, (Measure.map F (ν : Measure X)).real {a} • g a :=
      integral_fintype Integrable.of_finite
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [map_measureReal_apply hF (measurableSet_singleton a)]
      rfl

/-- A pointwise approximation error transfers to the integral,
with the correct actual observation mass. -/
theorem abs_integral_sub_finiteObservation_mean_le
    {X α : Type*} [MeasurableSpace X] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : ProbabilityMeasure X) (F : X → α) (hF : Measurable F)
    (Y : X → ℝ) (hY : Integrable Y (ν : Measure X)) (g : α → ℝ)
    (ω : ℝ) (happrox : ∀ x, |Y x - g (F x)| ≤ ω) :
    |(∫ x, Y x ∂(ν : Measure X)) - ∑ a, finiteObservationMass ν F a * g a| ≤ ω := by
  rw [← integral_finiteObservation ν F hF g,
    ← integral_sub hY (integrable_finiteObservation ν F hF g)]
  have hb : ∀ᵐ x ∂(ν : Measure X), ‖Y x - g (F x)‖ ≤ ω :=
    Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using happrox x)
  simpa only [Real.norm_eq_abs, probReal_univ, one_mul, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := (ν : Measure X)) hb)

/-- On `[-1,1]`, squaring costs at most factor two. -/
theorem abs_sq_sub_sq_le_two_mul_abs_sub (x y : ℝ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x ^ 2 - y ^ 2| ≤ 2 * |x - y| := by
  rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul]
  calc
    _ ≤ |x - y| * (|x| + |y|) :=
      mul_le_mul_of_nonneg_left (abs_add_le x y) (abs_nonneg _)
    _ ≤ |x - y| * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = _ := mul_comm _ _

/-- The second-moment error of a bounded representative. -/
theorem finiteObservation_secondMoment_le
    {X α : Type*} [MeasurableSpace X] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : ProbabilityMeasure X) (F : X → α) (hF : Measurable F)
    (Y : X → ℝ) (hY2 : Integrable (fun x => (Y x) ^ 2) (ν : Measure X))
    (hYbound : ∀ x, |Y x| ≤ 1) (g : α → ℝ) (hgbound : ∀ a, |g a| ≤ 1)
    (ω : ℝ) (happrox : ∀ x, |Y x - g (F x)| ≤ ω) :
    (∑ a, finiteObservationMass ν F a * (g a) ^ 2) ≤
      (∫ x, (Y x) ^ 2 ∂(ν : Measure X)) + 2 * ω := by
  have hsq (x : X) : |(Y x) ^ 2 - (g (F x)) ^ 2| ≤ 2 * ω :=
    (abs_sq_sub_sq_le_two_mul_abs_sub (Y x) (g (F x)) (hYbound x) (hgbound (F x))).trans
      (mul_le_mul_of_nonneg_left (happrox x) (by norm_num))
  have h := abs_integral_sub_finiteObservation_mean_le ν F hF
    (fun x => (Y x) ^ 2) hY2 (fun a => (g a) ^ 2) (2 * ω) hsq
  have hh := (abs_le.mp h).1
  linarith

/-- Finite Gibbs transfer of a bounded measurable test through cell
representatives. The only support input is explicitly `p ≪ q` on the
finite alphabet; neither invariance nor an MME statement is required. -/
theorem finite_observation_gibbs_transport
    {X : Type*} [MeasurableSpace X] {α : Type} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν μ : ProbabilityMeasure X) (F : X → α) (hF : Measurable F)
    (Y : X → ℝ) (hY : Measurable Y) (hYbound : ∀ x, |Y x| ≤ 1)
    (g : α → ℝ) (hgbound : ∀ a, |g a| ≤ 1)
    (ω : ℝ) (happrox : ∀ x, |Y x - g (F x)| ≤ ω)
    (hmean : (∫ x, Y x ∂(μ : Measure X)) = 0)
    (v : ℝ) (hsecond : (∫ x, (Y x) ^ 2 ∂(μ : Measure X)) ≤ v)
    (hac : ∀ a, finiteObservationMass ν F a ≠ 0 → finiteObservationMass μ F a ≠ 0)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    lam * (∫ x, Y x ∂(ν : Measure X)) ≤
      finiteRelativeEntropyNat (finiteObservationMass ν F) (finiteObservationMass μ F) +
        2 * lam * ω + (lam ^ 2 * Real.exp lam) * (v + 2 * ω) := by
  let p := finiteObservationMass ν F
  let q := finiteObservationMass μ F
  let K : ℝ := lam ^ 2 * Real.exp lam
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hiν := integrable_of_abs_le_one ν Y hY hYbound
  have hiμ := integrable_of_abs_le_one μ Y hY hYbound
  have hiμ2 : Integrable (fun x => (Y x) ^ 2) (μ : Measure X) := by
    apply (integrable_const (1 : ℝ)).mono' (hY.pow_const 2).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hYbound x)
  have hνapprox := abs_integral_sub_finiteObservation_mean_le ν F hF Y hiν g ω happrox
  have hμapprox := abs_integral_sub_finiteObservation_mean_le μ F hF Y hiμ g ω happrox
  have hmeanbound : (∑ a, q a * g a) ≤ ω := by
    rw [hmean] at hμapprox
    have hh : |∑ a, q a * g a| ≤ ω := by
      simpa only [zero_sub, abs_neg] using hμapprox
    exact (abs_le.mp hh).2
  have hsecondbound : (∑ a, q a * (g a) ^ 2) ≤ v + 2 * ω :=
    (finiteObservation_secondMoment_le μ F hF Y hiμ2 hYbound g hgbound ω happrox).trans
      (add_le_add hsecond (le_refl _))
  have hg := finite_gibbs_test_bound p q g
    (finiteObservationMass_nonneg ν F) (finiteObservationMass_nonneg μ F)
    (finiteObservationMass_sum ν F hF) (finiteObservationMass_sum μ F hF)
    hac hgbound lam hlam
  have hνbound : lam * (∫ x, Y x ∂(ν : Measure X)) ≤
      lam * (∑ a, p a * g a) + lam * ω := by
    have hh := mul_le_mul_of_nonneg_left (abs_le.mp hνapprox).2 hlam
    dsimp only [p]
    linarith
  change lam * (∫ x, Y x ∂(ν : Measure X)) ≤
    finiteRelativeEntropyNat p q + 2 * lam * ω + K * (v + 2 * ω)
  calc
    _ ≤ lam * (∑ a, p a * g a) + lam * ω := hνbound
    _ ≤ (finiteRelativeEntropyNat p q + lam * (∑ a, q a * g a) +
        K * (∑ a, q a * (g a) ^ 2)) + lam * ω := add_le_add hg (le_refl _)
    _ ≤ (finiteRelativeEntropyNat p q + lam * ω + K * (v + 2 * ω)) + lam * ω := by
      exact add_le_add
        (add_le_add
          (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hmeanbound hlam))
          (mul_le_mul_of_nonneg_left hsecondbound hK))
        (le_refl _)
    _ = _ := by ring

end LambertDigits.Entropy

#print axioms LambertDigits.Entropy.finiteObservationMass_sum
#print axioms LambertDigits.Entropy.integral_finiteObservation
#print axioms LambertDigits.Entropy.abs_integral_sub_finiteObservation_mean_le
#print axioms LambertDigits.Entropy.finiteObservation_secondMoment_le
#print axioms LambertDigits.Entropy.finite_observation_gibbs_transport
