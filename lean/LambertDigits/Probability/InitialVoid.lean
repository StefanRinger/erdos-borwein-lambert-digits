import LambertDigits.Probability.InitialVoidCost
import LambertDigits.Probability.InitialCollision
import LambertDigits.Probability.EntropyMixture

/-!
A general measurable initial mixture for the finite empty-cell theorem.
The initial space may be arbitrary; J and k remain fixed and finite.
No new budgets are assumed under the change of measure.
-/
noncomputable section
open scoped BigOperators Classical
open Finset MeasureTheory Real
namespace LambertDigits.Probability
namespace MeasurableReadField
variable {Ω : Type*} [MeasurableSpace Ω] {J k : ℕ} (F : MeasurableReadField Ω J k)
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The joint original cell-path law after integration over the initial space. -/
def initialPLaw (hJ : 0 < J) : Law (Unit × Fin J × path J k) :=
  mixedLaw μ (fun s => (F.field s).sharedPLaw hJ)
    (fun u => F.shared_p_measurable u)

/-- The same initial measure mixes the normalized tilted fibers. -/
def initialQLaw (B : ℝ) (hJ : 0 < J) : Law (Unit × Fin J × path J k) :=
  mixedLaw μ (fun s => (F.field s).sharedQLaw B hJ)
    (fun u => F.shared_q_measurable B u)

/-- The event depends only on the cell and target-list path. -/
def initialEmptyEvent (J k : ℕ) : Finset (Unit × Fin J × path J k) :=
  univ.filter (fun u => N u.2.2 u.2.1 = 0)

theorem initial_p_empty (hJ : 0 < J) :
    (∑ u ∈ initialEmptyEvent J k, (F.initialPLaw μ hJ).mass u) = F.emptyMean μ := by
  calc
    _ = ∫ s, ∑ u ∈ initialEmptyEvent J k, (F.field s).sharedP u ∂μ := by
      exact mixed_law_event μ (fun s => (F.field s).sharedPLaw hJ)
        (fun u => F.shared_p_measurable u) (initialEmptyEvent J k)
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun s => by
        change (∑ u ∈ (F.field s).emptyEvent, (F.field s).sharedP u) = (F.field s).empty
        rw [(F.field s).empty_event_sum, (F.field s).shared_p_empty])

theorem initial_q_empty (B : ℝ) (hJ : 0 < J) :
    (∑ u ∈ initialEmptyEvent J k, (F.initialQLaw μ B hJ).mass u) =
      F.emptyQMean μ B := by
  calc
    _ = ∫ s, ∑ u ∈ initialEmptyEvent J k, (F.field s).sharedQ B u ∂μ := by
      exact mixed_law_event μ (fun s => (F.field s).sharedQLaw B hJ)
        (fun u => F.shared_q_measurable B u) (initialEmptyEvent J k)
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun s => by
        change (∑ u ∈ (F.field s).emptyEvent, (F.field s).sharedQ B u) = (F.field s).emptyQ B
        exact (F.field s).empty_event_sum _)

/-- Q≪P is preserved after forgetting the measurable initial value. -/
theorem initial_q_ll_p (B : ℝ) (hJ : 0 < J) :
    absoluteContinuous (F.initialQLaw μ B hJ).mass (F.initialPLaw μ hJ).mass :=
  mixed_absolute_continuous μ (fun s => (F.field s).sharedQLaw B hJ)
    (fun s => (F.field s).sharedPLaw hJ)
    (fun u => F.shared_q_measurable B u) (fun u => F.shared_p_measurable u)
    (fun s => (F.field s).shared_q_ll_p B)

/-- The cost of the mixed laws is at most the average tilted cost. -/
theorem initial_kl_le (hJ : 0 < J) {B : ℝ} (hB : 1 ≤ B) :
    kl (F.initialQLaw μ B hJ).mass (F.initialPLaw μ hJ).mass ≤ F.costMean μ B :=
  kl_mixed_law_le μ (fun s => (F.field s).sharedQLaw B hJ)
    (fun s => (F.field s).sharedPLaw hJ)
    (fun u => F.shared_q_measurable B u) (fun u => F.shared_p_measurable u)
    (fun s => (F.field s).shared_q_ll_p B) (F.void_cost_integrable μ hJ hB)

/-- F5 with an arbitrary measurable initial space and any actual S₂ majorant. -/
theorem void_measurable_finite {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ) (hJ : 0 < J)
    {B S2Bound : ℝ} (hB : 4 < B) (hS2 : F.s2Mean μ ≤ S2Bound)
    (hα : 1 / 2 ≤ F.alphaVMean μ I c B S2Bound) :
    exp (-(F.kappaVMean μ I c B S2Bound +
      binaryEntropy (F.alphaVMean μ I c B S2Bound)) /
      F.alphaVMean μ I c B S2Bound) ≤ F.emptyMean μ := by
  have hB1 : 1 < B := by linarith
  have hκ := (F.initial_kl_le μ hJ hB1.le).trans
    (F.cost_mean_le μ G hK hJ hB1.le hS2)
  have hD : F.alphaVMean μ I c B S2Bound ≤
      ∑ u ∈ initialEmptyEvent J k, (F.initialQLaw μ B hJ).mass u := by
    rw [F.initial_q_empty]
    exact F.alpha_v_mean_le_empty_q μ G hK hJ hB1 hS2
  have h := void_lower_of_kl (F.initialQLaw μ B hJ).nonneg
    (F.initialPLaw μ hJ).nonneg (F.initialQLaw μ B hJ).sum_eq_one
    (F.initialPLaw μ hJ).sum_eq_one (F.initial_q_ll_p μ B hJ)
    (initialEmptyEvent J k) hκ hα hD
  rw [F.initial_p_empty] at h
  exact h

/-- Proposition for measurable initial mixtures, with actual conditional S₂.
-/
theorem proposition311_measurable {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ) (hJ : 0 < J)
    {B : ℝ} (hB : 4 < B)
    (hα : 1 / 2 ≤ F.alphaVMean μ I c B (F.s2Mean μ)) :
    exp (-(F.kappaVMean μ I c B (F.s2Mean μ) +
      binaryEntropy (F.alphaVMean μ I c B (F.s2Mean μ))) /
      F.alphaVMean μ I c B (F.s2Mean μ)) ≤ F.emptyMean μ :=
  F.void_measurable_finite μ G hK hJ hB le_rfl hα

/-- An additional S-V adapter; the finite-S interface and its constants remain unchanged. -/
theorem interface_sv_measurable {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ) (hJ : 0 < J)
    {η B : ℝ} (hη : 0 < η) (hηsmall : η ≤ exp (-6))
    (hq : ∀ s, (F.field s).smallReference η) (hB : 4 < B)
    (hα : 1 / 2 ≤ F.alphaVMean μ I c B (F.s2StarMean μ I mStar η)) :
    exp (-(F.kappaVMean μ I c B (F.s2StarMean μ I mStar η) +
      binaryEntropy (F.alphaVMean μ I c B (F.s2StarMean μ I mStar η))) /
      F.alphaVMean μ I c B (F.s2StarMean μ I mStar η)) ≤ F.emptyMean μ :=
  F.void_measurable_finite μ G hK hJ hB (F.antipinning_mean μ G hK hη hηsmall hq) hα

#print axioms initial_q_ll_p
#print axioms initial_kl_le
#print axioms void_measurable_finite
#print axioms proposition311_measurable
#print axioms interface_sv_measurable
end MeasurableReadField
end LambertDigits.Probability
