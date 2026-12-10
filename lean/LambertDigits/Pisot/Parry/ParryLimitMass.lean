import LambertDigits.Pisot.Parry.LimitMass
import LambertDigits.Pisot.Parry.ParryMass
import LambertDigits.Pisot.Parry.Cylinder

/-! # Weak empirical convergence gives the original greedy word genericity

The target is literally `LambertDigits.Pisot.Geometry.GreedyGeneric`. The overlap convention and
the index shift from `N + 1` probability averages back to `N` are explicit.
-/

noncomputable section
open Filter MeasureTheory Set Finset
open scoped Topology ENNReal NNReal Classical

namespace LambertDigits.Pisot.Parry

def parryProbability {β : ℝ} (hβ : 1 < β) : ProbabilityMeasure ℝ :=
  ⟨LambertDigits.Pisot.Geometry.parryMeasure β, LambertDigits.Pisot.Geometry.parryMeasure_isProbabilityMeasure hβ⟩

theorem empiricalLaw_greedyCylinder_real (β x : ℝ)
    (hx : x ∈ Ico (0 : ℝ) 1) (r : ℕ) (w : Fin r → ℕ) (N : ℕ) :
    (empiricalLaw (fun n => (LambertDigits.Pisot.Geometry.betaMap β)^[n] x) N : Measure ℝ).real
        (LambertDigits.Pisot.Geometry.greedyCylinder β r w) =
      LambertDigits.Pisot.Geometry.greedyFrequency β x r w (N + 1) := by
  rw [empiricalLaw_real_apply _ N _ (LambertDigits.Pisot.Geometry.measurableSet_greedyCylinder β r w)]
  have hmem : ∀ n, (LambertDigits.Pisot.Geometry.betaMap β)^[n] x ∈ LambertDigits.Pisot.Geometry.greedyCylinder β r w ↔
      LambertDigits.Pisot.Geometry.greedyWord β x r n = w := by
    intro n
    change (_ ∈ Ico (0 : ℝ) 1 ∧
      LambertDigits.Pisot.Geometry.greedyWord β ((LambertDigits.Pisot.Geometry.betaMap β)^[n] x) r 0 = w) ↔ _
    rw [LambertDigits.Pisot.Geometry.greedyWord_iterate, Nat.zero_add]
    simp only [betaMap_iterate_mem_Ico β hx n, true_and]
  simp only [hmem, sum_boole, LambertDigits.Pisot.Geometry.greedyFrequency]

theorem greedyGeneric_of_empiricalLaw_tendsto {β x : ℝ} (hβ : 1 < β)
    (hx : x ∈ Ico (0 : ℝ) 1)
    (hlim : Tendsto (empiricalLaw (fun n => (LambertDigits.Pisot.Geometry.betaMap β)^[n] x))
      atTop (𝓝 (parryProbability hβ))) : LambertDigits.Pisot.Geometry.GreedyGeneric β x := by
  intro r w
  have hfront : (parryProbability hβ : Measure ℝ)
      (frontier (LambertDigits.Pisot.Geometry.greedyCylinder β r w)) = 0 :=
    measure_frontier_greedyCylinder_eq_zero (lt_trans zero_lt_one hβ) r w
      (LambertDigits.Pisot.Geometry.parryMeasure β) (parryMeasure_absolutelyContinuous_volume β)
  have hs := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hfront
  have hr := (ENNReal.tendsto_toReal
    (measure_ne_top (parryProbability hβ : Measure ℝ)
      (LambertDigits.Pisot.Geometry.greedyCylinder β r w))).comp hs
  change Tendsto (fun N =>
    (empiricalLaw (fun n => (LambertDigits.Pisot.Geometry.betaMap β)^[n] x) N : Measure ℝ).real
      (LambertDigits.Pisot.Geometry.greedyCylinder β r w)) atTop
    (𝓝 ((LambertDigits.Pisot.Geometry.parryMeasure β).real (LambertDigits.Pisot.Geometry.greedyCylinder β r w))) at hr
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [empiricalLaw_greedyCylinder_real β x hx] using hr

/-- The exact two mathematical inputs are an interval
    bound and uniqueness of the AC invariant probability. -/
theorem greedyGeneric_of_interval_bound_and_acip_unique {β x : ℝ}
    (hβ : 1 < β) (hx : x ∈ Ico (0 : ℝ) 1) (C : ℝ≥0)
    (hb : ∀ a b : ℝ, atTop.limsup (fun N =>
      (empiricalLaw (fun n => (LambertDigits.Pisot.Geometry.betaMap β)^[n] x) N : Measure ℝ)
        (Icc a b)) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (b - a))
    (huniq : ∀ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) ≪ volume →
      MeasurePreserving (LambertDigits.Pisot.Geometry.betaMap β) (ν : Measure ℝ) (ν : Measure ℝ) →
      ν = parryProbability hβ) : LambertDigits.Pisot.Geometry.GreedyGeneric β x := by
  apply greedyGeneric_of_empiricalLaw_tendsto hβ hx
  apply empiricalLaw_tendsto_of_acip_unique (ne_of_gt (lt_trans zero_lt_one hβ))
    (fun n => (LambertDigits.Pisot.Geometry.betaMap β)^[n] x) _ _ C hb (parryProbability hβ) huniq
  · intro n
    exact Function.iterate_succ_apply' _ _ _
  · intro n
    exact betaMap_iterate_mem_Icc β ⟨hx.1, hx.2.le⟩ n

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.empiricalLaw_greedyCylinder_real
#print axioms LambertDigits.Pisot.Parry.greedyGeneric_of_empiricalLaw_tendsto
#print axioms LambertDigits.Pisot.Parry.greedyGeneric_of_interval_bound_and_acip_unique
