import LambertDigits.Pisot.Rates.FiniteMixing

/-! # Parry reference bounds for the Pisot digit rate -/

noncomputable section
open Set MeasureTheory LambertDigits.Pisot.Geometry
namespace LambertDigits

/-- `lem:parry-mixing`: Gibbs bounds, the corrected prefactor C≥1, mixing
against arbitrary measurable future events, and positivity of all occurring greedy words.
The constants are the literal finite-presentation constants proved in the imported modules.
-/
theorem parry_gibbs_mixing {β : ℝ} (hβ : IsPisot β) :
    ∃ c C θ : ℝ, 0 < c ∧ 1 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      (∀ r : ℕ, ∀ w : Fin r → ℕ,
        0 < (parryMeasure β).real (greedyCylinder β r w) →
        c / β ^ r ≤ (parryMeasure β).real (greedyCylinder β r w) ∧
        (parryMeasure β).real (greedyCylinder β r w) ≤ (β ^ r)⁻¹ / (1 - β⁻¹)) ∧
      (∀ r : ℕ, ∀ w : Fin r → ℕ, ∀ g : ℕ, ∀ F : Set ℝ, MeasurableSet F →
        (parryMeasure β).real (greedyCylinder β r w ∩ (betaMap β)^[r+g] ⁻¹' F) ≤
          (1 + C * θ ^ g) * (parryMeasure β).real (greedyCylinder β r w) *
            (parryMeasure β).real ((betaMap β)^[r+g] ⁻¹' F)) ∧
      (∀ x ∈ Ico (0 : ℝ) 1, ∀ r n : ℕ,
        0 < (parryMeasure β).real (greedyCylinder β r (greedyWord β x r n))) :=
  LambertDigits.Pisot.Rates.searched_parry_reference_bounds hβ

/-- `lem:parry-mixing`: the complete actual finite data are supplied by the
terminating endpoint and matrix-power searches. Stationary masses use finite sums only.
-/
theorem parry_reference_search_data {β : ℝ} (hβ : IsPisot β) :
    0 < LambertDigits.Pisot.Rates.endpointPeriod hβ ∧
      LambertDigits.Rates.Pisot.pisotCuts hβ = insert 0
        (((Finset.range (LambertDigits.Pisot.Rates.endpointPreperiod hβ + LambertDigits.Pisot.Rates.endpointPeriod hβ)).image
          (fun n => (betaMap β)^[n] (1 : ℝ))) ∪ LambertDigits.Rates.Pisot.digitCuts β) ∧
      (∀ i : (LambertDigits.Rates.Pisot.pisotPartition hβ).Cell,
        LambertDigits.Rates.Pisot.stationaryMass hβ i =
          (LambertDigits.Pisot.Rates.finiteEndpointSeries β id
            (LambertDigits.Pisot.Rates.endpointPreperiod hβ) (LambertDigits.Pisot.Rates.endpointPeriod hβ))⁻¹ *
          LambertDigits.Pisot.Rates.finiteEndpointSeries β
            (fun t => if (LambertDigits.Rates.Pisot.pisotPartition hβ).right i ≤ t then 1 else 0)
            (LambertDigits.Pisot.Rates.endpointPreperiod hβ) (LambertDigits.Pisot.Rates.endpointPeriod hβ) *
          LambertDigits.Rates.Pisot.cellLength hβ i) ∧
      1 ≤ LambertDigits.Pisot.Rates.positiveTransitionPower hβ ∧
      ∀ i j, 0 < (LambertDigits.Rates.Pisot.transitionMatrix hβ ^ LambertDigits.Pisot.Rates.positiveTransitionPower hβ) i j := by
  have hp := LambertDigits.Pisot.Rates.endpointPeriod_spec hβ
  refine ⟨hp.1, ?_, ?_, (LambertDigits.Pisot.Rates.positiveTransitionPower_spec hβ).1,
    (LambertDigits.Pisot.Rates.positiveTransitionPower_spec hβ).2⟩
  · rw [hp.2.1]
    exact LambertDigits.Pisot.Rates.pisotCuts_eq_prefix hβ
  · intro i
    exact LambertDigits.Pisot.Rates.stationaryMass_eq_finite hβ hp.1 hp.2.2 i

end LambertDigits

#print axioms LambertDigits.parry_gibbs_mixing

#print axioms LambertDigits.parry_reference_search_data
