import LambertDigits.Pisot.Rates.FiniteParryData

/-! # Mixing constants from the certified finite searches

`lem:parry-mixing`: the endpoint period and a positive transition
power are actual terminating search outputs. All remaining formulas
are finite minima, rational operations, and a positive real root.
-/

noncomputable section
open Finset Set Real MeasureTheory Matrix LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry LambertDigits.Rates.Pisot LambertDigits.Rates.Parry
open scoped Classical ENNReal
namespace LambertDigits.Pisot.Rates

/-- The earlier endpoint at the first repetition. -/
def endpointPreperiod {β : ℝ} (hβ : IsPisot β) : ℕ :=
  Nat.find (endpointRepeatIndex_spec hβ)

/-- The exact endpoint period furnished by the terminating search. -/
def endpointPeriod {β : ℝ} (hβ : IsPisot β) : ℕ :=
  endpointRepeatIndex hβ - endpointPreperiod hβ

/-- The search outputs give a positive true period after the stated preperiod. -/
theorem endpointPeriod_spec {β : ℝ} (hβ : IsPisot β) :
    0 < endpointPeriod hβ ∧
      endpointPreperiod hβ + endpointPeriod hβ = endpointRepeatIndex hβ ∧
      (betaMap β)^[endpointPreperiod hβ + endpointPeriod hβ] (1 : ℝ) =
        (betaMap β)^[endpointPreperiod hβ] 1 := by
  have hh := Nat.find_spec (endpointRepeatIndex_spec hβ)
  change endpointPreperiod hβ < endpointRepeatIndex hβ ∧
    (betaMap β)^[endpointRepeatIndex hβ] (1 : ℝ) = (betaMap β)^[endpointPreperiod hβ] 1 at hh
  have he : endpointPreperiod hβ + endpointPeriod hβ = endpointRepeatIndex hβ := by
    dsimp [endpointPeriod]
    omega
  exact ⟨by dsimp [endpointPeriod]; omega, he, by rw [he]; exact hh.2⟩

/-- The literal finite-state mixing prefactor computed at the least positive power. -/
def searchedMixingConstant {β : ℝ} (hβ : IsPisot β) : ℝ :=
  mixingConstant (transitionMatrix hβ) (stationaryMass hβ) (positiveTransitionPower hβ)

/-- The literal finite-state geometric rate computed at the same power. -/
def searchedMixingRate {β : ℝ} (hβ : IsPisot β) : ℝ :=
  mixingRate (transitionMatrix hβ) (stationaryMass hβ) (positiveTransitionPower hβ)

/-- The searched prefactor has the corrected range C≥1. -/
theorem searchedMixingConstant_ge_one {β : ℝ} (hβ : IsPisot β) :
    1 ≤ searchedMixingConstant hβ :=
  mixingConstant_ge_one (transitionMatrix_stochastic hβ) (stationaryMass_pos hβ)
    (sum_stationaryMass hβ) (positiveTransitionPower_spec hβ).2

/-- The searched geometric rate lies strictly between zero and one. -/
theorem searchedMixingRate_bounds {β : ℝ} (hβ : IsPisot β) :
    0 < searchedMixingRate hβ ∧ searchedMixingRate hβ < 1 :=
  mixingRate_bounds (transitionMatrix_stochastic hβ) (stationaryMass_pos hβ)
    (sum_stationaryMass hβ) (by exact (positiveTransitionPower_spec hβ).1)
    (positiveTransitionPower_spec hβ).2

/-- The existing finite-chain theorem applies to the actual digits with the searched power. -/
theorem searched_greedyCylinder_future_mixing {β : ℝ} (hβ : IsPisot β)
    {r : ℕ} (w : Fin r → ℕ) (g : ℕ) {F : Set ℝ} (hF : MeasurableSet F) :
    |(parryMeasure β).real (greedyCylinder β r w ∩ (betaMap β)^[r+g] ⁻¹' F) -
      (parryMeasure β).real (greedyCylinder β r w) * (parryMeasure β).real F| ≤
      searchedMixingConstant hβ * searchedMixingRate hβ ^ g *
        (parryMeasure β).real (greedyCylinder β r w) * (parryMeasure β).real F := by
  have h := observedCylinder_psi_mixing (parryMeasure β) (parryCellLaw hβ)
    (transitionMatrix_stochastic hβ) (stationaryMass_pos hβ) (sum_stationaryMass hβ)
    (parryMeasure_eq_cellMixture hβ) (transitionMatrix_stationary hβ)
    (show 0 < positiveTransitionPower hβ from (positiveTransitionPower_spec hβ).1)
    (positiveTransitionPower_spec hβ).2
    (measurable_betaMap β) (parryCellLaw_map hβ) (cellNatDigit hβ)
    (fun x => greedyDigit β x 0) (parryCellLaw_observation hβ)
    (fun b => measurableSet_eq_fun (measurable_greedyDigit β 0) measurable_const)
    (extendGreedyWord w) r g hF
  have hm := congrArg (fun μ : Measure ℝ => μ.real Set.univ)
    (parry_restrict_greedyCylinder (β := β) w)
  simp only [measureReal_restrict_apply_univ] at hm
  have hj := congrArg (fun μ : Measure ℝ => μ.real ((betaMap β)^[r+g] ⁻¹' F))
    (parry_restrict_greedyCylinder (β := β) w)
  simp only [measureReal_restrict_apply (hF.preimage ((measurable_betaMap β).iterate (r+g)))] at hj
  rw [Set.inter_comm _ (greedyCylinder β r w),
    Set.inter_comm _ (observedCylinder (betaMap β) (fun x => greedyDigit β x 0)
      (extendGreedyWord w) r)] at hj
  rw [← hm, ← hj] at h
  exact h

/-- The one-sided bound for the original future-coordinate event and searched constants. -/
theorem searched_greedyCylinder_future_upper {β : ℝ} (hβ : IsPisot β)
    {r : ℕ} (w : Fin r → ℕ) (g : ℕ) {F : Set ℝ} (hF : MeasurableSet F) :
    (parryMeasure β).real (greedyCylinder β r w ∩ (betaMap β)^[r+g] ⁻¹' F) ≤
      (1 + searchedMixingConstant hβ * searchedMixingRate hβ ^ g) *
        (parryMeasure β).real (greedyCylinder β r w) *
          (parryMeasure β).real ((betaMap β)^[r+g] ⁻¹' F) := by
  have h := (le_abs_self _).trans (searched_greedyCylinder_future_mixing hβ w g hF)
  have heq : (parryMeasure β).real ((betaMap β)^[r+g] ⁻¹' F) =
      (parryMeasure β).real F := by
    rw [← map_measureReal_apply ((measurable_betaMap β).iterate (r+g)) hF,
      stationary_mixture_map_iterate (parryMeasure β) (parryCellLaw hβ)
        (transitionMatrix_stochastic hβ) (fun i => (stationaryMass_pos hβ i).le)
        (parryMeasure_eq_cellMixture hβ) (transitionMatrix_stationary hβ)
        (measurable_betaMap β) (parryCellLaw_map hβ)]
  rw [heq]
  nlinarith

/-- `lem:parry-mixing`: all reference bounds use the certified finite-search constants.
-/
theorem searched_parry_reference_bounds {β : ℝ} (hβ : IsPisot β) :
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
        0 < (parryMeasure β).real (greedyCylinder β r (greedyWord β x r n))) := by
  refine ⟨gibbsConstant hβ, searchedMixingConstant hβ, searchedMixingRate hβ,
    gibbsConstant_pos hβ, searchedMixingConstant_ge_one hβ,
    (searchedMixingRate_bounds hβ).1, (searchedMixingRate_bounds hβ).2, ?_, ?_, ?_⟩
  · intro r w hw
    exact ⟨parry_gibbs_lower hβ w ((parry_cylinder_positive_iff hβ r w).mp hw),
      parry_gibbs_upper hβ.1 r w⟩
  · intro r w g F hF
    exact searched_greedyCylinder_future_upper hβ w g hF
  · intro x hx r n
    exact occurring_greedy_word_mass_pos hβ hx r n

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.endpointPeriod_spec
#print axioms LambertDigits.Pisot.Rates.searchedMixingConstant_ge_one
#print axioms LambertDigits.Pisot.Rates.searchedMixingRate_bounds
#print axioms LambertDigits.Pisot.Rates.searched_greedyCylinder_future_mixing
#print axioms LambertDigits.Pisot.Rates.searched_greedyCylinder_future_upper
#print axioms LambertDigits.Pisot.Rates.searched_parry_reference_bounds
