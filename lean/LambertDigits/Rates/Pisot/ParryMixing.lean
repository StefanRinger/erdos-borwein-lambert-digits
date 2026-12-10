import LambertDigits.Rates.Pisot.MarkovObservation
import LambertDigits.Rates.Pisot.PartitionPrimitive

/-!
# Quantitative ψ-mixing of the Parry digit process

The prefactor is at least one; all matrices and measures are the finite
interval presentation of the original greedy beta transformation.
-/
noncomputable section
open Finset Set LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry MeasureTheory Matrix LambertDigits.Rates.Parry
open scoped Classical ENNReal
namespace LambertDigits.Rates.Pisot
variable {β : ℝ} (hβ : IsPisot β)

/-- A positive power of the actual finite Parry transition matrix. -/
def parryMixingPower : ℕ := Classical.choose (transitionMatrix_primitive hβ)

theorem parryMixingPower_pos : 0 < parryMixingPower hβ :=
  lt_of_lt_of_le Nat.zero_lt_one (Classical.choose_spec (transitionMatrix_primitive hβ)).1

theorem parryMixingPower_positive :
    ∀ i j, 0 < (transitionMatrix hβ ^ parryMixingPower hβ) i j :=
  (Classical.choose_spec (transitionMatrix_primitive hβ)).2

/-- The literal corrected prefactor `1/((1−ε) min π)`. -/
def parryMixingConstant : ℝ :=
  mixingConstant (transitionMatrix hβ) (stationaryMass hβ) (parryMixingPower hβ)

/-- The literal corrected rate `(1−ε)^(1/m)`. -/
def parryMixingRate : ℝ :=
  mixingRate (transitionMatrix hβ) (stationaryMass hβ) (parryMixingPower hβ)

theorem parryMixingConstant_ge_one : 1 ≤ parryMixingConstant hβ :=
  mixingConstant_ge_one (transitionMatrix_stochastic hβ) (stationaryMass_pos hβ)
    (sum_stationaryMass hβ) (parryMixingPower_positive hβ)

theorem parryMixingRate_bounds : 0 < parryMixingRate hβ ∧ parryMixingRate hβ < 1 :=
  mixingRate_bounds (transitionMatrix_stochastic hβ) (stationaryMass_pos hβ)
    (sum_stationaryMass hβ) (parryMixingPower_pos hβ) (parryMixingPower_positive hβ)

/-- actual greedy cylinders and arbitrary
measurable future events have the explicit relative mixing bound. -/
theorem greedyCylinder_future_mixing {r : ℕ} (w : Fin r → ℕ) (g : ℕ)
    {F : Set ℝ} (hF : MeasurableSet F) :
    |(parryMeasure β).real (greedyCylinder β r w ∩ (betaMap β)^[r+g] ⁻¹' F) -
      (parryMeasure β).real (greedyCylinder β r w) * (parryMeasure β).real F| ≤
      parryMixingConstant hβ * parryMixingRate hβ ^ g *
        (parryMeasure β).real (greedyCylinder β r w) * (parryMeasure β).real F := by
  have h := observedCylinder_psi_mixing (parryMeasure β) (parryCellLaw hβ)
    (transitionMatrix_stochastic hβ) (stationaryMass_pos hβ) (sum_stationaryMass hβ)
    (parryMeasure_eq_cellMixture hβ) (transitionMatrix_stationary hβ)
    (parryMixingPower_pos hβ) (parryMixingPower_positive hβ)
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

/-- the one-sided estimate is expressed
using the original future-coordinate event itself. -/
theorem greedyCylinder_future_upper {r : ℕ} (w : Fin r → ℕ) (g : ℕ)
    {F : Set ℝ} (hF : MeasurableSet F) :
    (parryMeasure β).real (greedyCylinder β r w ∩ (betaMap β)^[r+g] ⁻¹' F) ≤
      (1 + parryMixingConstant hβ * parryMixingRate hβ ^ g) *
        (parryMeasure β).real (greedyCylinder β r w) *
          (parryMeasure β).real ((betaMap β)^[r+g] ⁻¹' F) := by
  have h := (le_abs_self _).trans (greedyCylinder_future_mixing hβ w g hF)
  have heq : (parryMeasure β).real ((betaMap β)^[r+g] ⁻¹' F) =
      (parryMeasure β).real F := by
    rw [← map_measureReal_apply ((measurable_betaMap β).iterate (r+g)) hF,
      stationary_mixture_map_iterate (parryMeasure β) (parryCellLaw hβ)
        (transitionMatrix_stochastic hβ) (fun i => (stationaryMass_pos hβ i).le)
        (parryMeasure_eq_cellMixture hβ) (transitionMatrix_stationary hβ)
        (measurable_betaMap β) (parryCellLaw_map hβ)]
  rw [heq]
  nlinarith

include hβ in
/-- every actual Pisot digit process has
mixing constants in the required ranges, uniformly over words and gaps. -/
theorem parry_psi_mixing :
    ∃ C θ : ℝ, 1 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ r : ℕ, ∀ w : Fin r → ℕ, ∀ g : ℕ, ∀ F : Set ℝ, MeasurableSet F →
        (parryMeasure β).real (greedyCylinder β r w ∩ (betaMap β)^[r+g] ⁻¹' F) ≤
          (1 + C * θ ^ g) * (parryMeasure β).real (greedyCylinder β r w) *
            (parryMeasure β).real ((betaMap β)^[r+g] ⁻¹' F) :=
  ⟨parryMixingConstant hβ, parryMixingRate hβ, parryMixingConstant_ge_one hβ,
    (parryMixingRate_bounds hβ).1, (parryMixingRate_bounds hβ).2,
    fun _ w g _ hF => greedyCylinder_future_upper hβ w g hF⟩

end LambertDigits.Rates.Pisot

#print axioms LambertDigits.Rates.Pisot.greedyCylinder_future_mixing
#print axioms LambertDigits.Rates.Pisot.parry_psi_mixing
