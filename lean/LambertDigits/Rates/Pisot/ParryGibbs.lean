import LambertDigits.Rates.Pisot.MarkovObservation
import LambertDigits.Rates.Parry.ObservedGibbs

/-! # The Gibbs lower bound for the actual greedy Pisot cylinders

The constant is a positive finite minimum
of actual stationary densities and actual partition lengths.
-/
noncomputable section
open Finset Set LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry MeasureTheory Matrix LambertDigits.Rates.Parry
open scoped Classical ENNReal
namespace LambertDigits.Rates.Pisot
variable {β : ℝ} (hβ : IsPisot β)
include hβ

/-- The concrete Gibbs coefficient of the actual finite interval presentation. -/
def gibbsConstant : ℝ := pathGibbsCoefficient (stationaryMass hβ) (cellLength hβ)

theorem gibbsConstant_pos : 0 < gibbsConstant hβ :=
  pathGibbsCoefficient_pos (stationaryMass_pos hβ) (cellLength_pos hβ)

/-- Every admissible actual greedy cylinder has positive Parry mass. -/
theorem greedyCylinder_mass_pos {r : ℕ} (w : Fin r → ℕ)
    (hw : (greedyCylinder β r w).Nonempty) :
    0 < (parryMeasure β).real (greedyCylinder β r w) := by
  letI : IsProbabilityMeasure (parryMeasure β) := parryMeasure_isProbabilityMeasure hβ.1
  have hb : 0 < β := lt_trans zero_lt_one hβ.1
  have hlen : greedyCylinderLeft β r w < greedyCylinderRight β r w := by
    rw [greedyCylinder_eq_Ico hb] at hw
    exact Set.nonempty_Ico.mp hw
  have hvol : 0 < (volume.restrict (Ico (0:ℝ) 1)) (greedyCylinder β r w) := by
    rw [Measure.restrict_apply (measurableSet_greedyCylinder β r w),
      Set.inter_eq_left.mpr (fun x hx=>hx.1),greedyCylinder_eq_Ico hb,Real.volume_Ico]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlen)
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro hz
  exact hvol.ne' ((parryMeasure_null_iff hβ.1 _).mp hz)

theorem transitionMatrix_zero_or_length (i j : (pisotPartition hβ).Cell) :
    transitionMatrix hβ i j=0 ∨
      transitionMatrix hβ i j=cellLength hβ j/(β*cellLength hβ i) := by
  by_cases h : branchCovers hβ i j
  · exact Or.inr (by simp [transitionMatrix,h])
  · exact Or.inl (by simp [transitionMatrix,h])

/-- the original greedy Parry cylinder has
the uniform Gibbs lower bound for every admissible finite word. -/
theorem parry_gibbs_lower {r : ℕ} (w : Fin r → ℕ)
    (hw : (greedyCylinder β r w).Nonempty) :
    gibbsConstant hβ / β^r ≤ (parryMeasure β).real (greedyCylinder β r w) := by
  have hp := greedyCylinder_mass_pos hβ w hw
  rw [greedyCylinder_mass_eq_terminal hβ w] at hp ⊢
  exact observedWeights_gibbs (transitionMatrix_stochastic hβ) (stationaryMass_pos hβ)
    (cellLength_pos hβ) (lt_trans zero_lt_one hβ.1) (transitionMatrix_zero_or_length hβ)
    (cellNatDigit hβ) (extendGreedyWord w) r hp

/-- The Gibbs estimate with no Markov premise. -/
theorem exists_parry_gibbs : ∃ c : ℝ, 0<c ∧ ∀ r : ℕ, ∀ w : Fin r → ℕ,
    (greedyCylinder β r w).Nonempty → c/β^r ≤ (parryMeasure β).real (greedyCylinder β r w) :=
  ⟨gibbsConstant hβ,gibbsConstant_pos hβ,fun _ w hw=>parry_gibbs_lower hβ w hw⟩

#print axioms parry_gibbs_lower
#print axioms exists_parry_gibbs
end LambertDigits.Rates.Pisot
