import LambertDigits.NumberFields.Binary.Law.DataSourceModel
import LambertDigits.NumberFields.Binary.Law.WeightedCountTail
import LambertDigits.Arithmetic.Model.PoissonTailRates

/-! # The weighted source tail at a fixed multiple of the original cutoff -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.PaperParameter
open LambertDigits.Additive.Model.TameModel
open scoped Classical BigOperators Topology
namespace LambertDigits.NumberFields.Binary.Law.DataSourceModel
variable {c t : ℕ} (d : PartiallyActiveData c t)
set_option backward.isDefEq.respectTransparency false

def bound : ℕ := WeightedSourceModel.weightBound (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ)

def tailCut (Y : ℝ) : ℕ := bound d * poissonTailCut Y

/-- The actual weighted count is bounded using the genuine total Poisson count. -/
theorem reference_tail (Y : ℝ) (cut : ℕ) :
    (reference d Y).eventMass (fun n => bound d * cut < n) ≤
      Real.exp (LambertDigits.NumberFields.Galois.ActiveSourceModel.mean d.factors.P₀ Y) / (2 : ℝ)^cut := by
  have hh := WeightedCount.tail_scaled_le Fin.val
    (coloredMeans (WeightedSourceModel.activePrimes d.factors.P₀ Y) d.factors.primeColor)
    (colored_means_nonneg _ _) (WeightedSourceModel.weight_le_bound Fin.val) cut
  rw [colored_means_sum] at hh
  exact hh

/-- Every source site has the same closed tail bound, independently of its coupling. -/
theorem coupling_tail {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling d C Y s) (i : Fin (k C Y)) (cut : ℕ) :
    K.law.eventMass (fun nz => bound d * cut < WeightedSourceModel.path Fin.val C Y nz.2 i) ≤
      Real.exp (LambertDigits.NumberFields.Galois.ActiveSourceModel.mean d.factors.P₀ Y) / (2 : ℝ)^cut := by
  rw [← event_mass_image K.law (fun nz => WeightedSourceModel.path Fin.val C Y nz.2 i),
    WeightedSourceModel.weighted_coordinate_image]
  exact reference_tail d Y cut

/-- The unchanged scalar full-prime tail controls the weighted source after scaling the cutoff. -/
theorem coupling_tail_le_full {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling d C Y s) (i : Fin (k C Y)) :
    K.law.eventMass (fun nz => tailCut d Y < WeightedSourceModel.path Fin.val C Y nz.2 i) ≤
      poissonTailRate Y := by
  apply (coupling_tail d K i (poissonTailCut Y)).trans
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (LambertDigits.NumberFields.Galois.ActiveSourceModel.mean_le_full _ Y)) (by positivity)

theorem reference_tail_tendsto :
    Tendsto (fun Y => (reference d Y).eventMass (fun n => tailCut d Y < n)) atTop (𝓝 0) := by
  apply squeeze_zero (fun Y => by
    unfold DiscreteDistribution.eventMass
    apply tsum_nonneg
    intro n
    split_ifs
    · exact (reference d Y).nonneg n
    · exact le_rfl) _ poissonTailRate_tendsto
  intro Y
  exact (reference_tail d Y (poissonTailCut Y)).trans (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (LambertDigits.NumberFields.Galois.ActiveSourceModel.mean_le_full _ Y)) (by positivity))

#print axioms coupling_tail_le_full
#print axioms reference_tail_tendsto
end LambertDigits.NumberFields.Binary.Law.DataSourceModel
