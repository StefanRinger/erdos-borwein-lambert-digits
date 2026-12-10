import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.ResonanceEmptyIntensity
import LambertDigits.NumberFields.Binary.Law.PairTransferCoupling

/-! # The actual empty-cell statistic average under the active source coupling -/

noncomputable section
open LambertDigits.NumberFields.Galois
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveEmptyField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
variable {c t : ℕ} (d : PartiallyActiveData c t)

def coupledPath (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (nz : ℕ × (LambertDigits.Additive.Model.TameParameters.Offset C Y × Fin (d.factors.maxMultiplier + 1) → ℕ)) :=
  markedPath d r C Y η good s (DataSourceModel.readPath d
    (fun i => read C Y η good s i.val) nz)

def empiricalPath (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) :=
  markedPath d r C Y η good s (DataSourceModel.arithmeticReadPath d C Y
    (fun i => read C Y η good s i.val) n)

theorem field_expectation (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    (s : Fin (Q Y))
    (f : (Fin (k C Y) → Finset (Fin (LambertDigits.Additive.Model.TameParameters.J C Y η))) → ℝ) :
    (field d r C Y η good K).expectation s f =
      (K s).law.mean (fun nz => f (coupledPath d r C Y η good s nz)) :=
  DataSourceModel.read_mean d (K s) (fun i => read C Y η good s i.val)
    (markedPath d r C Y η good s) f

theorem field_empty_eq (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    (field d r C Y η good K).empty =
      ∑ s, initialWeight Y s * (K s).law.mean
        (fun nz => emptyProportion (coupledPath d r C Y η good s nz)) := by
  rw [ReadField.empty_eq_weighted]
  apply sum_congr rfl
  intro s hs
  change initialWeight Y s * (field d r C Y η good K).expectation s emptyProportion = _
  rw [field_expectation]

theorem field_empty_le_empirical (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    (field d r C Y η good K).empty ≤
      (∑ s, initialWeight Y s * ∑ n ∈ classSample Y s,
        sampleWeight Y s n * emptyProportion (empiricalPath d r C Y η good s n)) +
          4 / lambda Y ^ 4 := by
  rw [field_empty_eq]
  calc
    _ ≤ ∑ s, initialWeight Y s *
        ((∑ n ∈ classSample Y s,
          sampleWeight Y s n * emptyProportion (empiricalPath d r C Y η good s n)) +
            4 / lambda Y ^ 4) := by
      apply sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      simpa only [one_mul, coupledPath, empiricalPath] using
        DataSourceModel.read_statistic_compare d (K s) (fun i => read C Y η good s i.val)
          (fun ys => emptyProportion (markedPath d r C Y η good s ys)) 1 (by norm_num)
          (fun ys => empty_proportion_nonneg _) (fun ys => empty_proportion_le_one _)
    _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, initial_weight_sum, one_mul]

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveEmptyField
