import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# From interval bounds to domination by Lebesgue measure

This is the measure-theoretic extension step needed after Portmanteau. It does
not identify empirical masses of closed intervals with masses of their limit.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace LambertDigits.Pisot.Parry

/-- Domination on half-open intervals extends to all sets, by the actual
    outer-measure construction of Lebesgue measure. -/
theorem measure_le_smul_volume_of_Ioc (μ : Measure ℝ) (C : ℝ≥0)
    (h : ∀ a b : ℝ, μ (Ioc a b) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (b - a)) :
    μ ≤ C • (volume : Measure ℝ) := by
  let f : StieltjesFunction ℝ := C • StieltjesFunction.id
  have hf : f.measure = C • (volume : Measure ℝ) := by
    simp only [f, StieltjesFunction.measure_smul, Real.volume_eq_stieltjes_id]
  rw [← hf]
  change μ.toOuterMeasure ≤ f.measure.toOuterMeasure
  rw [StieltjesFunction.measure]
  change μ.toOuterMeasure ≤ OuterMeasure.ofFunction f.length f.length_empty
  apply OuterMeasure.le_ofFunction.mpr
  intro s
  rw [StieltjesFunction.length_eq]
  refine le_iInf fun a => le_iInf fun b => le_iInf fun hs => ?_
  have hs' : s ⊆ Ioc a b := by
    simpa only [botSet, not_isBot, Set.ofPred_false, sdiff_empty] using hs
  calc
    μ s ≤ μ (Ioc a b) := measure_mono hs'
    _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (b - a) := h a b
    _ = ENNReal.ofReal (f b - f a) := by
      change (C : ℝ≥0∞) * ENNReal.ofReal (b - a) =
        ENNReal.ofReal ((C : ℝ) * b - (C : ℝ) * a)
      rw [← mul_sub, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- The open-interval bound supplied by Portmanteau is sufficient. Enlarging
    only the right endpoint avoids any assumption that the limit is atomless. -/
theorem measure_le_smul_volume_of_Ioo (μ : Measure ℝ) (C : ℝ≥0)
    (h : ∀ a b : ℝ, μ (Ioo a b) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (b - a)) :
    μ ≤ C • (volume : Measure ℝ) := by
  apply measure_le_smul_volume_of_Ioc μ C
  intro a b
  have hlim : Tendsto (fun n : ℕ =>
      ENNReal.ofReal (b + 1 / ((n : ℝ) + 1) - a)) atTop
      (𝓝 (ENNReal.ofReal (b - a))) := by
    apply (ENNReal.continuous_ofReal.tendsto (b - a)).comp
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := b)).add
        tendsto_one_div_add_atTop_nhds_zero_nat).sub_const a
  apply ge_of_tendsto (ENNReal.Tendsto.const_mul hlim (a := (C : ℝ≥0∞))
    (Or.inr (by simp)))
  apply Eventually.of_forall
  intro n
  calc
    μ (Ioc a b) ≤ μ (Ioo a (b + 1 / ((n : ℝ) + 1))) := by
      apply measure_mono
      intro y hy
      exact ⟨hy.1, lt_of_le_of_lt hy.2 (lt_add_of_pos_right _ (by positivity))⟩
    _ ≤ _ := h _ _

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.measure_le_smul_volume_of_Ioc
#print axioms LambertDigits.Pisot.Parry.measure_le_smul_volume_of_Ioo
