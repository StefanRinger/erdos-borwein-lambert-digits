import LambertDigits.Rates.Pisot.PartitionBranches
import Mathlib.MeasureTheory.Measure.Real

/-! # Exact Parry density on the concrete finite atoms

The coefficient below is the original
Parry series, restricted to an actual interval atom.
-/
noncomputable section
open Finset Set LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry MeasureTheory
open scoped Classical ENNReal
namespace LambertDigits.Rates.Pisot
variable {β : ℝ} (hβ : IsPisot β)

/-- The unnormalized constant density on a concrete partition atom. -/
def cellRawDensity (i : (pisotPartition hβ).Cell) : ℝ≥0∞ :=
  ∑' n : ℕ, if (pisotPartition hβ).right i ≤ (betaMap β)^[n] 1
    then ENNReal.ofReal ((β^n)⁻¹) else 0

/-- The normalized constant density from the original Parry formula. -/
def cellDensity (i : (pisotPartition hβ).Cell) : ℝ≥0∞ :=
  (parryRawMeasure β Set.univ)⁻¹ * cellRawDensity hβ i

theorem one_le_cellRawDensity (i : (pisotPartition hβ).Cell) : 1 ≤ cellRawDensity hβ i := by
  have h := ENNReal.le_tsum (f := fun n : ℕ =>
    if (pisotPartition hβ).right i ≤ (betaMap β)^[n] 1
      then ENNReal.ofReal ((β^n)⁻¹) else 0) 0
  simpa only [cellRawDensity,Function.iterate_zero_apply,pow_zero,inv_one,ENNReal.ofReal_one,
    if_pos ((pisotPartition hβ).right_le_one i)] using h

theorem cellRawDensity_le (i : (pisotPartition hβ).Cell) :
    cellRawDensity hβ i ≤ parryWeightSum β := by
  apply ENNReal.tsum_le_tsum
  intro n
  split_ifs <;> simp

theorem cellDensity_pos (i : (pisotPartition hβ).Cell) : 0 < cellDensity hβ i :=
  ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (parryRawMeasure_univ_lt_top hβ.1).ne)
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_cellRawDensity hβ i)))

theorem cellDensity_ne_top (i : (pisotPartition hβ).Cell) : cellDensity hβ i ≠ ⊤ := by
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one
      (one_le_parryRawMeasure_univ β)))
  · exact (lt_of_le_of_lt (cellRawDensity_le hβ i) (parryWeightSum_lt_top hβ.1)).ne

theorem cell_inter_initial (i : (pisotPartition hβ).Cell) {z : ℝ}
    (hz : z ∈ (pisotPartition hβ).cuts) :
    (pisotPartition hβ).cell i ∩ Ico (0:ℝ) z =
      if (pisotPartition hβ).right i ≤ z then (pisotPartition hβ).cell i else ∅ := by
  split_ifs with h
  · apply Set.inter_eq_left.mpr
    intro x hx
    exact ⟨((pisotPartition hβ).left_nonneg i).trans hx.1,hx.2.trans_le h⟩
  · have hz' : z ≤ (pisotPartition hβ).left i :=
      ((pisotPartition hβ).cut_outside i hz).resolve_right h
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,hxz⟩
    exact not_lt_of_ge (hz'.trans hx.1) hxz.2

/-- The actual normalized measure has a constant density on each atom. -/
theorem parry_restrict_cell (i : (pisotPartition hβ).Cell) :
    (parryMeasure β).restrict ((pisotPartition hβ).cell i) =
      cellDensity hβ i • volume.restrict ((pisotPartition hβ).cell i) := by
  ext s hs
  rw [Measure.restrict_apply hs,parryMeasure,Measure.smul_apply,parryRawMeasure,
    Measure.sum_apply _ (hs.inter ((pisotPartition hβ).measurable_cell i))]
  simp only [Measure.smul_apply,smul_eq_mul]
  rw [Measure.restrict_apply hs]
  have he (n : ℕ) :
      ENNReal.ofReal ((β^n)⁻¹) *
        (volume.restrict (Ico (0:ℝ) ((betaMap β)^[n] 1)))
          (s ∩ (pisotPartition hβ).cell i) =
      (if (pisotPartition hβ).right i ≤ (betaMap β)^[n] 1
        then ENNReal.ofReal ((β^n)⁻¹) else 0) *
          volume (s ∩ (pisotPartition hβ).cell i) := by
    rw [Measure.restrict_apply (hs.inter ((pisotPartition hβ).measurable_cell i)),
      Set.inter_assoc,cell_inter_initial hβ i (orbit_mem_pisotCuts hβ n)]
    split_ifs <;> simp
  simp_rw [he]
  rw [ENNReal.tsum_mul_right]
  exact (mul_assoc _ _ _).symm

/-- The true stationary mass of a concrete interval atom. -/
def stationaryMass (i : (pisotPartition hβ).Cell) : ℝ :=
  (parryMeasure β).real ((pisotPartition hβ).cell i)

theorem parry_cell_pos (i : (pisotPartition hβ).Cell) :
    0 < (parryMeasure β) ((pisotPartition hβ).cell i) := by
  have he := congrArg (fun μ : Measure ℝ => μ Set.univ) (parry_restrict_cell hβ i)
  simp only [Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul] at he
  rw [he,IntervalPartition.cell,Real.volume_Ico]
  exact ENNReal.mul_pos (cellDensity_pos hβ i).ne'
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr ((pisotPartition hβ).left_lt_right i))).ne'

theorem stationaryMass_pos (i : (pisotPartition hβ).Cell) : 0 < stationaryMass hβ i := by
  letI : IsProbabilityMeasure (parryMeasure β) := parryMeasure_isProbabilityMeasure hβ.1
  exact ENNReal.toReal_pos (parry_cell_pos hβ i).ne' (measure_ne_top _ _)

theorem sum_stationaryMass : ∑ i, stationaryMass hβ i = 1 := by
  letI : IsProbabilityMeasure (parryMeasure β) := parryMeasure_isProbabilityMeasure hβ.1
  simp only [stationaryMass]
  rw [← measureReal_iUnion_fintype
    (pisotPartition hβ).pairwise_disjoint (pisotPartition hβ).measurable_cell,
    (pisotPartition hβ).iUnion_cell,measureReal_def,parryMeasure_unitInterval hβ.1]
  simp

#print axioms parry_restrict_cell
#print axioms stationaryMass_pos
#print axioms sum_stationaryMass
end LambertDigits.Rates.Pisot
