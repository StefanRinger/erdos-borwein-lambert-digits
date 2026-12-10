import LambertDigits.Rates.Pisot.PartitionDensity
import Mathlib.MeasureTheory.Measure.Sum

/-! # Exact transport of the original Parry measure between concrete atoms -/
noncomputable section
open Finset Set LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry MeasureTheory
open scoped Classical ENNReal
namespace LambertDigits.Rates.Pisot
set_option backward.isDefEq.respectTransparency false
variable {β : ℝ} (hβ : IsPisot β)

/-- Whether a target atom is contained in the actual branch image. -/
def branchCovers (i j : (pisotPartition hβ).Cell) : Prop :=
  (pisotPartition hβ).cell j ⊆ Ico (branchLeft hβ i) (branchRight hβ i)

/-- The literal Radon--Nikodym coefficient of one branch on a target atom. -/
def branchCoefficient (i j : (pisotPartition hβ).Cell) : ℝ≥0∞ :=
  if branchCovers hβ i j then
    cellDensity hβ i * ENNReal.ofReal β⁻¹ / cellDensity hβ j else 0

/-- Lebesgue measure is transported by the actual affine beta branch. -/
theorem map_volume_cell (i : (pisotPartition hβ).Cell) :
    ((volume : Measure ℝ).restrict ((pisotPartition hβ).cell i)).map (betaMap β) =
      ENNReal.ofReal β⁻¹ • volume.restrict (Ico (branchLeft hβ i) (branchRight hβ i)) := by
  have hb : 0 < β := lt_trans zero_lt_one hβ.1
  let f : ℝ → ℝ := fun x => β*x-(cellDigit hβ i:ℝ)
  have hf : Measurable f := (measurable_const.mul measurable_id).sub_const _
  have hg : Measurable (fun x : ℝ => x-(cellDigit hβ i:ℝ)) := by fun_prop
  have heq : ((volume : Measure ℝ).restrict ((pisotPartition hβ).cell i)).map (betaMap β) =
      ((volume : Measure ℝ).restrict ((pisotPartition hβ).cell i)).map f := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem ((pisotPartition hβ).measurable_cell i)] with x hx
    exact betaMap_eq_on_cell hβ i hx
  have hpre : f ⁻¹' Ico (branchLeft hβ i) (branchRight hβ i) =
      (pisotPartition hβ).cell i := by
    ext x
    simp only [Set.mem_preimage,Set.mem_Ico,IntervalPartition.cell,f,branchLeft,branchRight]
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor
    · exact (mul_le_mul_iff_right₀ hb).mp (by linarith)
    · exact (mul_lt_mul_iff_right₀ hb).mp (by linarith)
    · exact sub_le_sub_right (mul_le_mul_of_nonneg_left hl hb.le) _
    · exact sub_lt_sub_right (mul_lt_mul_of_pos_left hr hb) _
  have hglobal : (volume : Measure ℝ).map f = ENNReal.ofReal β⁻¹ • volume := by
    calc
      _ = ((volume : Measure ℝ).map (fun x => β*x)).map
          (fun x => x-(cellDigit hβ i:ℝ)) := by
            exact (Measure.map_map hg (measurable_const_mul β)).symm
      _ = _ := by
        rw [Real.map_volume_mul_left hb.ne']
        rw [Measure.map_smul _ hg.aemeasurable]
        have ht : (volume : Measure ℝ).map (fun x => x-(cellDigit hβ i:ℝ)) = volume := by
          simpa only [sub_eq_add_neg] using map_add_right_eq_self (volume : Measure ℝ) (-(cellDigit hβ i:ℝ))
        rw [ht,abs_of_pos (inv_pos.mpr hb)]
  rw [heq,← hpre,← Measure.restrict_map hf measurableSet_Ico,hglobal,Measure.restrict_smul]

/-- Exact pushforward of the original Parry measure restricted to an atom. -/
theorem map_parry_cell (i : (pisotPartition hβ).Cell) :
    ((parryMeasure β).restrict ((pisotPartition hβ).cell i)).map (betaMap β) =
      (cellDensity hβ i * ENNReal.ofReal β⁻¹) •
        volume.restrict (Ico (branchLeft hβ i) (branchRight hβ i)) := by
  rw [parry_restrict_cell hβ i,Measure.map_smul _ (measurable_betaMap β).aemeasurable,
    map_volume_cell hβ i,smul_smul]

theorem branch_inter_cell (i j : (pisotPartition hβ).Cell) :
    (pisotPartition hβ).cell j ∩ Ico (branchLeft hβ i) (branchRight hβ i) =
      if branchCovers hβ i j then (pisotPartition hβ).cell j else ∅ := by
  split_ifs with h
  · exact Set.inter_eq_left.mpr h
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,him⟩
    exact h (cell_subset_branch_of_mem hβ i j hx him)

/-- The branch restriction on a target atom is exactly a scalar multiple
of the original Parry restriction there. -/
theorem map_parry_cell_restrict (i j : (pisotPartition hβ).Cell) :
    (((parryMeasure β).restrict ((pisotPartition hβ).cell i)).map (betaMap β)).restrict
      ((pisotPartition hβ).cell j) =
        branchCoefficient hβ i j • (parryMeasure β).restrict ((pisotPartition hβ).cell j) := by
  rw [map_parry_cell hβ i,Measure.restrict_smul,
    Measure.restrict_restrict ((pisotPartition hβ).measurable_cell j),branch_inter_cell]
  by_cases h : branchCovers hβ i j
  · rw [if_pos h,branchCoefficient,if_pos h,parry_restrict_cell hβ j,smul_smul,
      ENNReal.div_mul_cancel (cellDensity_pos hβ j).ne' (cellDensity_ne_top hβ j)]
  · simp [h,branchCoefficient]

/-- Every image of an atom is supported on the original unit interval. -/
theorem map_parry_cell_restrict_unit (i : (pisotPartition hβ).Cell) :
    (((parryMeasure β).restrict ((pisotPartition hβ).cell i)).map (betaMap β)).restrict
      (Ico (0:ℝ) 1) =
        ((parryMeasure β).restrict ((pisotPartition hβ).cell i)).map (betaMap β) := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact (ae_map_iff (measurable_betaMap β).aemeasurable
    (show MeasurableSet {x : ℝ | x ∈ Ico (0:ℝ) 1} from measurableSet_Ico)).mpr
      (Filter.Eventually.of_forall (fun x => betaMap_mem_Ico β x))

/-- The exact finite transport decomposition, before normalization by the
positive stationary cell masses. -/
theorem map_parry_cell_sum (i : (pisotPartition hβ).Cell) :
    ((parryMeasure β).restrict ((pisotPartition hβ).cell i)).map (betaMap β) =
      ∑ j, branchCoefficient hβ i j • (parryMeasure β).restrict ((pisotPartition hβ).cell j) := by
  calc
    _ = (((parryMeasure β).restrict ((pisotPartition hβ).cell i)).map (betaMap β)).restrict
        (Ico (0:ℝ) 1) := (map_parry_cell_restrict_unit hβ i).symm
    _ = _ := by
      rw [← (pisotPartition hβ).iUnion_cell,
        Measure.restrict_iUnion (pisotPartition hβ).pairwise_disjoint
          (pisotPartition hβ).measurable_cell,Measure.sum_fintype]
      apply Finset.sum_congr rfl
      intro j hj
      exact map_parry_cell_restrict hβ i j

#print axioms map_parry_cell_sum
end LambertDigits.Rates.Pisot
