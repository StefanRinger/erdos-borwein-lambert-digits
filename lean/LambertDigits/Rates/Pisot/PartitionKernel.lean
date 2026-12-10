import LambertDigits.Rates.Pisot.PartitionTransport
import LambertDigits.Rates.Parry.StationaryMatrices

/-! # The genuine stationary Markov matrix of the Pisot partition -/
noncomputable section
open Finset Set LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry MeasureTheory Matrix
open scoped Classical ENNReal
namespace LambertDigits.Rates.Pisot
set_option backward.isDefEq.respectTransparency false
variable {β : ℝ} (hβ : IsPisot β)

/-- The positive length of a concrete interval atom. -/
def cellLength (i : (pisotPartition hβ).Cell) : ℝ :=
  (pisotPartition hβ).right i-(pisotPartition hβ).left i

theorem cellLength_pos (i : (pisotPartition hβ).Cell) : 0 < cellLength hβ i :=
  sub_pos.mpr ((pisotPartition hβ).left_lt_right i)

/-- The literal transition probability of the interval branch. -/
def transitionMatrix : Matrix (pisotPartition hβ).Cell (pisotPartition hβ).Cell ℝ :=
  fun i j => if branchCovers hβ i j then cellLength hβ j/(β*cellLength hβ i) else 0

theorem transitionMatrix_nonneg (i j : (pisotPartition hβ).Cell) :
    0 ≤ transitionMatrix hβ i j := by
  unfold transitionMatrix
  split_ifs
  · exact (div_pos (cellLength_pos hβ j)
      (mul_pos (lt_trans zero_lt_one hβ.1) (cellLength_pos hβ i))).le
  · exact le_rfl

theorem stationaryMass_eq_density_length (i : (pisotPartition hβ).Cell) :
    stationaryMass hβ i = (cellDensity hβ i).toReal * cellLength hβ i := by
  have he := congrArg (fun μ : Measure ℝ => μ Set.univ) (parry_restrict_cell hβ i)
  simp only [Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul] at he
  have hr := congrArg ENNReal.toReal he
  simpa only [stationaryMass,measureReal_def,ENNReal.toReal_mul,IntervalPartition.cell,
    Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr ((pisotPartition hβ).left_lt_right i).le),cellLength] using hr

theorem branchCoefficient_ne_top (i j : (pisotPartition hβ).Cell) :
    branchCoefficient hβ i j ≠ ⊤ := by
  unfold branchCoefficient
  split_ifs
  · exact ENNReal.div_ne_top
      (ENNReal.mul_ne_top (cellDensity_ne_top hβ i) ENNReal.ofReal_ne_top)
      (cellDensity_pos hβ j).ne'
  · exact ENNReal.zero_ne_top

/-- The true transition matrix exactly matches the actual Parry transport coefficient. -/
theorem transition_coefficient (i j : (pisotPartition hβ).Cell) :
    stationaryMass hβ i * transitionMatrix hβ i j / stationaryMass hβ j =
      (branchCoefficient hβ i j).toReal := by
  by_cases h : branchCovers hβ i j
  · simp only [transitionMatrix,branchCoefficient,if_pos h,ENNReal.toReal_div,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (lt_trans zero_lt_one hβ.1).le),
      stationaryMass_eq_density_length]
    have hb := (lt_trans zero_lt_one hβ.1).ne'
    have hi := (cellLength_pos hβ i).ne'
    have hj := (cellLength_pos hβ j).ne'
    have hdj := (ENNReal.toReal_pos (cellDensity_pos hβ j).ne' (cellDensity_ne_top hβ j)).ne'
    field_simp
    <;> ring
  · simp [transitionMatrix,branchCoefficient,h]

/-- The original Parry branch has the exact finite Markov decomposition. -/
theorem map_parry_cell_transition (i : (pisotPartition hβ).Cell) :
    ((parryMeasure β).restrict ((pisotPartition hβ).cell i)).map (betaMap β) =
      ∑ j, ENNReal.ofReal (stationaryMass hβ i * transitionMatrix hβ i j / stationaryMass hβ j) •
        (parryMeasure β).restrict ((pisotPartition hβ).cell j) := by
  rw [map_parry_cell_sum hβ i]
  apply Finset.sum_congr rfl
  intro j hj
  rw [transition_coefficient,ENNReal.ofReal_toReal (branchCoefficient_ne_top hβ i j)]

/-- The actual one-step joint mass of two concrete atoms. -/
def cellJointMass (i j : (pisotPartition hβ).Cell) : ℝ :=
  (parryMeasure β).real ((pisotPartition hβ).cell i ∩ (betaMap β) ⁻¹' (pisotPartition hβ).cell j)

theorem cellJointMass_eq (i j : (pisotPartition hβ).Cell) :
    cellJointMass hβ i j = stationaryMass hβ i * transitionMatrix hβ i j := by
  have he := congrArg (fun μ : Measure ℝ => μ Set.univ) (map_parry_cell_restrict hβ i j)
  simp only [Measure.restrict_apply_univ,Measure.map_apply (measurable_betaMap β)
    ((pisotPartition hβ).measurable_cell j),Measure.restrict_apply
    (((pisotPartition hβ).measurable_cell j).preimage (measurable_betaMap β)),
    Measure.smul_apply,smul_eq_mul] at he
  have hr := congrArg ENNReal.toReal he
  simp only [ENNReal.toReal_mul] at hr
  change (parryMeasure β).real ((betaMap β) ⁻¹' (pisotPartition hβ).cell j ∩
    (pisotPartition hβ).cell i) = (branchCoefficient hβ i j).toReal * stationaryMass hβ j at hr
  rw [← transition_coefficient,div_mul_cancel₀ _ (stationaryMass_pos hβ j).ne'] at hr
  simpa only [cellJointMass,Set.inter_comm] using hr

theorem sum_cellJointMass_row (i : (pisotPartition hβ).Cell) :
    ∑ j, cellJointMass hβ i j = stationaryMass hβ i := by
  letI : IsProbabilityMeasure (parryMeasure β) := parryMeasure_isProbabilityMeasure hβ.1
  have hd : Pairwise (fun j k : (pisotPartition hβ).Cell => Disjoint
      ((pisotPartition hβ).cell i ∩ (betaMap β) ⁻¹' (pisotPartition hβ).cell j)
      ((pisotPartition hβ).cell i ∩ (betaMap β) ⁻¹' (pisotPartition hβ).cell k)) := by
    intro j k hjk
    exact (((pisotPartition hβ).pairwise_disjoint hjk).preimage (betaMap β)).mono
      Set.inter_subset_right Set.inter_subset_right
  have hu : (⋃ j : (pisotPartition hβ).Cell,
      (pisotPartition hβ).cell i ∩ (betaMap β) ⁻¹' (pisotPartition hβ).cell j) =
      (pisotPartition hβ).cell i := by
    ext x
    simp only [mem_iUnion,mem_inter_iff,Set.mem_preimage]
    constructor
    · rintro ⟨j,hx,hj⟩; exact hx
    · intro hx
      obtain ⟨j,hj⟩ := (pisotPartition hβ).exists_cell (betaMap_mem_Ico β x)
      exact ⟨j,hx,hj⟩
  simp only [cellJointMass]
  rw [← measureReal_iUnion_fintype hd
    (fun j=>((pisotPartition hβ).measurable_cell i).inter
      (((pisotPartition hβ).measurable_cell j).preimage (measurable_betaMap β))),hu]
  rfl

theorem sum_cellJointMass_column (j : (pisotPartition hβ).Cell) :
    ∑ i, cellJointMass hβ i j = stationaryMass hβ j := by
  letI : IsProbabilityMeasure (parryMeasure β) := parryMeasure_isProbabilityMeasure hβ.1
  have hd : Pairwise (fun i k : (pisotPartition hβ).Cell => Disjoint
      ((pisotPartition hβ).cell i ∩ (betaMap β) ⁻¹' (pisotPartition hβ).cell j)
      ((pisotPartition hβ).cell k ∩ (betaMap β) ⁻¹' (pisotPartition hβ).cell j)) := by
    intro i k hik
    exact ((pisotPartition hβ).pairwise_disjoint hik).mono Set.inter_subset_left Set.inter_subset_left
  have hu : (⋃ i : (pisotPartition hβ).Cell,
      (pisotPartition hβ).cell i ∩ (betaMap β) ⁻¹' (pisotPartition hβ).cell j) =
      Ico (0:ℝ) 1 ∩ (betaMap β) ⁻¹' (pisotPartition hβ).cell j := by
    rw [← (pisotPartition hβ).iUnion_cell,Set.iUnion_inter]
  simp only [cellJointMass]
  rw [← measureReal_iUnion_fintype hd
    (fun i=>((pisotPartition hβ).measurable_cell i).inter
      (((pisotPartition hβ).measurable_cell j).preimage (measurable_betaMap β))),hu]
  have he := congrArg (fun μ : Measure ℝ => μ ((betaMap β) ⁻¹' (pisotPartition hβ).cell j))
    (parryMeasure_restrict_unitInterval β)
  rw [Measure.restrict_apply (((pisotPartition hβ).measurable_cell j).preimage
    (measurable_betaMap β)),Set.inter_comm] at he
  have hm := congrArg (fun μ : Measure ℝ => μ ((pisotPartition hβ).cell j))
    (map_parryMeasure_betaMap hβ.1)
  rw [Measure.map_apply (measurable_betaMap β) ((pisotPartition hβ).measurable_cell j)] at hm
  exact congrArg ENNReal.toReal (he.trans hm)

/-- The concrete matrix is row stochastic. -/
theorem transitionMatrix_stochastic : transitionMatrix hβ ∈ Matrix.rowStochastic ℝ _ := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨transitionMatrix_nonneg hβ,?_⟩
  intro i
  have he := sum_cellJointMass_row hβ i
  simp_rw [cellJointMass_eq] at he
  rw [← Finset.mul_sum] at he
  exact (mul_left_cancel₀ (stationaryMass_pos hβ i).ne') (he.trans (mul_one _).symm)

/-- The concrete stationary row is the actual Parry cell mass. -/
theorem transitionMatrix_stationary :
    stationaryMass hβ ᵥ* transitionMatrix hβ = stationaryMass hβ := by
  ext j
  change (∑ i, stationaryMass hβ i * transitionMatrix hβ i j) = stationaryMass hβ j
  simpa only [cellJointMass_eq] using sum_cellJointMass_column hβ j

#print axioms map_parry_cell_transition
#print axioms transitionMatrix_stochastic
#print axioms transitionMatrix_stationary
end LambertDigits.Rates.Pisot
