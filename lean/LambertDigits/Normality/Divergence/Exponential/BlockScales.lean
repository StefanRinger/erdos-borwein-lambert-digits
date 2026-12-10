import LambertDigits.Normality.Divergence.Exponential.WindowScales

/-! Exact normalization of the actual full bottom blocks. -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks
open scoped Classical Topology

namespace LambertDigits.Normality.Divergence.Exponential.ActiveParameters

/-- Paper: lem:coverage (Lemma F.18), the actual full-bottom-block counting limit.
-/
theorem blockStep_div_cellH_tendsto_zero {a : ℕ} (d : MStarDataDiv a)
    {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun Y => (blockStep d κ Y : ℝ)/(cellH d Y : ℝ)) atTop (𝓝 0) := by
  have hh := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (cellH_cast_tendsto d)
  have h := (blockStep_div_logCellH_tendsto d hκ).mul hh
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [(logCellH_tendsto d).eventually_gt_atTop 0] with Y hH
  change (blockStep d κ Y : ℝ)/logCellH d Y *
    (Real.log (cellH d Y : ℝ)/(cellH d Y : ℝ)) = _
  change (blockStep d κ Y : ℝ)/logCellH d Y *
    (logCellH d Y/(cellH d Y : ℝ)) = _
  field_simp

/-- Paper: lem:coverage (Lemma F.18), the actual full-bottom-block counting limit.
-/
theorem floor_block_fraction_bounds {H S : ℕ} (hH : 0 < H) (hS : 0 < S) :
    1-(S : ℝ)/(H : ℝ) ≤ ((H/S : ℕ) : ℝ)*(S : ℝ)/(H : ℝ) ∧
      ((H/S : ℕ) : ℝ)*(S : ℝ)/(H : ℝ) ≤ 1 := by
  have hHreal : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hupper : ((H/S : ℕ) : ℝ)*(S : ℝ) ≤ (H : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self H S
  have hlower : (H : ℝ)-(S : ℝ) ≤ ((H/S : ℕ) : ℝ)*(S : ℝ) := by
    have hdecomp := Nat.div_add_mod H S
    rw [Nat.mul_comm S (H/S)] at hdecomp
    have hmod := Nat.mod_lt H hS
    have hnat : H ≤ (H/S)*S+S := by omega
    have hreal : (H : ℝ) ≤ ((H/S : ℕ) : ℝ)*(S : ℝ)+(S : ℝ) := by exact_mod_cast hnat
    linarith
  refine ⟨?_, (div_le_one hHreal).mpr hupper⟩
  have hh := div_le_div_of_nonneg_right hlower hHreal.le
  simpa only [sub_div, div_self hHreal.ne'] using hh

/-- Paper: lem:coverage (Lemma F.18), the actual full-bottom-block counting limit.
-/
theorem floor_block_fraction_tendsto_one {a : ℕ} (d : MStarDataDiv a)
    {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun Y => ((cellH d Y/blockStep d κ Y : ℕ) : ℝ)*
      (blockStep d κ Y : ℝ)/(cellH d Y : ℝ)) atTop (𝓝 1) := by
  have hlo := (blockStep_div_cellH_tendsto_zero d hκ).const_sub 1
  simp only [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [(cellH_tendsto d).eventually_gt_atTop 0,
      (L0_tendsto d).eventually_gt_atTop 0] with Y hH hL
    exact (floor_block_fraction_bounds hH (by dsimp only [blockStep]; omega)).1
  · filter_upwards [(cellH_tendsto d).eventually_gt_atTop 0,
      (L0_tendsto d).eventually_gt_atTop 0] with Y hH hL
    exact (floor_block_fraction_bounds hH (by dsimp only [blockStep]; omega)).2

def fullBottomCount {a : ℕ} (d : MStarDataDiv a) (angle κ : ℝ) (Y : ℕ) : ℕ :=
  fullCellCount d angle Y * (cellH d Y/blockStep d κ Y)

/-- Paper: lem:coverage (Lemma F.18), the actual full-bottom-block counting limit.
-/
theorem fullBottomCount_normalized_tendsto {a : ℕ} (d : MStarDataDiv a)
    {angle κ : ℝ} (hangle : 0 ≤ angle) (hκ : 0 < κ) :
    Tendsto (fun Y => (fullBottomCount d angle κ Y : ℝ)*
      (blockStep d κ Y : ℝ)/(ell d Y : ℝ)) atTop (𝓝 angle) := by
  have h := (fullCellCount_length_tendsto d hangle).mul
    (floor_block_fraction_tendsto_one d hκ)
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [(cellH_tendsto d).eventually_gt_atTop 0] with Y hH
  have hH0 : (cellH d Y : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  change (fullCellCount d angle Y : ℝ)*(cellH d Y : ℝ)/(ell d Y : ℝ)*
    (((cellH d Y/blockStep d κ Y : ℕ) : ℝ)*(blockStep d κ Y : ℝ)/(cellH d Y : ℝ)) = _
  simp only [fullBottomCount, Nat.cast_mul]
  field_simp

#print axioms blockStep_div_cellH_tendsto_zero
#print axioms floor_block_fraction_tendsto_one
#print axioms fullBottomCount_normalized_tendsto

end LambertDigits.Normality.Divergence.Exponential.ActiveParameters
