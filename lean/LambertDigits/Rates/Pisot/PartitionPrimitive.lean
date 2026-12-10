import LambertDigits.Rates.Pisot.PartitionKernel
import LambertDigits.Rates.Parry.PrimitiveMatrix
import LambertDigits.Pisot.Parry.FullCylinder

/-! # Primitivity of the actual finite Pisot kernel

Every nonempty interval contains a full affine greedy branch. Actual orbit
points then give positive paths of the concrete transition matrix. The atom
at zero has a positive self-loop, so the finite hub argument applies.
-/
noncomputable section
open Finset Set LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry MeasureTheory Matrix
open scoped Classical
namespace LambertDigits.Rates.Pisot
variable {β : ℝ} (hβ : IsPisot β)

/-- A nonempty interval atom contains a full affine greedy branch. -/
theorem exists_full_interval_in_cell (i : (pisotPartition hβ).Cell) :
    ∃ n : ℕ, ∃ a : ℝ,
      Ico a (a+(β^n)⁻¹) ⊆ (pisotPartition hβ).cell i ∧
      (∀ x ∈ Ico a (a+(β^n)⁻¹), (betaMap β)^[n] x = β^n*(x-a)) ∧
      (betaMap β)^[n] '' Ico a (a+(β^n)⁻¹) = Ico (0:ℝ) 1 := by
  have hb : 0 < β := lt_trans zero_lt_one hβ.1
  let l := (pisotPartition hβ).left i
  let r := (pisotPartition hβ).right i
  let x := (l+r)/2
  let ε := (r-l)/4
  have hlr : l<r := (pisotPartition hβ).left_lt_right i
  have he : 0<ε := by dsimp [ε]; linarith
  have hxcell : x ∈ (pisotPartition hβ).cell i := by
    change l≤x ∧ x<r
    dsimp [x]
    constructor <;> linarith
  have hxunit := (pisotPartition hβ).cell_subset_unit i hxcell
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (inv_lt_one_of_one_lt₀ hβ.1)
  have hn' : (β^n)⁻¹ < ε := by simpa only [inv_pow] using hn
  let w := greedyWord β x n 0
  have hxword : x ∈ greedyCylinder β n w := ⟨hxunit,rfl⟩
  have hsub : greedyCylinder β n w ⊆ (pisotPartition hβ).cell i := by
    intro y hy
    have hd := (greedyCylinder_dist_lt_inv_pow hb n w hy hxword).trans hn'
    rw [Real.dist_eq] at hd
    have hh := abs_lt.mp hd
    change l≤y ∧ y<r
    dsimp [x,ε] at hh
    constructor <;> linarith
  obtain ⟨k,hsmall,_hwidth,hfull,honto⟩ :=
    exists_full_interval_in_greedyCylinder hβ.1 n w ⟨x,hxword⟩
  exact ⟨n+k,greedyCylinderLeft β n w,hsmall.trans hsub,hfull,honto⟩

theorem transitionMatrix_pos_of_covers (i j : (pisotPartition hβ).Cell)
    (h : branchCovers hβ i j) : 0 < transitionMatrix hβ i j := by
  rw [transitionMatrix,if_pos h]
  exact div_pos (cellLength_pos hβ j)
    (mul_pos (lt_trans zero_lt_one hβ.1) (cellLength_pos hβ i))

/-- Every actual step through two atoms is a positive matrix edge. -/
theorem transitionMatrix_pos_of_orbit (i j : (pisotPartition hβ).Cell) {x : ℝ}
    (hx : x ∈ (pisotPartition hβ).cell i)
    (hy : betaMap β x ∈ (pisotPartition hβ).cell j) :
    0 < transitionMatrix hβ i j := by
  apply transitionMatrix_pos_of_covers hβ i j
  apply cell_subset_branch_of_mem hβ i j hy
  rw [← betaMap_image_cell hβ i]
  exact ⟨x,hx,rfl⟩

/-- Actual orbit itineraries produce positive powers of the literal matrix. -/
theorem transitionMatrix_power_pos_of_orbit (n : ℕ) (i j : (pisotPartition hβ).Cell) {x : ℝ}
    (hx : x ∈ (pisotPartition hβ).cell i)
    (hy : (betaMap β)^[n] x ∈ (pisotPartition hβ).cell j) :
    0 < (transitionMatrix hβ ^ n) i j := by
  induction n generalizing i j x with
  | zero =>
    have he : i=j := (pisotPartition hβ).cell_eq_of_mem hx (by simpa using hy)
    subst j
    simp
  | succ n ih =>
    have hnunit := betaMap_iterate_mem_Ico β ((pisotPartition hβ).cell_subset_unit i hx) n
    obtain ⟨k,hk⟩ := (pisotPartition hβ).exists_cell hnunit
    have hn := ih i k hx hk
    have hstep := transitionMatrix_pos_of_orbit hβ k j hk
      (by simpa only [Function.iterate_succ_apply'] using hy)
    rw [pow_succ]
    exact LambertDigits.Rates.Parry.mul_entry_pos_of_path
      (LambertDigits.Rates.Parry.power_entry_nonneg (transitionMatrix_nonneg hβ) n)
      (transitionMatrix_nonneg hβ) hn hstep

/-- Every two actual interval atoms communicate through a full branch. -/
theorem transitionMatrix_communicates (i j : (pisotPartition hβ).Cell) :
    ∃ n : ℕ, 0 < (transitionMatrix hβ ^ n) i j := by
  obtain ⟨n,a,hsub,hfull,honto⟩ := exists_full_interval_in_cell hβ i
  obtain ⟨y,hy⟩ := (pisotPartition hβ).cell_nonempty j
  have hyunit := (pisotPartition hβ).cell_subset_unit j hy
  rw [← honto] at hyunit
  obtain ⟨x,hx,hxy⟩ := hyunit
  exact ⟨n,transitionMatrix_power_pos_of_orbit hβ n i j (hsub hx) (hxy ▸ hy)⟩

/-- The unique partition atom containing zero. -/
def zeroCell : (pisotPartition hβ).Cell :=
  ((pisotPartition hβ).exists_cell (x:=0) (by constructor <;> norm_num)).choose

theorem zero_mem_zeroCell : 0 ∈ (pisotPartition hβ).cell (zeroCell hβ) :=
  ((pisotPartition hβ).exists_cell (x:=0) (by constructor <;> norm_num)).choose_spec

theorem zeroCell_left : (pisotPartition hβ).left (zeroCell hβ)=0 :=
  le_antisymm (zero_mem_zeroCell hβ).1 ((pisotPartition hβ).left_nonneg _)

/-- Expansion at zero gives an actual positive self-loop. -/
theorem transitionMatrix_zeroCell_pos :
    0 < transitionMatrix hβ (zeroCell hβ) (zeroCell hβ) := by
  exact transitionMatrix_pos_of_orbit hβ _ _ (zero_mem_zeroCell hβ)
    (by simpa [betaMap] using zero_mem_zeroCell hβ)

/-- the actual finite transition matrix is primitive. -/
theorem transitionMatrix_primitive :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ i j, 0 < (transitionMatrix hβ ^ m) i j :=
  LambertDigits.Rates.Parry.exists_positive_power_of_communication (transitionMatrix_nonneg hβ)
    (zeroCell hβ) (transitionMatrix_zeroCell_pos hβ) (transitionMatrix_communicates hβ)

#print axioms transitionMatrix_power_pos_of_orbit
#print axioms transitionMatrix_primitive
end LambertDigits.Rates.Pisot
