import LambertDigits.Rates.Pisot.FinitePartition
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-! # Exact affine branches of the actual Pisot partition

The endpoints of every actual branch image
are again cuts, including the left limit at a digit discontinuity.
-/
noncomputable section
open Finset Set LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry
open scoped Classical
namespace LambertDigits.Rates.Pisot
variable {β : ℝ} (hβ : IsPisot β)

/-- The integer digit on a concrete partition atom. -/
def cellDigit (i : (pisotPartition hβ).Cell) : ℤ :=
  ⌊β * (pisotPartition hβ).left i⌋

theorem cellDigit_nonneg (i : (pisotPartition hβ).Cell) : 0 ≤ cellDigit hβ i :=
  Int.floor_nonneg.mpr (mul_nonneg (lt_trans zero_lt_one hβ.1).le
    ((pisotPartition hβ).left_nonneg i))

/-- No digit discontinuity occurs in the interior of a partition atom. -/
theorem cell_upper_digit_bound (i : (pisotPartition hβ).Cell) :
    β * (pisotPartition hβ).right i ≤ (cellDigit hβ i : ℝ) + 1 := by
  have hb : 0 < β := lt_trans zero_lt_one hβ.1
  by_contra hn
  have hn' : (cellDigit hβ i : ℝ)+1 < β*(pisotPartition hβ).right i := lt_of_not_ge hn
  let j : ℤ := cellDigit hβ i+1
  have hj0 : 0 ≤ j := by dsimp [j]; have := cellDigit_nonneg hβ i; omega
  have hjb : (j:ℝ) ≤ β := by
    have hright := mul_le_mul_of_nonneg_left ((pisotPartition hβ).right_le_one i) hb.le
    simp only [mul_one] at hright
    dsimp [j]
    push_cast
    linarith
  have hjcut : (j:ℝ)/β ∈ (pisotPartition hβ).cuts :=
    digit_mem_pisotCuts hβ (mem_digitCuts_of_int hj0 hjb)
  have hleft : (pisotPartition hβ).left i < (j:ℝ)/β := by
    rw [lt_div_iff₀ hb]
    have ht := Int.lt_floor_add_one (β*(pisotPartition hβ).left i)
    dsimp [j,cellDigit]
    push_cast
    nlinarith
  have hright : (j:ℝ)/β < (pisotPartition hβ).right i := by
    rw [div_lt_iff₀ hb]
    dsimp [j]
    push_cast
    nlinarith
  rcases (pisotPartition hβ).cut_outside i hjcut with h | h <;> linarith

theorem cell_floor_constant (i : (pisotPartition hβ).Cell) {x : ℝ}
    (hx : x ∈ (pisotPartition hβ).cell i) : ⌊β*x⌋ = cellDigit hβ i := by
  have hb : 0 < β := lt_trans zero_lt_one hβ.1
  apply Int.floor_eq_iff.mpr
  constructor
  · exact (Int.floor_le (β*(pisotPartition hβ).left i)).trans
      (mul_le_mul_of_nonneg_left hx.1 hb.le)
  · exact (mul_lt_mul_of_pos_left hx.2 hb).trans_le (cell_upper_digit_bound hβ i)

/-- The beta map is the literal affine branch on each actual atom. -/
theorem betaMap_eq_on_cell (i : (pisotPartition hβ).Cell) {x : ℝ}
    (hx : x ∈ (pisotPartition hβ).cell i) :
    betaMap β x = β*x-(cellDigit hβ i:ℝ) := by
  simp only [betaMap, Int.fract, cell_floor_constant hβ i hx]

/-- The lower endpoint of the image of an actual atom. -/
def branchLeft (i : (pisotPartition hβ).Cell) : ℝ :=
  β*(pisotPartition hβ).left i-(cellDigit hβ i:ℝ)

/-- The upper endpoint is the left limit at the right boundary. -/
def branchRight (i : (pisotPartition hβ).Cell) : ℝ :=
  β*(pisotPartition hβ).right i-(cellDigit hβ i:ℝ)

theorem branchLeft_eq (i : (pisotPartition hβ).Cell) :
    branchLeft hβ i = betaMap β ((pisotPartition hβ).left i) := by
  symm
  exact betaMap_eq_on_cell hβ i ⟨le_rfl,(pisotPartition hβ).left_lt_right i⟩

theorem branchLeft_mem (i : (pisotPartition hβ).Cell) :
    branchLeft hβ i ∈ (pisotPartition hβ).cuts := by
  rw [branchLeft_eq]
  exact betaMap_mem_pisotCuts hβ ((pisotPartition hβ).left_mem i)

theorem branchRight_le_one (i : (pisotPartition hβ).Cell) : branchRight hβ i ≤ 1 := by
  dsimp [branchRight]
  linarith [cell_upper_digit_bound hβ i]

theorem branchLeft_lt_right (i : (pisotPartition hβ).Cell) :
    branchLeft hβ i < branchRight hβ i := by
  dsimp [branchLeft,branchRight]
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left ((pisotPartition hβ).left_lt_right i)
    (lt_trans zero_lt_one hβ.1)) _

theorem branchRight_mem (i : (pisotPartition hβ).Cell) :
    branchRight hβ i ∈ (pisotPartition hβ).cuts := by
  by_cases he : branchRight hβ i = 1
  · rw [he]; exact (pisotPartition hβ).one_mem
  have hr : branchRight hβ i < 1 := lt_of_le_of_ne (branchRight_le_one hβ i) he
  have hfloor : ⌊β*(pisotPartition hβ).right i⌋ = cellDigit hβ i := by
    apply Int.floor_eq_iff.mpr
    constructor
    · have hleft := Int.floor_le (β*(pisotPartition hβ).left i)
      have hmono := mul_le_mul_of_nonneg_left ((pisotPartition hβ).left_lt_right i).le
        (lt_trans zero_lt_one hβ.1).le
      exact hleft.trans hmono
    · dsimp [branchRight] at hr
      linarith
  have heq : branchRight hβ i = betaMap β ((pisotPartition hβ).right i) := by
    simp only [branchRight,betaMap,Int.fract,hfloor]
  rw [heq]
  exact betaMap_mem_pisotCuts hβ ((pisotPartition hβ).right_mem i)

/-- The affine branch maps the entire actual atom onto its half-open image. -/
theorem betaMap_image_cell (i : (pisotPartition hβ).Cell) :
    betaMap β '' (pisotPartition hβ).cell i = Ico (branchLeft hβ i) (branchRight hβ i) := by
  have heq : betaMap β '' (pisotPartition hβ).cell i =
      (fun x : ℝ => β*x+(-(cellDigit hβ i:ℝ))) '' (pisotPartition hβ).cell i := by
    apply Set.image_congr
    intro x hx
    rw [betaMap_eq_on_cell hβ i hx]
    ring
  rw [heq,IntervalPartition.cell,Set.image_affine_Ico (lt_trans zero_lt_one hβ.1)]
  rfl

/-- A target atom is either entirely in a branch image or disjoint from it. -/
theorem cell_subset_branch_of_mem (i j : (pisotPartition hβ).Cell) {x : ℝ}
    (hx : x ∈ (pisotPartition hβ).cell j)
    (him : x ∈ Ico (branchLeft hβ i) (branchRight hβ i)) :
    (pisotPartition hβ).cell j ⊆ Ico (branchLeft hβ i) (branchRight hβ i) := by
  have hl : branchLeft hβ i ≤ (pisotPartition hβ).left j := by
    rcases (pisotPartition hβ).cut_outside j (branchLeft_mem hβ i) with h | h
    · exact h
    · linarith [hx.2,him.1]
  have hr : (pisotPartition hβ).right j ≤ branchRight hβ i := by
    rcases (pisotPartition hβ).cut_outside j (branchRight_mem hβ i) with h | h
    · linarith [hx.1,him.2]
    · exact h
  intro y hy
  exact ⟨hl.trans hy.1,hy.2.trans_le hr⟩

#print axioms betaMap_image_cell
#print axioms cell_subset_branch_of_mem
end LambertDigits.Rates.Pisot
