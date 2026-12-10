import LambertDigits.Probability.ProjectionInjective
import Mathlib.Logic.Equiv.Fin.Basic

/-! Geometry of the permutation of whole cell blocks.
-/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability

/-- Block z has m identical cell copies; there are q*m cells in total. -/
def blockList (q m : ℕ) (z : Fin q) : targetList (q * m) :=
  univ.image (fun r : Fin m => finProdFinEquiv (z, r))

/-- The first coordinate is the block number. -/
def blockIndex {q m : ℕ} (a : Fin (q * m)) : Fin q :=
  (finProdFinEquiv.symm a).1

@[simp] theorem blockIndex_mk {q m : ℕ} (z : Fin q) (r : Fin m) :
    blockIndex (finProdFinEquiv (z, r)) = z := by
  simp [blockIndex]

@[simp] theorem mem_block_list {q m : ℕ} (a : Fin (q * m)) (z : Fin q) :
    a ∈ blockList q m z ↔ blockIndex a = z := by
  constructor
  · intro ha
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha
    simp
  · intro ha
    apply Finset.mem_image.mpr
    refine ⟨(finProdFinEquiv.symm a).2, Finset.mem_univ _, ?_⟩
    rw [← ha]
    exact finProdFinEquiv.apply_symm_apply a

@[simp] theorem block_list_card (q m : ℕ) (z : Fin q) :
    (blockList q m z).card = m := by
  unfold blockList
  rw [Finset.card_image_of_injective]
  · simp
  · intro r r' h
    exact (Prod.mk.inj (finProdFinEquiv.injective h)).2

theorem block_list_disjoint {q m : ℕ} (z z' : Fin q) (hzz : z ≠ z') :
    Disjoint (blockList q m z) (blockList q m z') := by
  apply Finset.disjoint_left.mpr
  intro a haz haz'
  exact hzz ((mem_block_list a z).mp haz |>.symm.trans ((mem_block_list a z').mp haz'))

/-- With at least one copy, the block encoding is injective. -/
theorem block_list_injective {q m : ℕ} (hm : 0 < m) :
    Function.Injective (blockList q m) := by
  intro z z' h
  let r : Fin m := ⟨0, hm⟩
  have hz : finProdFinEquiv (z, r) ∈ blockList q m z := by simp
  rw [h] at hz
  simpa using hz

/-- Hypothetically, two distinct sites can read the same complete block. -/
@[simp] theorem block_list_hypothetical_intersection {q m : ℕ} (z : Fin q) :
    (blockList q m z ∩ blockList q m z).card = m := by simp

/-- Encoding a site sequence as a sequence of whole blocks. -/
def blockPath {q m : ℕ} (x : Fin q → Fin q) : path (q * m) q :=
  coordinates_image (fun _ => blockList q m) x

/-- Bijective site values hit each individual cell copy exactly once. -/
theorem block_n_one {q m : ℕ} (x : Fin q → Fin q) (hx : Function.Bijective x)
    (a : Fin (q * m)) : N (blockPath x) a = 1 := by
  unfold N hits blockPath coordinates_image
  simp only [mem_block_list]
  have hsum := hx.sum_comp (fun z => if blockIndex a = z then (1 : ℝ) else 0)
  simpa using hsum

/-- Under a realized permutation, lists from distinct sites are disjoint. -/
theorem block_realized_intersections_empty {q m : ℕ} (x : Fin q → Fin q)
    (hx : Function.Injective x) (i j : Fin q) (hij : i ≠ j) :
    (blockPath (m := m) x i ∩ blockPath x j) = ∅ := by
  exact Finset.disjoint_iff_inter_eq_empty.mp
    (block_list_disjoint (x i) (x j) (fun h => hij (hx h)))

/-- The full factorial pair count of the block permutation is zero. -/
theorem block_pair_count_zero {q m : ℕ} (x : Fin q → Fin q)
    (hx : Function.Bijective x) :
    (∑ a : Fin (q * m), N (blockPath x) a * (N (blockPath x) a - 1)) = 0 := by
  simp only [block_n_one x hx, sub_self, mul_zero, Finset.sum_const_zero]

#print axioms block_n_one
#print axioms block_realized_intersections_empty
end LambertDigits.Probability
