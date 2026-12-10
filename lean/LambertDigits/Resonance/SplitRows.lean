import LambertDigits.Resonance.SplitCoverage
import LambertDigits.Resonance.CoverageRecords

/-! # Reading all selected positions in the two-class model -/

noncomputable section
open Finset Real
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice


namespace SplitPoisson

variable {a : Fin 2 → ℕ} {d : MultiValueData a}
  (P : Grid) (D : Parameters) (C : ModelData d) (Y s : ℕ)
  (W : C.Dilation Y → Position (C.J Y) → PaperRestRecord 2 (C.D Y))
  (center : Fin 2 → ℤ)

def view (x : C.Source Y) (r : C.Dilation Y) (j : Position (C.J Y)) : Option ℕ :=
  shape D x (C.site Y s r j)

def picked (x : C.Source Y) (r : C.Dilation Y) : Finset (Position (C.J Y)) :=
  row P D s r (W r) center (view D C Y s x r) (C.L Y)

def pivotCounts (x : C.Source Y) : C.PivotRecord Y :=
  fun r => ⟨(picked P D C Y s W center x r).card,
    Nat.lt_succ_of_le ((card_le_univ _).trans_eq (by simp))⟩

def selected (x : C.Source Y) : Finset (C.ReadOffset Y) :=
  univ.biUnion fun r => (picked P D C Y s W center x r).image (C.site Y s r)

local notation "A" => picked P D C Y s W center
local notation "S" => selected P D C Y s W center
local notation "E" => pivotCounts P D C Y s W center

theorem picked_eq {x y : C.Source Y} (h : shape D x = shape D y) : A x = A y := by
  funext r
  have he : view D C Y s x r = view D C Y s y r := by funext j; exact congrFun h _
  rw [picked, he]; rfl

theorem selected_determined : Determined D S := by
  intro x y h
  rw [selected, picked_eq P D C Y s W center h]
  rfl

theorem pivot_determined : Determined D E := by
  intro x y h
  funext r
  apply Fin.ext
  exact congrArg card (congrFun (picked_eq P D C Y s W center h) r)

theorem selected_eligible (x : C.Source Y) : ∀ i ∈ S x, Eligible D x i := by
  intro i hi
  obtain ⟨r, _, hi⟩ := mem_biUnion.mp hi
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  exact (central_iff x _).mp (mem_row P D s r (W r) center _ hj).2.2

theorem picked_iff (x : C.Source Y) (r : C.Dilation Y) (j : Position (C.J Y)) :
    C.site Y s r j ∈ S x ↔ j ∈ A x r := by
  constructor
  · intro hi
    obtain ⟨r', _, hi⟩ := mem_biUnion.mp hi
    obtain ⟨j', hj', he⟩ := mem_image.mp hi
    have hr := (mem_row P D s r' (W r') center _ hj').1
    obtain ⟨rfl, rfl⟩ := C.rough_site_unshared Y s r' j' hr r j he.symm
    exact hj'
  · exact fun hj => mem_biUnion.mpr ⟨r, mem_univ r, mem_image_of_mem _ hj⟩

theorem selected_card (x : C.Source Y) :
    (S x).card = ∑ r : C.Dilation Y, (E x r : ℕ) := by
  have hd : (↑(univ : Finset (C.Dilation Y)) : Set (C.Dilation Y)).PairwiseDisjoint
      (fun r => (A x r).image (C.site Y s r)) := by
    intro r _ r' _ hne
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    obtain ⟨j', _, he⟩ := mem_image.mp hi'
    exact hne (C.rough_site_unshared Y s r j (mem_row P D s r (W r) center _ hj).1
      r' j' he).1.symm
  rw [selected, card_biUnion hd]
  apply sum_congr rfl
  intro r _
  apply card_image_of_injOn
  intro i hi j _ he
  exact (C.rough_site_unshared Y s r i (mem_row P D s r (W r) center _ hi).1 r j he.symm).2.symm

theorem exp_score (x : C.Source Y) (hθ : C.theta Y = D.cap) :
    Real.exp (-C.score Y (E x)) = D.cap ^ (S x).card := by
  rw [ModelData.score, hθ, selected_card, one_div, Real.log_inv, mul_neg, neg_neg,
    ← Nat.cast_sum, Real.exp_nat_mul, Real.exp_log D.cap_pos]

end SplitPoisson
end LambertDigits.Resonance.Lattice
