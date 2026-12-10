import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.PermutationOrbitWeights
import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.PoissonCellProduct

/-!
# Several-cell position states and their concrete token cover

The quotient consists exactly of functions with the recorded position
multiset in each cell. Every fiber of the token projection has the proved
size equal to the product of the one-cell stabilizer multiplicities.
-/

namespace LambertDigits.Digits.Foundation.PoissonCells

open Finset
open scoped Classical
noncomputable section

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (α : κ → Type*) [∀ c, Fintype (α c)] [∀ c, DecidableEq (α c)]

abbrev CellPositionState (q : ∀ c, α c → ℤ) :=
  ∀ c, {v : α c → ℤ // v ∈ orbitAssignments (q c)}

def cellPositionProjection (q : ∀ c, α c → ℤ) (σ : ∀ c, Equiv.Perm (α c)) :
    CellPositionState α q :=
  fun c => ⟨permutedValue (q c) (σ c), mem_image_of_mem _ (mem_univ _)⟩

instance cellPositionState_nonempty (q : ∀ c, α c → ℤ) :
    Nonempty (CellPositionState α q) :=
  ⟨cellPositionProjection α q (fun c => Equiv.refl (α c))⟩

def cellPositionFiberEquiv (q : ∀ c, α c → ℤ) (v : CellPositionState α q) :
    {σ : ∀ c, Equiv.Perm (α c) // cellPositionProjection α q σ = v} ≃
      (∀ c, {σ : Equiv.Perm (α c) // permutedValue (q c) σ = (v c).val}) where
  toFun x c := ⟨x.val c, congrArg Subtype.val (congrFun x.property c)⟩
  invFun y := ⟨fun c => (y c).val, by
    funext c
    apply Subtype.ext
    exact (y c).property⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv y := by funext c; apply Subtype.ext; rfl

theorem cellPositionProjection_fiber_card (q : ∀ c, α c → ℤ)
    (v : CellPositionState α q) :
    (univ.filter fun σ => cellPositionProjection α q σ = v).card =
      ∏ c, tokenMultiplicity (q c) := by
  have he := Fintype.card_congr (cellPositionFiberEquiv α q v)
  rw [Fintype.card_pi] at he
  simpa only [Fintype.card_subtype] using
    he.trans (Finset.prod_congr rfl fun c _ => by
      rw [Fintype.card_subtype]
      exact tokenFiber_card (q c) (v c).property)

omit [DecidableEq κ] in
theorem cellPositionMultiplicity_pos (q : ∀ c, α c → ℤ) :
    0 < ∏ c, tokenMultiplicity (q c) :=
  Finset.prod_pos fun c _ => tokenMultiplicity_pos (q c)

omit [Fintype κ] [DecidableEq κ] in
theorem cellPositionState_multiset (q : ∀ c, α c → ℤ)
    (v : CellPositionState α q) (c : κ) :
    valueMultiset (v c).val = valueMultiset (q c) :=
  (mem_orbitAssignments_iff_multiset _ _).mp (v c).property

def poissonOrbitWeight (F : ∀ c, SafePoissonCell (α c))
    (v : CellPositionState α (fun c => (F c).q)) : ℝ :=
  ∏ c, ∏ u : α c, poissonWeight (F c).μ ((F c).A u - (v c).val u).toNat

omit [DecidableEq κ] in
theorem poissonOrbitWeight_pos (F : ∀ c, SafePoissonCell (α c))
    (v : CellPositionState α (fun c => (F c).q)) : 0 < poissonOrbitWeight α F v :=
  Finset.prod_pos fun c _ => Finset.prod_pos fun _u _ =>
    poissonWeight_pos (F c).mean_pos _

omit [DecidableEq κ] in
theorem poissonOrbitWeight_projection (F : ∀ c, SafePoissonCell (α c))
    (σ : ∀ c, Equiv.Perm (α c)) :
    poissonOrbitWeight α F (cellPositionProjection α (fun c => (F c).q) σ) =
      poissonCellProduct α F σ := rfl

omit [Fintype κ] [DecidableEq κ] in
/-- No negative exponent has been introduced by the quotient. -/
theorem cellPosition_exponent_nonnegative (F : ∀ c, SafePoissonCell (α c))
    (v : CellPositionState α (fun c => (F c).q)) (c : κ) (u : α c) :
    0 ≤ (F c).A u - (v c).val u := by
  obtain ⟨σ, _, heq⟩ := mem_image.mp (v c).property
  rw [← heq]
  exact (F c).exponent_nonnegative u (σ.symm u)

end
end LambertDigits.Digits.Foundation.PoissonCells
