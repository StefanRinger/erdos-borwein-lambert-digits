import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.CellOrbitProjection

/-! # Exact finite orbit cover for arbitrary complete card values

The construction records the complete card multiset
in each cell. The existing scalar orbit proof is generalized to an
arbitrary value type, so equal full cards are never marked by their
original sites.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Digits.Foundation.PoissonCells
open scoped Classical

variable {κ Card : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq Card]
variable (α : κ → Type*) [∀ c, Fintype (α c)] [∀ c, DecidableEq (α c)]

/-- the literal physical arrangements of the
recorded complete-card multiset in every cell.
-/
abbrev CardPositionState (cards : ∀ c, α c → Card) :=
  ∀ c, {v : α c → Card // v ∈ orbitAssignments (cards c)}

/-- Forget artificial token labels, retaining the complete card values. -/
def cardPositionProjection (cards : ∀ c, α c → Card) (σ : ∀ c, Equiv.Perm (α c)) :
    CardPositionState α cards :=
  fun c => ⟨permutedValue (cards c) (σ c), mem_image_of_mem _ (mem_univ _)⟩

instance cardPositionState_nonempty (cards : ∀ c, α c → Card) :
    Nonempty (CardPositionState α cards) :=
  ⟨cardPositionProjection α cards (fun c => Equiv.refl (α c))⟩

/-- The token fiber is exactly the product of its one-cell fibers. -/
def cardPositionFiberEquiv (cards : ∀ c, α c → Card) (v : CardPositionState α cards) :
    {σ : ∀ c, Equiv.Perm (α c) // cardPositionProjection α cards σ = v} ≃
      (∀ c, {σ : Equiv.Perm (α c) // permutedValue (cards c) σ = (v c).val}) where
  toFun x c := ⟨x.val c, congrArg Subtype.val (congrFun x.property c)⟩
  invFun y := ⟨fun c => (y c).val, by
    funext c
    apply Subtype.ext
    exact (y c).property⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv y := by funext c; apply Subtype.ext; rfl

/-- Every physical arrangement has
the same token multiplicity, the product of the cell multiplicities.
-/
theorem cardPositionProjection_fiber_card (cards : ∀ c, α c → Card)
    (v : CardPositionState α cards) :
    (univ.filter fun σ => cardPositionProjection α cards σ = v).card =
      ∏ c, tokenMultiplicity (cards c) := by
  have he := Fintype.card_congr (cardPositionFiberEquiv α cards v)
  rw [Fintype.card_pi] at he
  simpa only [Fintype.card_subtype] using
    he.trans (Finset.prod_congr rfl fun c _ => by
      rw [Fintype.card_subtype]
      exact tokenFiber_card (cards c) (v c).property)

/-- The exact multiplicity is strictly positive, without distinctness
or positivity assumptions on the card values. -/
theorem cardPositionMultiplicity_pos (cards : ∀ c, α c → Card) :
    0 < ∏ c, tokenMultiplicity (cards c) :=
  Finset.prod_pos fun c _ => tokenMultiplicity_pos (cards c)

/-- Membership in the physical orbit is precisely preservation of the
full multiset in every cell. -/
theorem cardPositionState_multiset (cards : ∀ c, α c → Card)
    (v : CardPositionState α cards) (c : κ) :
    valueMultiset (v c).val = valueMultiset (cards c) :=
  (mem_orbitAssignments_iff_multiset _ _).mp (v c).property

#print axioms cardPositionProjection_fiber_card

end LambertDigits.MultiValue.Model.Exponential
