import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.CellOrbitProjection

/-!
# Every natural exponent array in the recorded safe fiber

This is the literal multiset condition on all nonnegative integer exponents.
The equivalence with the position orbit proves both completeness and finiteness;
no artificial labels or independently chosen extra randomness survive.
-/

namespace LambertDigits.Digits.Foundation.PoissonCells

open Finset
open scoped Classical
noncomputable section

namespace SafePoissonCell

variable {α : Type*} [Fintype α] [DecidableEq α] (F : SafePoissonCell α)

abbrev ExponentFiber :=
  {z : α → ℕ // valueMultiset (fun u => F.A u - (z u : ℤ)) = valueMultiset F.q}

lemma orbit_exponent_nonnegative (v : {v : α → ℤ // v ∈ orbitAssignments F.q})
    (u : α) : 0 ≤ F.A u - v.val u := by
  obtain ⟨σ, _, heq⟩ := mem_image.mp v.property
  rw [← heq]
  exact F.exponent_nonnegative u (σ.symm u)

def orbitExponentEquiv : {v : α → ℤ // v ∈ orbitAssignments F.q} ≃ F.ExponentFiber where
  toFun v := ⟨fun u => (F.A u - v.val u).toNat, by
    have he : (fun u => F.A u - ((F.A u - v.val u).toNat : ℤ)) = v.val := by
      funext u
      rw [Int.toNat_of_nonneg (F.orbit_exponent_nonnegative v u)]
      ring
    rw [he]
    exact (mem_orbitAssignments_iff_multiset _ _).mp v.property⟩
  invFun z := ⟨fun u => F.A u - (z.val u : ℤ),
    (mem_orbitAssignments_iff_multiset _ _).mpr z.property⟩
  left_inv v := by
    apply Subtype.ext
    funext u
    change F.A u - ((F.A u - v.val u).toNat : ℤ) = v.val u
    rw [Int.toNat_of_nonneg (F.orbit_exponent_nonnegative v u)]
    ring
  right_inv z := by
    apply Subtype.ext
    funext u
    change (F.A u - (F.A u - (z.val u : ℤ))).toNat = z.val u
    simp

instance exponentFiber_fintype : Fintype F.ExponentFiber :=
  Fintype.ofEquiv _ F.orbitExponentEquiv

instance exponentFiber_nonempty : Nonempty F.ExponentFiber :=
  ⟨F.orbitExponentEquiv ⟨F.q, by
    apply (mem_orbitAssignments_iff_multiset _ _).mpr
    rfl⟩⟩

end SafePoissonCell

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (α : κ → Type*) [∀ c, Fintype (α c)] [∀ c, DecidableEq (α c)]

abbrev CellExponentState (F : ∀ c, SafePoissonCell (α c)) := ∀ c, (F c).ExponentFiber

def cellExponentEquiv (F : ∀ c, SafePoissonCell (α c)) :
    CellPositionState α (fun c => (F c).q) ≃ CellExponentState α F :=
  Equiv.piCongrRight fun c => (F c).orbitExponentEquiv

def cellExponentProjection (F : ∀ c, SafePoissonCell (α c))
    (σ : ∀ c, Equiv.Perm (α c)) : CellExponentState α F :=
  cellExponentEquiv α F (cellPositionProjection α (fun c => (F c).q) σ)

theorem cellExponentProjection_fiber_card (F : ∀ c, SafePoissonCell (α c))
    (z : CellExponentState α F) :
    (univ.filter fun σ => cellExponentProjection α F σ = z).card =
      ∏ c, tokenMultiplicity (F c).q := by
  have he : (univ.filter fun σ => cellExponentProjection α F σ = z) =
      univ.filter fun σ => cellPositionProjection α (fun c => (F c).q) σ =
        (cellExponentEquiv α F).symm z := by
    apply Finset.filter_congr
    intro σ hσ
    exact (cellExponentEquiv α F).eq_symm_apply.symm
  rw [he]
  exact cellPositionProjection_fiber_card α _ _

def poissonExponentWeight (F : ∀ c, SafePoissonCell (α c))
    (z : CellExponentState α F) : ℝ := ∏ c, ∏ u : α c, poissonWeight (F c).μ ((z c).val u)

omit [DecidableEq κ] [∀ c, DecidableEq (α c)] in
theorem poissonExponentWeight_pos (F : ∀ c, SafePoissonCell (α c))
    (z : CellExponentState α F) : 0 < poissonExponentWeight α F z :=
  Finset.prod_pos fun c _ => Finset.prod_pos fun _u _ => poissonWeight_pos (F c).mean_pos _

omit [DecidableEq κ] in
theorem poissonExponentWeight_projection (F : ∀ c, SafePoissonCell (α c))
    (σ : ∀ c, Equiv.Perm (α c)) :
    poissonExponentWeight α F (cellExponentProjection α F σ) = poissonCellProduct α F σ := rfl

end
end LambertDigits.Digits.Foundation.PoissonCells
