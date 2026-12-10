import LambertDigits.MultiValue.Model.Exponential.FullCardSource
import LambertDigits.Resonance.Geometry.Converse.PoissonRawFibers

/-! # Exact Poisson masses of full-card fibers

The finite permutation law below is
derived from the countable vector-Poisson source on the literal full-card
fiber. Zero class means and impossible negative pivot moves are retained
with their true zero weights. A conditional ratio is asserted only on a
positive source fiber; the unnormalized mass identities hold everywhere.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical

variable {rank : ℕ} {pivot : Fin rank}
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
variable (α : κ → Type*) [∀ c, Fintype (α c)] [∀ c, DecidableEq (α c)]

/-- The literal full-card product-permutation weight. -/
def fullCellAssignmentProduct (mean : Fin rank → ℝ) (offset : ∀ c, α c → ℤ)
    (cards : ∀ c, α c → MultiCard pivot) (σ : ∀ c, Equiv.Perm (α c)) : ℝ :=
  ∏ c, assignmentWeight (fun u r => fullCardWeight mean (offset c u) (cards c r)) (σ c)

/-- Insert the physical profile associated with a token permutation. -/
def fullCellInsert (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (offset : ∀ c, α c → ℤ) (cards : ∀ c, α c → MultiCard pivot)
    (outside : FullOutsideCounts (rank := rank) α loc) (σ : ∀ c, Equiv.Perm (α c)) :
    ι × Fin rank → ℕ :=
  fullPositionInsert α loc hloc offset outside (cardPositionProjection α cards σ)

/-- The physical profile has exactly the product-permutation weight. -/
theorem fullPositionPoissonWeight_projection (mean : Fin rank → ℝ)
    (offset : ∀ c, α c → ℤ) (cards : ∀ c, α c → MultiCard pivot)
    (σ : ∀ c, Equiv.Perm (α c)) :
    fullPositionPoissonWeight α mean offset (cardPositionProjection α cards σ) =
      fullCellAssignmentProduct α mean offset cards σ := rfl

/-- Every full permutation weight is nonnegative, including zero means. -/
theorem fullCellAssignmentProduct_nonneg {mean : Fin rank → ℝ}
    (hmean : ∀ b, 0 ≤ mean b) (offset : ∀ c, α c → ℤ)
    (cards : ∀ c, α c → MultiCard pivot) (σ : ∀ c, Equiv.Perm (α c)) :
    0 ≤ fullCellAssignmentProduct α mean offset cards σ :=
  prod_nonneg (fun c _ => assignmentWeight_nonneg _
    (fun u r => fullCardWeight_nonneg hmean (offset c u) (cards c r)) (σ c))

/-- Invalid reassignments vanish in the actual weight. -/
theorem fullPositionPoissonWeight_zero_of_invalid (mean : Fin rank → ℝ)
    (offset : ∀ c, α c → ℤ) {cards : ∀ c, α c → MultiCard pivot}
    (v : CardPositionState α cards) (hv : ¬ validFullPosition α offset v) :
    fullPositionPoissonWeight α mean offset v = 0 := by
  obtain ⟨c, hc⟩ := not_forall.mp hv
  obtain ⟨u, hu⟩ := not_forall.mp hc
  exact prod_eq_zero (mem_univ c) (prod_eq_zero (mem_univ u)
    (fullCardWeight_eq_zero_of_invalid mean (offset c u) ((v c).val u) hu))

/-- Nonzero permutation weight implies the actual support condition. -/
theorem fullCellAssignmentProduct_ne_zero_valid (mean : Fin rank → ℝ)
    (offset : ∀ c, α c → ℤ) (cards : ∀ c, α c → MultiCard pivot)
    (σ : ∀ c, Equiv.Perm (α c)) (hweight : fullCellAssignmentProduct α mean offset cards σ ≠ 0) :
    validFullPosition α offset (cardPositionProjection α cards σ) := by
  by_contra h
  apply hweight
  rw [← fullPositionPoissonWeight_projection]
  exact fullPositionPoissonWeight_zero_of_invalid α mean offset _ h

/-- The inserted source recovers the complete assigned card on the
true support, including every nonpivot count. -/
theorem fullCellInsert_card_of_weight_ne_zero (mean : Fin rank → ℝ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (offset : ∀ c, α c → ℤ) (cards : ∀ c, α c → MultiCard pivot)
    (outside : FullOutsideCounts (rank := rank) α loc) (σ : ∀ c, Equiv.Perm (α c))
    (hweight : fullCellAssignmentProduct α mean offset cards σ ≠ 0) (c : κ) (u : α c) :
    cardOfCounts pivot (offset c u)
        (fun b => fullCellInsert α loc hloc offset cards outside σ (loc ⟨c, u⟩, b)) =
      cards c ((σ c).symm u) := by
  unfold fullCellInsert
  simp only [fullPositionInsert_selected]
  exact cardOfCounts_cardCounts _ _
    (fullCellAssignmentProduct_ne_zero_valid α mean offset cards σ hweight c u)

private theorem sum_validFullPosition (offset : ∀ c, α c → ℤ)
    (cards : ∀ c, α c → MultiCard pivot) (f : CardPositionState α cards → ℝ)
    (hf : ∀ v, ¬ validFullPosition α offset v → f v = 0) :
    (∑ v : ValidFullPosition α offset cards, f v.val) = ∑ v : CardPositionState α cards, f v := by
  rw [← Finset.sum_subtype (univ.filter (validFullPosition α offset)) (by simp) f, sum_filter]
  apply sum_congr rfl
  intro v hv
  by_cases h : validFullPosition α offset v
  · simp only [if_pos h]
  · rw [if_neg h, hf v h]

/-- The exact outside factor divided by the positive token multiplicity.
It may vanish when an excluded class count has zero Poisson mass. -/
def fullFiberFactor (mean : Fin rank → ℝ) (loc : (Σ c, α c) → ι)
    (cards : ∀ c, α c → MultiCard pivot) (outside : FullOutsideCounts (rank := rank) α loc) : ℝ :=
  fullOutsidePoissonWeight α mean loc outside / ((∏ c, tokenMultiplicity (cards c) : ℕ) : ℝ)

/-- The exact fiber factor is nonnegative for nonnegative class means. -/
theorem fullFiberFactor_nonneg {mean : Fin rank → ℝ} (hmean : ∀ b, 0 ≤ mean b)
    (loc : (Σ c, α c) → ι) (cards : ∀ c, α c → MultiCard pivot)
    (outside : FullOutsideCounts (rank := rank) α loc) :
    0 ≤ fullFiberFactor α mean loc cards outside := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  change 0 ≤ poissonProductWeight
    (fun i : {i : ι × Fin rank //
      i ∉ cellSiteMask (fun c => α c × Fin rank) (fullCellLoc α loc)} => mean i.val.2) outside
  exact poissonProductWeight_nonneg (fun i => hmean i.val.2) outside

/-- The mass of the literal full
source fiber equals the finite permutation normalizer with its exact
outside and repeated-card multiplicity factors.
-/
theorem fullCardFiber_mass (mean : Fin rank → ℝ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (offset : ∀ c, α c → ℤ) (cards : ∀ c, α c → MultiCard pivot)
    (outside : FullOutsideCounts (rank := rank) α loc) :
    weightedEventMass (poissonProductWeight (fun tb : ι × Fin rank => mean tb.2))
        (fullCardFiber α loc offset cards outside) =
      fullFiberFactor α mean loc cards outside *
        ∑ σ : ∀ c, Equiv.Perm (α c), fullCellAssignmentProduct α mean offset cards σ := by
  rw [weightedEventMass_subtype, ← (fullCardFiberEquiv α loc hloc offset cards outside).tsum_eq,
    tsum_fintype]
  change (∑ v : ValidFullPosition α offset cards,
    poissonProductWeight (fun tb : ι × Fin rank => mean tb.2)
      (fullPositionInsert α loc hloc offset outside v.val)) = _
  simp_rw [poissonWeight_insertFullPosition α mean loc hloc offset cards outside]
  rw [← mul_sum, sum_validFullPosition α offset cards _
    (fullPositionPoissonWeight_zero_of_invalid α mean offset)]
  have hc := sum_constant_fiber (cardPositionProjection α cards) (∏ c, tokenMultiplicity (cards c))
    (fun v => by
      refine Eq.trans ?_ (cardPositionProjection_fiber_card α cards v)
      congr 1
      ext σ
      simp only [mem_filter, mem_univ, true_and]) (fullPositionPoissonWeight α mean offset)
  simp only [fullPositionPoissonWeight_projection] at hc
  rw [hc, fullFiberFactor]
  have hm : ((∏ c, tokenMultiplicity (cards c) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (cardPositionMultiplicity_pos α cards).ne'
  field_simp

variable {γ : Type*} [DecidableEq γ]

/-- The exact identity also holds after imposing an arbitrary actual
observable on the inserted ambient source. -/
theorem fullCardFiber_joint_mass (mean : Fin rank → ℝ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (offset : ∀ c, α c → ℤ) (cards : ∀ c, α c → MultiCard pivot)
    (outside : FullOutsideCounts (rank := rank) α loc)
    (code : (ι × Fin rank → ℕ) → γ) (target : γ) :
    weightedEventMass (poissonProductWeight (fun tb : ι × Fin rank => mean tb.2))
        {x | x ∈ fullCardFiber α loc offset cards outside ∧ code x = target} =
      fullFiberFactor α mean loc cards outside *
        ∑ σ ∈ univ.filter (fun σ => code (fullCellInsert α loc hloc offset cards outside σ) = target),
          fullCellAssignmentProduct α mean offset cards σ := by
  rw [weightedEventMass_subtype_event,
    ← (fullCardFiberEquiv α loc hloc offset cards outside).tsum_eq, tsum_fintype]
  let f : CardPositionState α cards → ℝ := fun v =>
    if code (fullPositionInsert α loc hloc offset outside v) = target then
      fullPositionPoissonWeight α mean offset v else 0
  have hsum : (∑ v : ValidFullPosition α offset cards,
      if code ((fullCardFiberEquiv α loc hloc offset cards outside) v).val = target then
        poissonProductWeight (fun tb : ι × Fin rank => mean tb.2)
          ((fullCardFiberEquiv α loc hloc offset cards outside) v).val else 0) =
      fullOutsidePoissonWeight α mean loc outside * ∑ v : ValidFullPosition α offset cards, f v.val := by
    rw [mul_sum]
    apply sum_congr rfl
    intro v hv
    change (if code (fullPositionInsert α loc hloc offset outside v.val) = target then
      poissonProductWeight (fun tb : ι × Fin rank => mean tb.2)
        (fullPositionInsert α loc hloc offset outside v.val) else 0) = _
    rw [poissonWeight_insertFullPosition α mean loc hloc offset cards outside]
    dsimp only [f]
    split_ifs <;> simp
  rw [hsum, sum_validFullPosition α offset cards f (by
    intro v hv
    dsimp only [f]
    rw [fullPositionPoissonWeight_zero_of_invalid α mean offset v hv]
    split_ifs <;> rfl)]
  have hc := sum_constant_fiber (cardPositionProjection α cards) (∏ c, tokenMultiplicity (cards c))
    (fun v => by
      refine Eq.trans ?_ (cardPositionProjection_fiber_card α cards v)
      congr 1
      ext σ
      simp only [mem_filter, mem_univ, true_and]) f
  have ht : (∑ σ ∈ univ.filter (fun σ => code (fullCellInsert α loc hloc offset cards outside σ) = target),
      fullCellAssignmentProduct α mean offset cards σ) = ∑ σ : ∀ c, Equiv.Perm (α c),
        f (cardPositionProjection α cards σ) := by
    rw [sum_filter]
    rfl
  rw [ht, hc, fullFiberFactor]
  have hm : ((∏ c, tokenMultiplicity (cards c) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (cardPositionMultiplicity_pos α cards).ne'
  field_simp

/-- the normalized physical-source law on every
positive recorded fiber is exactly the finite full-card permutation law.
No positivity of every class mean is required.
-/
theorem fullCardFiber_conditional_law (mean : Fin rank → ℝ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (offset : ∀ c, α c → ℤ) (cards : ∀ c, α c → MultiCard pivot)
    (outside : FullOutsideCounts (rank := rank) α loc)
    (hpositive : 0 < weightedEventMass
      (poissonProductWeight (fun tb : ι × Fin rank => mean tb.2))
      (fullCardFiber α loc offset cards outside))
    (code : (ι × Fin rank → ℕ) → γ) (target : γ) :
    weightedEventMass (poissonProductWeight (fun tb : ι × Fin rank => mean tb.2))
        {x | x ∈ fullCardFiber α loc offset cards outside ∧ code x = target} /
      weightedEventMass (poissonProductWeight (fun tb : ι × Fin rank => mean tb.2))
        (fullCardFiber α loc offset cards outside) =
      (∑ σ ∈ univ.filter (fun σ => code (fullCellInsert α loc hloc offset cards outside σ) = target),
        fullCellAssignmentProduct α mean offset cards σ) /
        (∑ σ : ∀ c, Equiv.Perm (α c), fullCellAssignmentProduct α mean offset cards σ) := by
  have hfactor : fullFiberFactor α mean loc cards outside ≠ 0 := by
    intro hz
    rw [fullCardFiber_mass α mean loc hloc offset cards outside, hz, zero_mul] at hpositive
    exact (lt_irrefl 0) hpositive
  rw [fullCardFiber_joint_mass α mean loc hloc offset cards outside code target,
    fullCardFiber_mass α mean loc hloc offset cards outside]
  exact mul_div_mul_left _ _ hfactor

/-- A finite full-card atom bound gives the actual unnormalized source
atom. Zero permutation normalizers and zero outside factors are included. -/
theorem fullCardFiber_joint_le_of_probability {mean : Fin rank → ℝ}
    (hmean : ∀ b, 0 ≤ mean b)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (offset : ∀ c, α c → ℤ) (cards : ∀ c, α c → MultiCard pivot)
    (outside : FullOutsideCounts (rank := rank) α loc)
    (code : (ι × Fin rank → ℕ) → γ) (target : γ) (cap : ℝ)
    (hfinite : 0 < ∑ σ : ∀ c, Equiv.Perm (α c), fullCellAssignmentProduct α mean offset cards σ →
      (∑ σ ∈ univ.filter (fun σ => code (fullCellInsert α loc hloc offset cards outside σ) = target),
        fullCellAssignmentProduct α mean offset cards σ) /
        (∑ σ : ∀ c, Equiv.Perm (α c), fullCellAssignmentProduct α mean offset cards σ) ≤ cap) :
    weightedEventMass (poissonProductWeight (fun tb : ι × Fin rank => mean tb.2))
      {x | x ∈ fullCardFiber α loc offset cards outside ∧ code x = target} ≤
      weightedEventMass (poissonProductWeight (fun tb : ι × Fin rank => mean tb.2))
        (fullCardFiber α loc offset cards outside) * cap := by
  rw [fullCardFiber_joint_mass α mean loc hloc offset cards outside code target,
    fullCardFiber_mass α mean loc hloc offset cards outside]
  by_cases ht : 0 < ∑ σ : ∀ c, Equiv.Perm (α c), fullCellAssignmentProduct α mean offset cards σ
  · have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mp (hfinite ht))
      (fullFiberFactor_nonneg α hmean loc cards outside)
    exact h.trans_eq (by ring)
  · have ht₀ : (∑ σ : ∀ c, Equiv.Perm (α c), fullCellAssignmentProduct α mean offset cards σ) = 0 :=
      le_antisymm (le_of_not_gt ht)
        (sum_nonneg (fun σ _ => fullCellAssignmentProduct_nonneg α hmean offset cards σ))
    have hn₀ : (∑ σ ∈ univ.filter (fun σ => code (fullCellInsert α loc hloc offset cards outside σ) = target),
        fullCellAssignmentProduct α mean offset cards σ) = 0 := by
      apply le_antisymm
      · apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun σ _ _ => fullCellAssignmentProduct_nonneg α hmean offset cards σ))
        exact ht₀.le
      · exact sum_nonneg (fun σ _ => fullCellAssignmentProduct_nonneg α hmean offset cards σ)
    rw [ht₀, hn₀]
    simp

/-- It suffices to identify the actual observable with its tower form
on the nonzero support of the full permutation weight. -/
theorem fullCardFiber_joint_le_of_supported_probability {mean : Fin rank → ℝ}
    (hmean : ∀ b, 0 ≤ mean b)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (offset : ∀ c, α c → ℤ) (cards : ∀ c, α c → MultiCard pivot)
    (outside : FullOutsideCounts (rank := rank) α loc)
    (code : (ι × Fin rank → ℕ) → γ) (towerCode : (∀ c, Equiv.Perm (α c)) → γ)
    (hcode : ∀ σ, fullCellAssignmentProduct α mean offset cards σ ≠ 0 →
      code (fullCellInsert α loc hloc offset cards outside σ) = towerCode σ)
    (target : γ) (cap : ℝ)
    (hfinite : 0 < ∑ σ : ∀ c, Equiv.Perm (α c), fullCellAssignmentProduct α mean offset cards σ →
      (∑ σ ∈ univ.filter (fun σ => towerCode σ = target), fullCellAssignmentProduct α mean offset cards σ) /
        (∑ σ : ∀ c, Equiv.Perm (α c), fullCellAssignmentProduct α mean offset cards σ) ≤ cap) :
    weightedEventMass (poissonProductWeight (fun tb : ι × Fin rank => mean tb.2))
      {x | x ∈ fullCardFiber α loc offset cards outside ∧ code x = target} ≤
      weightedEventMass (poissonProductWeight (fun tb : ι × Fin rank => mean tb.2))
        (fullCardFiber α loc offset cards outside) * cap := by
  apply fullCardFiber_joint_le_of_probability α hmean loc hloc offset cards outside code target cap
  intro ht
  rw [weighted_code_sum_eq_on_support (fullCellAssignmentProduct α mean offset cards)
    (fun σ => code (fullCellInsert α loc hloc offset cards outside σ)) towerCode hcode target]
  exact hfinite ht

#print axioms fullCardFiber_mass
#print axioms fullCardFiber_joint_mass
#print axioms fullCardFiber_conditional_law
#print axioms fullCellInsert_card_of_weight_ne_zero
#print axioms fullCardFiber_joint_le_of_supported_probability

end LambertDigits.MultiValue.Model.Exponential
