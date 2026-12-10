import LambertDigits.MultiValue.Model.Exponential.FullCards
import LambertDigits.MultiValue.Model.Exponential.CardOrbit
import LambertDigits.Resonance.Geometry.Converse.PoissonFibers

/-! # The complete multi-class source on a recorded card fiber

The source consists of all pairs of
physical read offset and prime class. Each selected site retains every
class coordinate. Its full card multiset and the excluded coordinates
give a literal finite fiber, with an explicit inverse to the source.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical

variable {rank : ℕ} {pivot : Fin rank}
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
variable (α : κ → Type*) [∀ c, Fintype (α c)] [∀ c, DecidableEq (α c)]

/-- Lift the actual site injection to every class coordinate. -/
def fullCellLoc (loc : (Σ c, α c) → ι) : (Σ c, α c × Fin rank) → ι × Fin rank :=
  fun x => (loc ⟨x.1, x.2.1⟩, x.2.2)

/-- Disjoint physical sites give disjoint full vector coordinates. -/
theorem fullCellLoc_injective (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc) :
    Function.Injective (fullCellLoc (rank := rank) α loc) := by
  rintro ⟨c, u, b⟩ ⟨d, v, e⟩ he
  have hsite := hloc (congrArg Prod.fst he)
  have hclass := congrArg Prod.snd he
  dsimp only [fullCellLoc] at hsite hclass
  cases hsite
  cases hclass
  rfl

/-- The source coordinates outside all selected full sites. -/
abbrev FullOutsideCounts (loc : (Σ c, α c) → ι) :=
  ExcludedExponents (cellSiteMask (fun c => α c × Fin rank) (fullCellLoc α loc))

/-- Validity only constrains the pivot exponent at the receiving site. -/
def validFullPosition (offset : ∀ c, α c → ℤ) {cards : ∀ c, α c → MultiCard pivot}
    (v : CardPositionState α cards) : Prop :=
  ∀ c u, ValidCard (offset c u) ((v c).val u)

/-- Every physical arrangement with a nonnegative receiving pivot exponent. -/
abbrev ValidFullPosition (offset : ∀ c, α c → ℤ) (cards : ∀ c, α c → MultiCard pivot) :=
  {v : CardPositionState α cards // validFullPosition α offset v}

/-- All class counts at the selected sites, recovered from the full cards. -/
def fullPositionCounts (offset : ∀ c, α c → ℤ) {cards : ∀ c, α c → MultiCard pivot}
    (v : CardPositionState α cards) : RawCellExponents (fun c => α c × Fin rank) :=
  fun c ub => cardCounts (offset c ub.1) ((v c).val ub.1) ub.2

/-- Insert one full-card arrangement into the unchanged ambient source. -/
def fullPositionInsert (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (offset : ∀ c, α c → ℤ) {cards : ∀ c, α c → MultiCard pivot}
    (outside : FullOutsideCounts (rank := rank) α loc) (v : CardPositionState α cards) :
    ι × Fin rank → ℕ :=
  insertCellCounts (fun c => α c × Fin rank) (fullCellLoc α loc)
    (fullCellLoc_injective α loc hloc) (fullPositionCounts α offset v) outside

/-- The insertion preserves every class coordinate of every selected site. -/
theorem fullPositionInsert_selected (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (offset : ∀ c, α c → ℤ) {cards : ∀ c, α c → MultiCard pivot}
    (outside : FullOutsideCounts (rank := rank) α loc) (v : CardPositionState α cards)
    (c : κ) (u : α c) (b : Fin rank) :
    fullPositionInsert α loc hloc offset outside v (loc ⟨c, u⟩, b) =
      cardCounts (offset c u) ((v c).val u) b :=
  insertCellCounts_selected (fun c => α c × Fin rank) (fullCellLoc α loc)
    (fullCellLoc_injective α loc hloc) _ outside c (u, b)

/-- the actual record is the complete card multiset
in every cell together with the counts outside the selected full sites.
-/
def fullCardProtocol (loc : (Σ c, α c) → ι) (offset : ∀ c, α c → ℤ)
    (x : ι × Fin rank → ℕ) :
    (κ → Multiset (MultiCard pivot)) × FullOutsideCounts (rank := rank) α loc :=
  (fun c => valueMultiset (fun u =>
      cardOfCounts pivot (offset c u) (fun b => x (loc ⟨c, u⟩, b))),
    outsideCounts (fun c => α c × Fin rank) (fullCellLoc α loc) x)

/-- The literal fiber of the full multi-class source over a recorded
complete-card multiset and excluded-count vector. -/
def fullCardFiber (loc : (Σ c, α c) → ι) (offset : ∀ c, α c → ℤ)
    (cards : ∀ c, α c → MultiCard pivot) (outside : FullOutsideCounts (rank := rank) α loc) :
    Set (ι × Fin rank → ℕ) :=
  {x | fullCardProtocol α loc offset x = ((fun c => valueMultiset (cards c)), outside)}

/-- Insertion of a valid full arrangement lies in its recorded source fiber. -/
theorem fullPositionInsert_mem_fullCardFiber
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (offset : ∀ c, α c → ℤ) (cards : ∀ c, α c → MultiCard pivot)
    (outside : FullOutsideCounts (rank := rank) α loc) (v : ValidFullPosition α offset cards) :
    fullPositionInsert α loc hloc offset outside v.val ∈
      fullCardFiber α loc offset cards outside := by
  apply Prod.ext
  · funext c
    change valueMultiset (fun u => cardOfCounts pivot (offset c u)
      (fun b => fullPositionInsert α loc hloc offset outside v.val (loc ⟨c, u⟩, b))) = _
    simp only [fullPositionInsert_selected]
    have hc : (fun u => cardOfCounts pivot (offset c u)
        (cardCounts (offset c u) ((v.val c).val u))) = (v.val c).val := by
      funext u
      exact cardOfCounts_cardCounts _ _ (v.property c u)
    rw [hc]
    exact cardPositionState_multiset α cards v.val c
  · exact insertCellCounts_outside (fun c => α c × Fin rank) (fullCellLoc α loc)
      (fullCellLoc_injective α loc hloc) _ outside

/-- Recover the physical arrangement from its actual ambient source. -/
def fullPositionFromRaw (loc : (Σ c, α c) → ι) (offset : ∀ c, α c → ℤ)
    (cards : ∀ c, α c → MultiCard pivot) (outside : FullOutsideCounts (rank := rank) α loc)
    (x : ↥(fullCardFiber α loc offset cards outside)) : ValidFullPosition α offset cards :=
  ⟨fun c => ⟨fun u => cardOfCounts pivot (offset c u) (fun b => x.val (loc ⟨c, u⟩, b)), by
    apply (mem_orbitAssignments_iff_multiset (cards c) _).mpr
    exact congrFun (congrArg Prod.fst x.property) c⟩,
    fun c u => cardOfCounts_valid pivot (offset c u) _⟩

/-- An explicit equivalence between
the finite valid physical arrangements and the literal countable-source
fiber. No extra random labels or counts are hidden by this map.
-/
def fullCardFiberEquiv (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (offset : ∀ c, α c → ℤ) (cards : ∀ c, α c → MultiCard pivot)
    (outside : FullOutsideCounts (rank := rank) α loc) :
    ValidFullPosition α offset cards ≃ ↥(fullCardFiber α loc offset cards outside) where
  toFun v := ⟨fullPositionInsert α loc hloc offset outside v.val,
    fullPositionInsert_mem_fullCardFiber α loc hloc offset cards outside v⟩
  invFun := fullPositionFromRaw α loc offset cards outside
  left_inv v := by
    apply Subtype.ext
    funext c
    apply Subtype.ext
    funext u
    change cardOfCounts pivot (offset c u)
      (fun b => fullPositionInsert α loc hloc offset outside v.val (loc ⟨c, u⟩, b)) = _
    simp only [fullPositionInsert_selected]
    exact cardOfCounts_cardCounts _ _ (v.property c u)
  right_inv x := by
    apply Subtype.ext
    have hcounts : fullPositionCounts α offset (fullPositionFromRaw α loc offset cards outside x).val =
        cellCounts (fun c => α c × Fin rank) (fullCellLoc α loc) x.val := by
      funext c ub
      exact congrFun (cardCounts_cardOfCounts pivot (offset c ub.1)
        (fun b => x.val (loc ⟨c, ub.1⟩, b))) ub.2
    change insertCellCounts (fun c => α c × Fin rank) (fullCellLoc α loc)
      (fullCellLoc_injective α loc hloc)
      (fullPositionCounts α offset (fullPositionFromRaw α loc offset cards outside x).val)
      outside = x.val
    rw [hcounts]
    have hout : outsideCounts (fun c => α c × Fin rank) (fullCellLoc α loc) x.val = outside :=
      congrArg Prod.snd x.property
    exact (congrArg (fun y => insertCellCounts (fun c => α c × Fin rank) (fullCellLoc α loc)
      (fullCellLoc_injective α loc hloc)
      (cellCounts (fun c => α c × Fin rank) (fullCellLoc α loc) x.val) y) hout.symm).trans
      (insertCellCounts_restrict (fun c => α c × Fin rank) (fullCellLoc α loc)
        (fullCellLoc_injective α loc hloc) x.val)

/-- The actual excluded-coordinate factor with its class-specific means. -/
def fullOutsidePoissonWeight (mean : Fin rank → ℝ) (loc : (Σ c, α c) → ι)
    (outside : FullOutsideCounts (rank := rank) α loc) : ℝ :=
  poissonProductWeight (fun i => mean i.val.2) outside

/-- The literal product of the full card weights in a physical arrangement. -/
def fullPositionPoissonWeight (mean : Fin rank → ℝ) (offset : ∀ c, α c → ℤ)
    {cards : ∀ c, α c → MultiCard pivot} (v : CardPositionState α cards) : ℝ :=
  ∏ c, ∏ u : α c, fullCardWeight mean (offset c u) ((v c).val u)

/-- On its valid support a full card has exactly the product mass of
the recovered class-count vector. -/
theorem fullCardWeight_eq_counts_of_valid (mean : Fin rank → ℝ) (offset : ℤ)
    (card : MultiCard pivot) (hvalid : ValidCard offset card) :
    fullCardWeight mean offset card =
      ∏ b : Fin rank, poissonWeight (mean b) (cardCounts offset card b) := by
  have h := fullCardWeight_cardOfCounts pivot mean offset (cardCounts offset card)
  rw [cardOfCounts_cardCounts offset card hvalid] at h
  exact h

/-- The selected-coordinate mass is the product over literal site/class
coordinates, with no truncation of the nonpivot variables. -/
theorem fullPositionPoissonWeight_eq_counts
    (mean : Fin rank → ℝ) (offset : ∀ c, α c → ℤ)
    {cards : ∀ c, α c → MultiCard pivot} (v : ValidFullPosition α offset cards) :
    fullPositionPoissonWeight α mean offset v.val =
      ∏ x : Σ c, α c × Fin rank,
        poissonWeight (mean x.2.2) (fullPositionCounts α offset v.val x.1 x.2) := by
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro c _
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro u _
  exact fullCardWeight_eq_counts_of_valid mean (offset c u) ((v.val c).val u) (v.property c u)

/-- exact ambient product-Poisson factorization on
the true support of the inserted physical arrangement.
-/
theorem poissonWeight_insertFullPosition (mean : Fin rank → ℝ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (offset : ∀ c, α c → ℤ) (cards : ∀ c, α c → MultiCard pivot)
    (outside : FullOutsideCounts (rank := rank) α loc) (v : ValidFullPosition α offset cards) :
    poissonProductWeight (fun tb : ι × Fin rank => mean tb.2)
        (fullPositionInsert α loc hloc offset outside v.val) =
      fullOutsidePoissonWeight α mean loc outside * fullPositionPoissonWeight α mean offset v.val := by
  rw [poisson_mask_weight_factor _
    (cellSiteMask (fun c => α c × Fin rank) (fullCellLoc α loc))]
  have hout : (fun i : {i : ι × Fin rank //
      i ∉ cellSiteMask (fun c => α c × Fin rank) (fullCellLoc α loc)} =>
      fullPositionInsert α loc hloc offset outside v.val i) = outside :=
    insertCellCounts_outside (fun c => α c × Fin rank) (fullCellLoc α loc)
      (fullCellLoc_injective α loc hloc) _ outside
  rw [hout, mul_comm]
  congr 1
  rw [fullPositionPoissonWeight_eq_counts α mean offset v]
  unfold poissonProductWeight finiteProductWeight
  symm
  apply Fintype.prod_equiv
    (cellSiteEquiv (fun c => α c × Fin rank) (fullCellLoc α loc)
      (fullCellLoc_injective α loc hloc))
  intro x
  rcases x with ⟨c, u, b⟩
  congr 1
  exact (fullPositionInsert_selected α loc hloc offset outside v.val c u b).symm

#print axioms fullCardFiberEquiv
#print axioms poissonWeight_insertFullPosition

end LambertDigits.MultiValue.Model.Exponential
