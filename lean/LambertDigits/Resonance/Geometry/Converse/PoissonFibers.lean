import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonFiniteFibers
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonMaskedSource
import LambertDigits.Resonance.Geometry.Converse.ChartsWeights

/-!
# Actual fibers of the full Poisson source

Disjoint actual cell sites are described by an injective physical offset
map. The exterior coordinates are fixed. On the literal height-multiset
fiber, the full unbounded source has exactly the finite product-permutation
law. The multiplicity of equal auxiliary labels is the previously
established constant orbit factor.
-/

namespace LambertDigits.Resonance.Geometry.Converse

noncomputable section
open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
variable (α : κ → Type*) [∀ c, Fintype (α c)] [∀ c, DecidableEq (α c)]

/-- The actual union of all selected cell sites. Injectivity below is
precisely disjointness of the physical coordinates, including within cells. -/
def cellSiteMask (loc : (Σ c, α c) → ι) : Finset ι := univ.image loc

def cellSiteEquiv (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc) :
    (Σ c, α c) ≃ ↥(cellSiteMask α loc) :=
  Equiv.ofBijective (fun x => ⟨loc x, mem_image_of_mem loc (mem_univ x)⟩) ⟨
    fun x y h => hloc (congrArg Subtype.val h),
    fun y => by
      obtain ⟨x, hx, he⟩ := mem_image.mp y.property
      exact ⟨x, Subtype.ext he⟩⟩

def cellCounts (loc : (Σ c, α c) → ι) (x : ι → ℕ) : RawCellExponents α :=
  fun c u => x (loc ⟨c, u⟩)

def outsideCounts (loc : (Σ c, α c) → ι) (x : ι → ℕ) :
    ExcludedExponents (cellSiteMask α loc) := fun i => x i

def insertCellCounts (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (z : RawCellExponents α) (outside : ExcludedExponents (cellSiteMask α loc)) : ι → ℕ :=
  maskedSourceInsert (cellSiteMask α loc)
    (fun i => z ((cellSiteEquiv α loc hloc).symm i).1
      ((cellSiteEquiv α loc hloc).symm i).2) outside

theorem insertCellCounts_selected (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (z : RawCellExponents α) (outside : ExcludedExponents (cellSiteMask α loc))
    (c : κ) (u : α c) :
    insertCellCounts α loc hloc z outside (loc ⟨c, u⟩) = z c u := by
  change maskedSourceInsert (cellSiteMask α loc) _ outside
    ((cellSiteEquiv α loc hloc) ⟨c, u⟩) = _
  rw [maskedSourceInsert_selected, Equiv.symm_apply_apply]

theorem insertCellCounts_outside (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (z : RawCellExponents α) (outside : ExcludedExponents (cellSiteMask α loc)) :
    outsideCounts α loc (insertCellCounts α loc hloc z outside) = outside := by
  funext i
  exact maskedSourceInsert_excluded _ _ _ i

theorem insertCellCounts_restrict (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (x : ι → ℕ) :
    insertCellCounts α loc hloc (cellCounts α loc x) (outsideCounts α loc x) = x := by
  funext i
  by_cases hi : i ∈ cellSiteMask α loc
  · obtain ⟨⟨c, u⟩, hcu, rfl⟩ := mem_image.mp hi
    exact insertCellCounts_selected α loc hloc _ _ c u
  · exact maskedSourceInsert_excluded _ _ _ ⟨i, hi⟩

/-- The literal raw protocol: actual cell-height multisets and all excluded
counts. No ranks or auxiliary equal-height labels are recorded here. -/
def rawCellProtocol (loc : (Σ c, α c) → ι) (A : ∀ c, α c → ℤ) (x : ι → ℕ) :
    (κ → Multiset ℤ) × ExcludedExponents (cellSiteMask α loc) :=
  (fun c => valueMultiset (fun u => (x (loc ⟨c, u⟩) : ℤ) - A c u),
    outsideCounts α loc x)

def ambientSafeFiber (loc : (Σ c, α c) → ι) (F : ∀ c, SafePoissonCell (α c))
    (outside : ExcludedExponents (cellSiteMask α loc)) : Set (ι → ℕ) :=
  {x | (∀ c, valueMultiset (fun u => (F c).A u - (x (loc ⟨c, u⟩) : ℤ)) =
      valueMultiset (F c).q) ∧ outsideCounts α loc x = outside}

private theorem valueMultiset_neg_iff {δ : Type*} [Fintype δ] [DecidableEq δ]
    (f g : δ → ℤ) :
    valueMultiset (fun u => -f u) = valueMultiset (fun u => -g u) ↔
      valueMultiset f = valueMultiset g := by
  constructor
  · intro h
    have hh := congrArg (Multiset.map (fun x : ℤ => -x)) h
    simpa only [valueMultiset, Multiset.map_map, Function.comp_def, neg_neg] using hh
  · intro h
    simpa only [valueMultiset, Multiset.map_map, Function.comp_def] using
      congrArg (Multiset.map (fun x : ℤ => -x)) h

/-- The sign change is explicit: the original safe-cell convention is A-q,
whereas the paper records q=x-A. -/
theorem ambientSafeFiber_eq_protocol (loc : (Σ c, α c) → ι)
    (F : ∀ c, SafePoissonCell (α c))
    (outside : ExcludedExponents (cellSiteMask α loc)) :
    ambientSafeFiber α loc F outside =
      {x | rawCellProtocol α loc (fun c => (F c).A) x =
        ((fun c => valueMultiset (fun u => -(F c).q u)), outside)} := by
  ext x
  simp only [ambientSafeFiber, rawCellProtocol, Set.mem_setOf_eq, Prod.mk.injEq, funext_iff]
  apply and_congr_left
  intro hout
  apply forall_congr'
  intro c
  have h := valueMultiset_neg_iff (fun u => (F c).A u - (x (loc ⟨c, u⟩) : ℤ))
    ((F c).q)
  simpa only [neg_sub] using h.symm

def ambientSafeEquiv (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (F : ∀ c, SafePoissonCell (α c))
    (outside : ExcludedExponents (cellSiteMask α loc)) :
    CellExponentState α F ≃ ↥(ambientSafeFiber α loc F outside) where
  toFun z := ⟨insertCellCounts α loc hloc (forgetSafeExponents α F z) outside, by
    constructor
    · intro c
      simp only [insertCellCounts_selected]
      exact (z c).property
    · exact insertCellCounts_outside α loc hloc _ outside⟩
  invFun x := fun c => ⟨cellCounts α loc x.val c, x.property.1 c⟩
  left_inv z := by
    funext c
    apply Subtype.ext
    funext u
    exact insertCellCounts_selected α loc hloc _ outside c u
  right_inv x := by
    apply Subtype.ext
    change insertCellCounts α loc hloc (cellCounts α loc x.val) outside = x.val
    exact (congrArg (fun y => insertCellCounts α loc hloc (cellCounts α loc x.val) y)
      x.property.2.symm).trans (insertCellCounts_restrict α loc hloc x.val)

def outsidePoissonWeight (μ : ℝ) (loc : (Σ c, α c) → ι)
    (outside : ExcludedExponents (cellSiteMask α loc)) : ℝ :=
  poissonProductWeight (fun _ : {i : ι // i ∉ cellSiteMask α loc} => μ) outside

theorem outsidePoissonWeight_pos {μ : ℝ} (hμ : 0 < μ)
    (loc : (Σ c, α c) → ι) (outside : ExcludedExponents (cellSiteMask α loc)) :
    0 < outsidePoissonWeight α μ loc outside := by
  exact prod_pos (fun i hi => poissonWeight_pos hμ (outside i))

theorem poissonWeight_insertCellCounts (μ : ℝ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (F : ∀ c, SafePoissonCell (α c)) (hmean : ∀ c, (F c).μ = μ)
    (z : CellExponentState α F) (outside : ExcludedExponents (cellSiteMask α loc)) :
    poissonProductWeight (fun _ : ι => μ)
        (insertCellCounts α loc hloc (forgetSafeExponents α F z) outside) =
      outsidePoissonWeight α μ loc outside * poissonExponentWeight α F z := by
  rw [poisson_mask_weight_factor _ (cellSiteMask α loc)]
  have hout : (fun i : {i : ι // i ∉ cellSiteMask α loc} =>
      insertCellCounts α loc hloc (forgetSafeExponents α F z) outside i) = outside :=
    insertCellCounts_outside α loc hloc _ outside
  rw [hout, mul_comm]
  congr 1
  unfold poissonProductWeight finiteProductWeight poissonExponentWeight
  rw [← Fintype.prod_sigma (fun x : Σ c, α c => poissonWeight (F x.1).μ ((z x.1).val x.2))]
  symm
  apply Fintype.prod_equiv (cellSiteEquiv α loc hloc)
  intro x
  rcases x with ⟨c, u⟩
  rw [hmean c]
  congr 1
  exact (insertCellCounts_selected α loc hloc (forgetSafeExponents α F z) outside c u).symm

def ambientCellInsert (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (F : ∀ c, SafePoissonCell (α c))
    (outside : ExcludedExponents (cellSiteMask α loc))
    (σ : ∀ c, Equiv.Perm (α c)) : ι → ℕ :=
  insertCellCounts α loc hloc
    (forgetSafeExponents α F (cellExponentProjection α F σ)) outside

/-- The same positive repeated-height multiplicity occurs over every
physical natural-count array in the actual full-source fiber. -/
theorem ambientCellInsert_fiber_card
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (F : ∀ c, SafePoissonCell (α c))
    (outside : ExcludedExponents (cellSiteMask α loc))
    (x : ↥(ambientSafeFiber α loc F outside)) :
    (univ.filter (fun σ => ambientCellInsert α loc hloc F outside σ = x.val)).card =
      ∏ c, tokenMultiplicity (F c).q := by
  have he : univ.filter (fun σ => ambientCellInsert α loc hloc F outside σ = x.val) =
      univ.filter (fun σ => cellExponentProjection α F σ =
        (ambientSafeEquiv α loc hloc F outside).symm x) := by
    apply filter_congr
    intro σ hσ
    change ((ambientSafeEquiv α loc hloc F outside)
      (cellExponentProjection α F σ)).val = x.val ↔ _
    rw [← Subtype.ext_iff]
    exact (ambientSafeEquiv α loc hloc F outside).apply_eq_iff_eq_symm_apply
  rw [he]
  exact cellExponentProjection_fiber_card α F _

theorem ambientSafeFiber_mass (μ : ℝ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (F : ∀ c, SafePoissonCell (α c)) (hmean : ∀ c, (F c).μ = μ)
    (outside : ExcludedExponents (cellSiteMask α loc)) :
    weightedEventMass (poissonProductWeight (fun _ : ι => μ))
      (ambientSafeFiber α loc F outside) =
        outsidePoissonWeight α μ loc outside * poissonSafeNormalizer α F := by
  rw [weightedEventMass_subtype, ← (ambientSafeEquiv α loc hloc F outside).tsum_eq,
    tsum_fintype]
  change (∑ z : CellExponentState α F, poissonProductWeight (fun _ : ι => μ)
    (insertCellCounts α loc hloc (forgetSafeExponents α F z) outside)) = _
  simp_rw [poissonWeight_insertCellCounts α μ loc hloc F hmean]
  rw [← mul_sum]
  rfl

theorem ambientSafeFiber_mass_pos {μ : ℝ} (hμ : 0 < μ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (F : ∀ c, SafePoissonCell (α c)) (hmean : ∀ c, (F c).μ = μ)
    (outside : ExcludedExponents (cellSiteMask α loc)) :
    0 < weightedEventMass (poissonProductWeight (fun _ : ι => μ))
      (ambientSafeFiber α loc F outside) := by
  rw [ambientSafeFiber_mass α μ loc hloc F hmean outside]
  exact mul_pos (outsidePoissonWeight_pos α hμ loc outside) (poissonSafeNormalizer_pos α F)

variable {γ : Type*} [DecidableEq γ]

/-- Exact full-source joint mass. The right side is the actual normalized
finite product-permutation law, not a newly supplied conditional law. -/
theorem ambientSafeFiber_joint_mass (μ : ℝ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (F : ∀ c, SafePoissonCell (α c)) (hmean : ∀ c, (F c).μ = μ)
    (outside : ExcludedExponents (cellSiteMask α loc)) (code : (ι → ℕ) → γ) (b : γ) :
    weightedEventMass (poissonProductWeight (fun _ : ι => μ))
      {x | x ∈ ambientSafeFiber α loc F outside ∧ code x = b} =
      weightedEventMass (poissonProductWeight (fun _ : ι => μ))
        (ambientSafeFiber α loc F outside) *
        (poissonCellSample α F).law (fun σ => code (ambientCellInsert α loc hloc F outside σ)) b := by
  rw [weightedEventMass_subtype_event, ← (ambientSafeEquiv α loc hloc F outside).tsum_eq,
    tsum_fintype, ambientSafeFiber_mass α μ loc hloc F hmean outside]
  have hlaw := poisson_fiber_law_eq α F
    (fun z => code (insertCellCounts α loc hloc (forgetSafeExponents α F z) outside)) b
  change (poissonCellSample α F).law
    (fun σ => code (ambientCellInsert α loc hloc F outside σ)) b = _ at hlaw
  rw [hlaw]
  simp only [poissonExponentSample, positiveFiniteSample, Sample.law_ofWeights, sum_filter]
  have hsum : (∑ z : CellExponentState α F,
      if code ((ambientSafeEquiv α loc hloc F outside) z).val = b then
        poissonProductWeight (fun _ : ι => μ) ((ambientSafeEquiv α loc hloc F outside) z).val else 0) =
      outsidePoissonWeight α μ loc outside *
        ∑ z : CellExponentState α F,
          if code (insertCellCounts α loc hloc (forgetSafeExponents α F z) outside) = b then
            poissonExponentWeight α F z else 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro z hz
    change (if code (insertCellCounts α loc hloc (forgetSafeExponents α F z) outside) = b then
      poissonProductWeight (fun _ : ι => μ)
        (insertCellCounts α loc hloc (forgetSafeExponents α F z) outside) else 0) = _
    rw [poissonWeight_insertCellCounts α μ loc hloc F hmean]
    split_ifs <;> simp
  rw [hsum]
  change _ = (outsidePoissonWeight α μ loc outside * poissonSafeNormalizer α F) *
    (_ / poissonSafeNormalizer α F)
  rw [mul_assoc, mul_div_cancel₀ _ (poissonSafeNormalizer_pos α F).ne']

theorem ambientSafeFiber_conditional_law {μ : ℝ} (hμ : 0 < μ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (F : ∀ c, SafePoissonCell (α c)) (hmean : ∀ c, (F c).μ = μ)
    (outside : ExcludedExponents (cellSiteMask α loc)) (code : (ι → ℕ) → γ) (b : γ) :
    weightedEventMass (poissonProductWeight (fun _ : ι => μ))
      {x | x ∈ ambientSafeFiber α loc F outside ∧ code x = b} /
      weightedEventMass (poissonProductWeight (fun _ : ι => μ))
        (ambientSafeFiber α loc F outside) =
        (poissonCellSample α F).law (fun σ => code (ambientCellInsert α loc hloc F outside σ)) b := by
  rw [ambientSafeFiber_joint_mass α μ loc hloc F hmean outside code b]
  exact mul_div_cancel_left₀ _ (ambientSafeFiber_mass_pos α hμ loc hloc F hmean outside).ne'

#print axioms ambientSafeFiber_eq_protocol
#print axioms ambientCellInsert_fiber_card
#print axioms ambientSafeFiber_mass
#print axioms ambientSafeFiber_joint_mass
#print axioms ambientSafeFiber_conditional_law

end
end LambertDigits.Resonance.Geometry.Converse
