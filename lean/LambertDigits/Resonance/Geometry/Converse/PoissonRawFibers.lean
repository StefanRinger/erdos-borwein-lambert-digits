import LambertDigits.Resonance.Geometry.Converse.PoissonFibers

/-!
# Arbitrary original height multisets with actual zero weights

All original card heights are allowed. A reassignment with a negative
Poisson exponent receives exactly weight zero. The full raw fiber before
the opening process has the actual nonnegative product-permutation law.
No global safety assumption is used.
-/

namespace LambertDigits.Resonance.Geometry.Converse

noncomputable section
open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
variable (α : κ → Type*) [∀ c, Fintype (α c)] [∀ c, DecidableEq (α c)]

def validCellPosition (A : ∀ c, α c → ℤ) {q : ∀ c, α c → ℤ}
    (v : CellPositionState α q) : Prop := ∀ c u, 0 ≤ A c u + (v c).val u

abbrev ValidCellState (A q : ∀ c, α c → ℤ) :=
  {v : CellPositionState α q // validCellPosition α A v}

def positionCounts (A : ∀ c, α c → ℤ) {q : ∀ c, α c → ℤ}
    (v : CellPositionState α q) : RawCellExponents α :=
  fun c u => (A c u + (v c).val u).toNat

def positionInsert (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (A : ∀ c, α c → ℤ) {q : ∀ c, α c → ℤ}
    (outside : ExcludedExponents (cellSiteMask α loc)) (v : CellPositionState α q) : ι → ℕ :=
  insertCellCounts α loc hloc (positionCounts α A v) outside

def rawHeightFiber (loc : (Σ c, α c) → ι) (A q : ∀ c, α c → ℤ)
    (outside : ExcludedExponents (cellSiteMask α loc)) : Set (ι → ℕ) :=
  {x | rawCellProtocol α loc A x = ((fun c => valueMultiset (q c)), outside)}

theorem positionInsert_mem_rawHeightFiber
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (A q : ∀ c, α c → ℤ) (outside : ExcludedExponents (cellSiteMask α loc))
    (v : ValidCellState α A q) :
    positionInsert α loc hloc A outside v.val ∈ rawHeightFiber α loc A q outside := by
  apply Prod.ext
  · funext c
    change valueMultiset (fun u =>
      (insertCellCounts α loc hloc (positionCounts α A v.val) outside (loc ⟨c, u⟩) : ℤ) -
        A c u) = _
    simp only [insertCellCounts_selected, positionCounts, Int.toNat_of_nonneg (v.property c _),
      add_sub_cancel_left]
    exact (mem_orbitAssignments_iff_multiset (q c) (v.val c).val).mp (v.val c).property
  · exact insertCellCounts_outside α loc hloc _ outside

def positionFromRaw (loc : (Σ c, α c) → ι) (A q : ∀ c, α c → ℤ)
    (outside : ExcludedExponents (cellSiteMask α loc))
    (x : ↥(rawHeightFiber α loc A q outside)) : ValidCellState α A q :=
  ⟨fun c => ⟨fun u => (x.val (loc ⟨c, u⟩) : ℤ) - A c u, by
    apply (mem_orbitAssignments_iff_multiset (q c) _).mpr
    exact congrFun (congrArg Prod.fst x.property) c⟩, by
    intro c u
    dsimp only
    omega⟩

def rawHeightEquiv (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (A q : ∀ c, α c → ℤ) (outside : ExcludedExponents (cellSiteMask α loc)) :
    ValidCellState α A q ≃ ↥(rawHeightFiber α loc A q outside) where
  toFun v := ⟨positionInsert α loc hloc A outside v.val,
    positionInsert_mem_rawHeightFiber α loc hloc A q outside v⟩
  invFun := positionFromRaw α loc A q outside
  left_inv v := by
    apply Subtype.ext
    funext c
    apply Subtype.ext
    funext u
    change (insertCellCounts α loc hloc (positionCounts α A v.val) outside
      (loc ⟨c, u⟩) : ℤ) - A c u = (v.val c).val u
    rw [insertCellCounts_selected]
    change ((A c u + (v.val c).val u).toNat : ℤ) - A c u = (v.val c).val u
    rw [Int.toNat_of_nonneg (v.property c u)]
    ring
  right_inv x := by
    apply Subtype.ext
    have hcounts : positionCounts α A (positionFromRaw α loc A q outside x).val =
        cellCounts α loc x.val := by
      funext c u
      change (A c u + ((x.val (loc ⟨c, u⟩) : ℤ) - A c u)).toNat = x.val (loc ⟨c, u⟩)
      rw [← add_sub_assoc, add_sub_cancel_left]
      simp
    change insertCellCounts α loc hloc
      (positionCounts α A (positionFromRaw α loc A q outside x).val) outside = x.val
    rw [hcounts]
    have hout : outsideCounts α loc x.val = outside := congrArg Prod.snd x.property
    exact (congrArg (fun y => insertCellCounts α loc hloc (cellCounts α loc x.val) y)
      hout.symm).trans (insertCellCounts_restrict α loc hloc x.val)

def positionPoissonWeight (μ : ℝ) (A : ∀ c, α c → ℤ) {q : ∀ c, α c → ℤ}
    (v : CellPositionState α q) : ℝ :=
  ∏ c, ∏ u, integerPoissonWeight μ (A c u + (v c).val u)

def rawCellAssignmentProduct (μ : ℝ) (A q : ∀ c, α c → ℤ)
    (σ : ∀ c, Equiv.Perm (α c)) : ℝ :=
  ∏ c, assignmentWeight (fun u r => integerPoissonWeight μ (A c u + q c r)) (σ c)

def rawCellInsert (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (A q : ∀ c, α c → ℤ) (outside : ExcludedExponents (cellSiteMask α loc))
    (σ : ∀ c, Equiv.Perm (α c)) : ι → ℕ :=
  positionInsert α loc hloc A outside (cellPositionProjection α q σ)

theorem positionPoissonWeight_projection (μ : ℝ) (A q : ∀ c, α c → ℤ)
    (σ : ∀ c, Equiv.Perm (α c)) :
    positionPoissonWeight α μ A (cellPositionProjection α q σ) =
      rawCellAssignmentProduct α μ A q σ := rfl

theorem rawCellAssignmentProduct_nonneg {μ : ℝ} (hμ : 0 < μ)
    (A q : ∀ c, α c → ℤ) (σ : ∀ c, Equiv.Perm (α c)) :
    0 ≤ rawCellAssignmentProduct α μ A q σ :=
  prod_nonneg (fun c hc => assignmentWeight_nonneg _
    (fun u r => integerPoissonWeight_nonneg hμ _) (σ c))

theorem rawCellInsert_selected (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (A q : ∀ c, α c → ℤ) (outside : ExcludedExponents (cellSiteMask α loc))
    (σ : ∀ c, Equiv.Perm (α c)) (c : κ) (u : α c) :
    rawCellInsert α loc hloc A q outside σ (loc ⟨c, u⟩) =
      (A c u + q c ((σ c).symm u)).toNat := by
  rw [rawCellInsert, positionInsert, insertCellCounts_selected]
  rfl

/-- Among admissible assignments, every actual raw-source array has the
same exact multiplicity of equal-height labels. Inadmissible assignments
are retained in the complete model with weight zero. -/
theorem rawCellInsert_fiber_card
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (A q : ∀ c, α c → ℤ) (outside : ExcludedExponents (cellSiteMask α loc))
    (x : ↥(rawHeightFiber α loc A q outside)) :
    (univ.filter (fun σ => validCellPosition α A (cellPositionProjection α q σ) ∧
      rawCellInsert α loc hloc A q outside σ = x.val)).card =
        ∏ c, tokenMultiplicity (q c) := by
  have he : univ.filter (fun σ => validCellPosition α A (cellPositionProjection α q σ) ∧
      rawCellInsert α loc hloc A q outside σ = x.val) =
      univ.filter (fun σ => cellPositionProjection α q σ =
        (positionFromRaw α loc A q outside x).val) := by
    apply filter_congr
    intro σ hσ
    constructor
    · rintro ⟨hv, hx⟩
      have hh : (rawHeightEquiv α loc hloc A q outside)
          ⟨cellPositionProjection α q σ, hv⟩ = x := Subtype.ext hx
      exact congrArg Subtype.val ((rawHeightEquiv α loc hloc A q outside).eq_symm_apply.mpr hh)
    · intro h
      refine ⟨?_, ?_⟩
      · rw [h]
        exact (positionFromRaw α loc A q outside x).property
      · have hh := congrArg Subtype.val ((rawHeightEquiv α loc hloc A q outside).apply_symm_apply x)
        change positionInsert α loc hloc A outside (positionFromRaw α loc A q outside x).val =
          x.val at hh
        simpa only [rawCellInsert, h] using hh
  rw [he]
  exact cellPositionProjection_fiber_card α q _

theorem positionPoissonWeight_zero_of_invalid (μ : ℝ) (A : ∀ c, α c → ℤ)
    {q : ∀ c, α c → ℤ} (v : CellPositionState α q)
    (hv : ¬validCellPosition α A v) : positionPoissonWeight α μ A v = 0 := by
  obtain ⟨c, hc⟩ := not_forall.mp hv
  obtain ⟨u, hu⟩ := not_forall.mp hc
  exact prod_eq_zero (mem_univ c) (prod_eq_zero (mem_univ u) (if_neg hu))

theorem rawCellAssignmentProduct_ne_zero_valid (μ : ℝ) (A q : ∀ c, α c → ℤ)
    (σ : ∀ c, Equiv.Perm (α c)) (hweight : rawCellAssignmentProduct α μ A q σ ≠ 0) :
    validCellPosition α A (cellPositionProjection α q σ) := by
  by_contra h
  apply hweight
  rw [← positionPoissonWeight_projection]
  exact positionPoissonWeight_zero_of_invalid α μ A _ h

/-- The integer/natural conversion is asserted only on the true weight
support. It is intentionally not asserted for impossible negative moves. -/
theorem rawCellInsert_cast_of_weight_ne_zero (μ : ℝ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (A q : ∀ c, α c → ℤ) (outside : ExcludedExponents (cellSiteMask α loc))
    (σ : ∀ c, Equiv.Perm (α c)) (hweight : rawCellAssignmentProduct α μ A q σ ≠ 0)
    (c : κ) (u : α c) :
    (rawCellInsert α loc hloc A q outside σ (loc ⟨c, u⟩) : ℤ) =
      A c u + q c ((σ c).symm u) := by
  rw [rawCellInsert_selected]
  exact Int.toNat_of_nonneg ((rawCellAssignmentProduct_ne_zero_valid α μ A q σ hweight) c u)

theorem poissonWeight_insertPosition (μ : ℝ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (A q : ∀ c, α c → ℤ) (outside : ExcludedExponents (cellSiteMask α loc))
    (v : ValidCellState α A q) :
    poissonProductWeight (fun _ : ι => μ) (positionInsert α loc hloc A outside v.val) =
      outsidePoissonWeight α μ loc outside * positionPoissonWeight α μ A v.val := by
  rw [poisson_mask_weight_factor _ (cellSiteMask α loc)]
  have hout : (fun i : {i : ι // i ∉ cellSiteMask α loc} =>
      positionInsert α loc hloc A outside v.val i) = outside :=
    insertCellCounts_outside α loc hloc _ outside
  rw [hout, mul_comm]
  congr 1
  unfold poissonProductWeight finiteProductWeight positionPoissonWeight
  rw [← Fintype.prod_sigma (fun x : Σ c, α c =>
    integerPoissonWeight μ (A x.1 x.2 + (v.val x.1).val x.2))]
  symm
  apply Fintype.prod_equiv (cellSiteEquiv α loc hloc)
  intro x
  rcases x with ⟨c, u⟩
  rw [integerPoissonWeight_of_nonneg (v.property c u)]
  congr 1
  exact (insertCellCounts_selected α loc hloc (positionCounts α A v.val) outside c u).symm

private theorem sum_validCellState (A q : ∀ c, α c → ℤ) (f : CellPositionState α q → ℝ)
    (hf : ∀ v, ¬validCellPosition α A v → f v = 0) :
    (∑ v : ValidCellState α A q, f v.val) = ∑ v : CellPositionState α q, f v := by
  rw [← Finset.sum_subtype (univ.filter (validCellPosition α A)) (by simp) f, sum_filter]
  apply sum_congr rfl
  intro v hv
  by_cases h : validCellPosition α A v
  · simp only [if_pos h]
  · rw [if_neg h, hf v h]

def rawFiberFactor (μ : ℝ) (loc : (Σ c, α c) → ι) (q : ∀ c, α c → ℤ)
    (outside : ExcludedExponents (cellSiteMask α loc)) : ℝ :=
  outsidePoissonWeight α μ loc outside / ((∏ c, tokenMultiplicity (q c) : ℕ) : ℝ)

theorem rawFiberFactor_pos {μ : ℝ} (hμ : 0 < μ)
    (loc : (Σ c, α c) → ι) (q : ∀ c, α c → ℤ)
    (outside : ExcludedExponents (cellSiteMask α loc)) :
    0 < rawFiberFactor α μ loc q outside :=
  div_pos (outsidePoissonWeight_pos α hμ loc outside)
    (by exact_mod_cast cellPositionMultiplicity_pos α q)

theorem rawHeightFiber_mass (μ : ℝ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (A q : ∀ c, α c → ℤ) (outside : ExcludedExponents (cellSiteMask α loc)) :
    weightedEventMass (poissonProductWeight (fun _ : ι => μ))
      (rawHeightFiber α loc A q outside) =
      rawFiberFactor α μ loc q outside *
        ∑ σ : ∀ c, Equiv.Perm (α c), rawCellAssignmentProduct α μ A q σ := by
  rw [weightedEventMass_subtype, ← (rawHeightEquiv α loc hloc A q outside).tsum_eq,
    tsum_fintype]
  change (∑ v : ValidCellState α A q,
    poissonProductWeight (fun _ : ι => μ) (positionInsert α loc hloc A outside v.val)) = _
  simp_rw [poissonWeight_insertPosition α μ loc hloc A q outside]
  rw [← mul_sum, sum_validCellState α A q _
    (positionPoissonWeight_zero_of_invalid α μ A)]
  have hc := sum_constant_fiber (cellPositionProjection α q) (∏ c, tokenMultiplicity (q c))
    (fun v => by
      refine Eq.trans ?_ (cellPositionProjection_fiber_card α q v)
      congr 1
      ext σ
      simp only [mem_filter, mem_univ, true_and]) (positionPoissonWeight α μ A)
  simp only [positionPoissonWeight_projection] at hc
  rw [hc, rawFiberFactor]
  have hm : ((∏ c, tokenMultiplicity (q c) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (cellPositionMultiplicity_pos α q).ne'
  field_simp

variable {γ : Type*} [DecidableEq γ]

theorem rawHeightFiber_joint_mass (μ : ℝ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (A q : ∀ c, α c → ℤ) (outside : ExcludedExponents (cellSiteMask α loc))
    (code : (ι → ℕ) → γ) (target : γ) :
    weightedEventMass (poissonProductWeight (fun _ : ι => μ))
      {x | x ∈ rawHeightFiber α loc A q outside ∧ code x = target} =
      rawFiberFactor α μ loc q outside *
        ∑ σ ∈ univ.filter (fun σ => code (rawCellInsert α loc hloc A q outside σ) = target),
          rawCellAssignmentProduct α μ A q σ := by
  rw [weightedEventMass_subtype_event, ← (rawHeightEquiv α loc hloc A q outside).tsum_eq,
    tsum_fintype]
  let f : CellPositionState α q → ℝ := fun v =>
    if code (positionInsert α loc hloc A outside v) = target then
      positionPoissonWeight α μ A v else 0
  have hsum : (∑ v : ValidCellState α A q,
      if code ((rawHeightEquiv α loc hloc A q outside) v).val = target then
        poissonProductWeight (fun _ : ι => μ) ((rawHeightEquiv α loc hloc A q outside) v).val else 0) =
      outsidePoissonWeight α μ loc outside * ∑ v : ValidCellState α A q, f v.val := by
    rw [mul_sum]
    apply sum_congr rfl
    intro v hv
    change (if code (positionInsert α loc hloc A outside v.val) = target then
      poissonProductWeight (fun _ : ι => μ) (positionInsert α loc hloc A outside v.val) else 0) = _
    rw [poissonWeight_insertPosition α μ loc hloc A q outside]
    dsimp only [f]
    split_ifs <;> simp
  rw [hsum, sum_validCellState α A q f (by
    intro v hv
    dsimp only [f]
    rw [positionPoissonWeight_zero_of_invalid α μ A v hv]
    split_ifs <;> rfl)]
  have hc := sum_constant_fiber (cellPositionProjection α q) (∏ c, tokenMultiplicity (q c))
    (fun v => by
      refine Eq.trans ?_ (cellPositionProjection_fiber_card α q v)
      congr 1
      ext σ
      simp only [mem_filter, mem_univ, true_and]) f
  have ht : (∑ σ ∈ univ.filter (fun σ => code (rawCellInsert α loc hloc A q outside σ) = target),
      rawCellAssignmentProduct α μ A q σ) = ∑ σ : ∀ c, Equiv.Perm (α c),
        f (cellPositionProjection α q σ) := by
    rw [sum_filter]
    rfl
  rw [ht, hc, rawFiberFactor]
  have hm : ((∏ c, tokenMultiplicity (q c) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (cellPositionMultiplicity_pos α q).ne'
  field_simp

/-- This mass ratio is exact also when the recorded fiber has mass zero.
On a positive fiber it is precisely the ordinary conditional probability. -/
theorem rawHeightFiber_conditional_law {μ : ℝ} (hμ : 0 < μ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (A q : ∀ c, α c → ℤ) (outside : ExcludedExponents (cellSiteMask α loc))
    (code : (ι → ℕ) → γ) (target : γ) :
    weightedEventMass (poissonProductWeight (fun _ : ι => μ))
        {x | x ∈ rawHeightFiber α loc A q outside ∧ code x = target} /
      weightedEventMass (poissonProductWeight (fun _ : ι => μ))
        (rawHeightFiber α loc A q outside) =
      (∑ σ ∈ univ.filter (fun σ => code (rawCellInsert α loc hloc A q outside σ) = target),
        rawCellAssignmentProduct α μ A q σ) /
        (∑ σ : ∀ c, Equiv.Perm (α c), rawCellAssignmentProduct α μ A q σ) := by
  rw [rawHeightFiber_joint_mass α μ loc hloc A q outside code target,
    rawHeightFiber_mass α μ loc hloc A q outside]
  exact mul_div_mul_left _ _ (rawFiberFactor_pos α hμ loc q outside).ne'

theorem rawHeightFiber_mass_pos_iff {μ : ℝ} (hμ : 0 < μ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (A q : ∀ c, α c → ℤ) (outside : ExcludedExponents (cellSiteMask α loc)) :
    0 < weightedEventMass (poissonProductWeight (fun _ : ι => μ))
      (rawHeightFiber α loc A q outside) ↔
      0 < ∑ σ : ∀ c, Equiv.Perm (α c), rawCellAssignmentProduct α μ A q σ := by
  rw [rawHeightFiber_mass α μ loc hloc A q outside]
  exact mul_pos_iff_of_pos_left (rawFiberFactor_pos α hμ loc q outside)

/-- A finite product-permutation atom bound on every positive raw fiber
becomes the actual unnormalized full-source atom bound. Zero fibers are
handled from the proved nonnegative weights, without an extra assumption. -/
theorem rawHeightFiber_joint_le_of_probability {μ : ℝ} (hμ : 0 < μ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (A q : ∀ c, α c → ℤ) (outside : ExcludedExponents (cellSiteMask α loc))
    (code : (ι → ℕ) → γ) (target : γ) (cap : ℝ)
    (hfinite : 0 < ∑ σ : ∀ c, Equiv.Perm (α c), rawCellAssignmentProduct α μ A q σ →
      (∑ σ ∈ univ.filter (fun σ => code (rawCellInsert α loc hloc A q outside σ) = target),
        rawCellAssignmentProduct α μ A q σ) /
        (∑ σ : ∀ c, Equiv.Perm (α c), rawCellAssignmentProduct α μ A q σ) ≤ cap) :
    weightedEventMass (poissonProductWeight (fun _ : ι => μ))
      {x | x ∈ rawHeightFiber α loc A q outside ∧ code x = target} ≤
      weightedEventMass (poissonProductWeight (fun _ : ι => μ))
        (rawHeightFiber α loc A q outside) * cap := by
  rw [rawHeightFiber_joint_mass α μ loc hloc A q outside code target,
    rawHeightFiber_mass α μ loc hloc A q outside]
  by_cases ht : 0 < ∑ σ : ∀ c, Equiv.Perm (α c), rawCellAssignmentProduct α μ A q σ
  · have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mp (hfinite ht))
      (rawFiberFactor_pos α hμ loc q outside).le
    exact h.trans_eq (by ring)
  · have ht₀ : (∑ σ : ∀ c, Equiv.Perm (α c), rawCellAssignmentProduct α μ A q σ) = 0 :=
      le_antisymm (le_of_not_gt ht)
        (sum_nonneg (fun σ hσ => rawCellAssignmentProduct_nonneg α hμ A q σ))
    have hn₀ : (∑ σ ∈ univ.filter (fun σ => code (rawCellInsert α loc hloc A q outside σ) = target),
        rawCellAssignmentProduct α μ A q σ) = 0 := by
      apply le_antisymm
      · apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun σ hσ hnot => rawCellAssignmentProduct_nonneg α hμ A q σ))
        exact ht₀.le
      · exact sum_nonneg (fun σ hσ => rawCellAssignmentProduct_nonneg α hμ A q σ)
    rw [ht₀, hn₀]
    simp

theorem weighted_code_sum_eq_on_support {Ω : Type*} [Fintype Ω]
    (weight : Ω → ℝ) (actual tower : Ω → γ)
    (hcode : ∀ σ, weight σ ≠ 0 → actual σ = tower σ) (target : γ) :
    (∑ σ ∈ univ.filter (fun σ => actual σ = target), weight σ) =
      ∑ σ ∈ univ.filter (fun σ => tower σ = target), weight σ := by
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro σ hσ
  by_cases hw : weight σ = 0
  · simp only [hw, ite_self]
  · rw [hcode σ hw]

/-- The concrete tower may be identified with the actual inserted-source
observable only where the product weight is nonzero. This is sufficient
for the full Poisson atom, including all zero-weight negative moves. -/
theorem rawHeightFiber_joint_le_of_supported_probability {μ : ℝ} (hμ : 0 < μ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (A q : ∀ c, α c → ℤ) (outside : ExcludedExponents (cellSiteMask α loc))
    (code : (ι → ℕ) → γ) (towerCode : (∀ c, Equiv.Perm (α c)) → γ)
    (hcode : ∀ σ, rawCellAssignmentProduct α μ A q σ ≠ 0 →
      code (rawCellInsert α loc hloc A q outside σ) = towerCode σ)
    (target : γ) (cap : ℝ)
    (hfinite : 0 < ∑ σ : ∀ c, Equiv.Perm (α c), rawCellAssignmentProduct α μ A q σ →
      (∑ σ ∈ univ.filter (fun σ => towerCode σ = target),
        rawCellAssignmentProduct α μ A q σ) /
        (∑ σ : ∀ c, Equiv.Perm (α c), rawCellAssignmentProduct α μ A q σ) ≤ cap) :
    weightedEventMass (poissonProductWeight (fun _ : ι => μ))
      {x | x ∈ rawHeightFiber α loc A q outside ∧ code x = target} ≤
      weightedEventMass (poissonProductWeight (fun _ : ι => μ))
        (rawHeightFiber α loc A q outside) * cap := by
  apply rawHeightFiber_joint_le_of_probability α hμ loc hloc A q outside code target cap
  intro ht
  rw [weighted_code_sum_eq_on_support (rawCellAssignmentProduct α μ A q)
    (fun σ => code (rawCellInsert α loc hloc A q outside σ)) towerCode hcode target]
  exact hfinite ht

/-- Literal paper offset convention, with arbitrary original card heights.
The restricted free-card geometry belongs to the later swap step only. -/
theorem rawPaperProtocol_conditional_law {μ : ℝ} (hμ : 0 < μ)
    (angle : ℝ) (vbar : κ → ℤ) (j q : ∀ c, α c → ℤ)
    (loc : (Σ c, α c) → ι) (hloc : Function.Injective loc)
    (outside : ExcludedExponents (cellSiteMask α loc)) (code : (ι → ℕ) → γ) (target : γ) :
    let A := fun c u => siteOffset angle (vbar c) (j c u)
    let raw := rawCellProtocol α loc A
    let record := ((fun c => valueMultiset (q c)), outside)
    weightedEventMass (poissonProductWeight (fun _ : ι => μ))
        {x | raw x = record ∧ code x = target} /
      weightedEventMass (poissonProductWeight (fun _ : ι => μ)) {x | raw x = record} =
      (∑ σ ∈ univ.filter (fun σ => code (rawCellInsert α loc hloc A q outside σ) = target),
        ∏ c, assignmentWeight (paperCardWeight μ angle (vbar c) (j c) (q c)) (σ c)) /
        (∑ σ : ∀ c, Equiv.Perm (α c),
          ∏ c, assignmentWeight (paperCardWeight μ angle (vbar c) (j c) (q c)) (σ c)) :=
  rawHeightFiber_conditional_law α hμ loc hloc
    (fun c u => siteOffset angle (vbar c) (j c u)) q outside code target

#print axioms rawHeightEquiv
#print axioms positionPoissonWeight_zero_of_invalid
#print axioms rawHeightFiber_mass
#print axioms rawHeightFiber_joint_mass
#print axioms rawHeightFiber_conditional_law
#print axioms rawHeightFiber_mass_pos_iff
#print axioms rawCellInsert_fiber_card
#print axioms rawHeightFiber_joint_le_of_probability
#print axioms rawPaperProtocol_conditional_law
#print axioms rawCellInsert_cast_of_weight_ne_zero
#print axioms rawHeightFiber_joint_le_of_supported_probability

end
end LambertDigits.Resonance.Geometry.Converse
