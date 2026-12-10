import LambertDigits.Additive.GroupedCells

/-! # Literal grouped target lists, with lossless finite codes -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
common exact number of original disjoint groups. -/
def groupedCellCount (F ds : Finset ℕ) (x₀ ell : ℕ) : ℕ :=
  ds.card*patternBlocks F x₀ ell

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), a
lossless code for the actual common group target type. -/
def groupedCellCode (F ds : Finset ℕ) (x₀ ell : ℕ) :
    {du // du∈groupedCells F ds x₀ ell} ≃ Fin (groupedCellCount F ds x₀ ell) :=
  (groupedCells F ds x₀ ell).equivFinOfCardEq (groupedCellsCard F ds x₀ ell)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
finite code of any genuine sublist of group cells. -/
def encodeGroupedCells (F ds : Finset ℕ) (x₀ ell : ℕ) (A : Finset (ℕ×ℕ)) :
    Finset (Fin (groupedCellCount F ds x₀ ell)) :=
  (A.subtype fun du => du∈groupedCells F ds x₀ ell).map
    (groupedCellCode F ds x₀ ell).toEmbedding

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
group target code preserves the exact list length. -/
theorem encodeGroupedCellsCard (F ds : Finset ℕ) (x₀ ell : ℕ) (A : Finset (ℕ×ℕ))
    (hA : A⊆groupedCells F ds x₀ ell) :
    (encodeGroupedCells F ds x₀ ell A).card=A.card := by
  simp only [encodeGroupedCells,card_map,card_subtype]
  rw [filter_eq_self.mpr hA]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
group code preserves intersections without any probabilistic premise. -/
theorem encodeGroupedCellsInter (F ds : Finset ℕ) (x₀ ell : ℕ) (A B : Finset (ℕ×ℕ)) :
    encodeGroupedCells F ds x₀ ell (A∩B)=
      encodeGroupedCells F ds x₀ ell A∩encodeGroupedCells F ds x₀ ell B := by
  have h : (A∩B).subtype (fun du => du∈groupedCells F ds x₀ ell)=
      A.subtype (fun du => du∈groupedCells F ds x₀ ell)∩
        B.subtype (fun du => du∈groupedCells F ds x₀ ell) := by
    ext du
    simp
  simp only [encodeGroupedCells,h,map_inter]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), raw
group targets are the literal pattern grouping of the original additive list. -/
def groupedRawTargets (F ds : Finset ℕ) (x₀ ell L a : ℕ) (κ : ℕ → ℕ → ℕ)
    (read : ℕ → Prop) (r : Fin (patternSpan F)) (t y : ℕ) : Finset (ℕ×ℕ) :=
  groupedTargets F ds x₀ ell r (rawTargetList ds x₀ ell L a κ read t y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), every
raw group target belongs to the same genuine target set. -/
theorem groupedRawTargetsSubset (F ds : Finset ℕ) (x₀ ell L a : ℕ) (κ : ℕ → ℕ → ℕ)
    (read : ℕ → Prop) (r : Fin (patternSpan F)) (t y : ℕ) :
    groupedRawTargets F ds x₀ ell L a κ read r t y⊆groupedCells F ds x₀ ell :=
  filter_subset _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual encoded read list contains exactly the hit groups. -/
def groupedList (F ds : Finset ℕ) (x₀ ell L a : ℕ) (κ : ℕ → ℕ → ℕ)
    (read : ℕ → Prop) (r : Fin (patternSpan F)) (t y : ℕ) :
    Finset (Fin (groupedCellCount F ds x₀ ell)) :=
  encodeGroupedCells F ds x₀ ell (groupedRawTargets F ds x₀ ell L a κ read r t y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), group
coding changes none of the true hypothetical target multiplicities. -/
theorem groupedListCard (F ds : Finset ℕ) (x₀ ell L a : ℕ) (κ : ℕ → ℕ → ℕ)
    (read : ℕ → Prop) (r : Fin (patternSpan F)) (t y : ℕ) :
    (groupedList F ds x₀ ell L a κ read r t y).card=
      (groupedRawTargets F ds x₀ ell L a κ read r t y).card :=
  encodeGroupedCellsCard _ _ _ _ _ (groupedRawTargetsSubset _ _ _ _ _ _ _ _ _ _ _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), decoding
the group target code gives exact original grouped membership. -/
theorem memGroupedList {F ds : Finset ℕ} {x₀ ell L a : ℕ} {κ : ℕ → ℕ → ℕ}
    {read : ℕ → Prop} {r : Fin (patternSpan F)} {t y : ℕ}
    {c : Fin (groupedCellCount F ds x₀ ell)} :
    c∈groupedList F ds x₀ ell L a κ read r t y ↔
      ((groupedCellCode F ds x₀ ell).symm c).val∈
        groupedRawTargets F ds x₀ ell L a κ read r t y := by
  constructor
  · intro hc
    obtain ⟨v,hv,hvc⟩ := mem_map.mp hc
    have he : v=(groupedCellCode F ds x₀ ell).symm c :=
      (groupedCellCode F ds x₀ ell).injective
        (hvc.trans ((groupedCellCode F ds x₀ ell).apply_symm_apply c).symm)
    simpa only [he,mem_subtype] using hv
  · intro hc
    apply mem_map.mpr
    refine ⟨(groupedCellCode F ds x₀ ell).symm c,?_,
      (groupedCellCode F ds x₀ ell).apply_symm_apply c⟩
    simpa only [mem_subtype] using hc

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
finite alphabet contains precisely all genuine hypothetical grouped lists. -/
def groupedAlphabet (F ds : Finset ℕ) (x₀ ell L a : ℕ) (κ : ℕ → ℕ → ℕ)
    (read : ℕ → Prop) (r : Fin (patternSpan F)) (t : ℕ) :
    Finset (Finset (Fin (groupedCellCount F ds x₀ ell))) :=
  univ.filter fun z => ∃y,z=groupedList F ds x₀ ell L a κ read r t y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), every
admissible list is an actual read-value image. -/
theorem memGroupedAlphabet (F ds : Finset ℕ) (x₀ ell L a : ℕ) (κ : ℕ → ℕ → ℕ)
    (read : ℕ → Prop) (r : Fin (patternSpan F)) (t : ℕ)
    (z : Finset (Fin (groupedCellCount F ds x₀ ell))) :
    z∈groupedAlphabet F ds x₀ ell L a κ read r t ↔
      ∃y,z=groupedList F ds x₀ ell L a κ read r t y := by
  simp only [groupedAlphabet,mem_filter,mem_univ,true_and]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), every
realized grouped read value belongs to the exact finite alphabet. -/
theorem groupedListAdmissible (F ds : Finset ℕ) (x₀ ell L a : ℕ) (κ : ℕ → ℕ → ℕ)
    (read : ℕ → Prop) (r : Fin (patternSpan F)) (t y : ℕ) :
    groupedList F ds x₀ ell L a κ read r t y∈groupedAlphabet F ds x₀ ell L a κ read r t :=
  (memGroupedAlphabet _ _ _ _ _ _ _ _ _ _ _).mpr ⟨y,rfl⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), grouping
retains the original genuine per-offset read multiplicity bound. -/
theorem groupedListCardLeMultiplicity (F ds : Finset ℕ) (x₀ ell L a : ℕ)
    (κ : ℕ → ℕ → ℕ) (read : ℕ → Prop) (r : Fin (patternSpan F)) (t y : ℕ) :
    (groupedList F ds x₀ ell L a κ read r t y).card≤listsMultiplicity ds L a read t := by
  rw [groupedListCard]
  exact (groupedTargetsCardLe _ _ _ _ _ _).trans (card_raw_target_list_le _ _ _ _ _ _ _ _ _)

end LambertDigits.Additive
