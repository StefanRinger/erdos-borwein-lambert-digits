import LambertDigits.Arithmetic.Model.Array

/-! # Literal reading lists for a nonlinear function of the prime count

The transformation is applied after adding the actual read value and the
class-determined small part.  It is never treated as an additive function.
The target code is the unchanged code of the whole original cell set.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
The literal landing is j+transform(y+kappa(d,t)), inside the true cells. -/
def nonlinearRawTargets (transform : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a : ℕ) (κ : ℕ → ℕ → ℕ) (read : ℕ → Prop) (t y : ℕ) :
    Finset (ℕ × ℕ) :=
  rawTargetList ds x₀ ell L a (fun d v => transform (y+κ d v)) read t 0

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
Membership records the actual source incidence and its nonlinear height. -/
theorem memNonlinearRawTargets {transform : ℕ → ℕ} {ds : Finset ℕ}
    {x₀ ell L a : ℕ} {κ : ℕ → ℕ → ℕ} {read : ℕ → Prop} {t y d x : ℕ} :
    (d,x) ∈ nonlinearRawTargets transform ds x₀ ell L a κ read t y ↔
      read t ∧ d ∈ ds ∧ x₀ < x ∧ x ≤ ell ∧
        ∃ j, 1 ≤ j ∧ j ≤ L ∧ sourceShift d a j=t ∧ x=j+transform (y+κ d t) := by
  simp only [nonlinearRawTargets,mem_raw_target_list_iff,Nat.add_zero]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
Every hypothetical nonlinear target is an original target cell. -/
theorem nonlinearRawTargetsSubset (transform : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a : ℕ) (κ : ℕ → ℕ → ℕ) (read : ℕ → Prop) (t y : ℕ) :
    nonlinearRawTargets transform ds x₀ ell L a κ read t y ⊆ cells ds x₀ ell :=
  raw_target_list_subset _ _ _ _ _ _ _ _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
A hypothetical nonlinear list uses each source incidence at most once. -/
theorem nonlinearRawTargetsCard (transform : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a : ℕ) (κ : ℕ → ℕ → ℕ) (read : ℕ → Prop) (t y : ℕ) :
    (nonlinearRawTargets transform ds x₀ ell L a κ read t y).card ≤
      listsMultiplicity ds L a read t :=
  card_raw_target_list_le _ _ _ _ _ _ _ _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
A fixed offset and read value land at most once in each original word. -/
theorem nonlinearOneTargetPerDilation {transform : ℕ → ℕ} {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) {x₀ ell L a : ℕ} {κ : ℕ → ℕ → ℕ}
    {read : ℕ → Prop} {t y d x x' : ℕ}
    (hx : (d,x) ∈ nonlinearRawTargets transform ds x₀ ell L a κ read t y)
    (hx' : (d,x') ∈ nonlinearRawTargets transform ds x₀ ell L a κ read t y) :
    x=x' := one_cell_per_word hpos hx hx'

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
One actual cell determines a single transformed read value, even when
the underlying prime counts have a nontrivial floor-power fibre. -/
theorem nonlinearTargetTransformedValue {transform : ℕ → ℕ} {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) {x₀ ell L a : ℕ} {κ : ℕ → ℕ → ℕ}
    {read : ℕ → Prop} {t y y' d x : ℕ}
    (hy : (d,x) ∈ nonlinearRawTargets transform ds x₀ ell L a κ read t y)
    (hy' : (d,x) ∈ nonlinearRawTargets transform ds x₀ ell L a κ read t y') :
    transform (y+κ d t)=transform (y'+κ d t) := by
  obtain ⟨_,hd,_,_,j,_,_,hj,hx⟩ := memNonlinearRawTargets.mp hy
  obtain ⟨_,_,_,_,j',_,_,hj',hx'⟩ := memNonlinearRawTargets.mp hy'
  have he := source_shift_injective (hpos d hd) a (hj.trans hj'.symm)
  omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
Lossless encoding of the actual nonlinear list in the common cell type. -/
def nonlinearList (transform : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a : ℕ) (κ : ℕ → ℕ → ℕ) (read : ℕ → Prop) (t y : ℕ) :
    Finset (Fin (ds.card*(ell-x₀))) :=
  encodeList ds x₀ ell (nonlinearRawTargets transform ds x₀ ell L a κ read t y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
The original target code preserves every nonlinear list cardinality. -/
theorem nonlinearListCard (transform : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a : ℕ) (κ : ℕ → ℕ → ℕ) (read : ℕ → Prop) (t y : ℕ) :
    (nonlinearList transform ds x₀ ell L a κ read t y).card =
      (nonlinearRawTargets transform ds x₀ ell L a κ read t y).card :=
  card_encode_list (nonlinearRawTargetsSubset _ _ _ _ _ _ _ _ _ _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
The finite alphabet consists exactly of actual nonlinear read-value images. -/
def nonlinearAlphabet (transform : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a : ℕ) (κ : ℕ → ℕ → ℕ) (read : ℕ → Prop) (t : ℕ) :
    Finset (Finset (Fin (ds.card*(ell-x₀)))) :=
  univ.filter (fun z => ∃ y, z=nonlinearList transform ds x₀ ell L a κ read t y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
No additional hypothetical list is introduced by the finite alphabet. -/
theorem memNonlinearAlphabet {transform : ℕ → ℕ} {ds : Finset ℕ}
    {x₀ ell L a : ℕ} {κ : ℕ → ℕ → ℕ} {read : ℕ → Prop} {t : ℕ}
    {z : Finset (Fin (ds.card*(ell-x₀)))} :
    z ∈ nonlinearAlphabet transform ds x₀ ell L a κ read t ↔
      ∃ y, z=nonlinearList transform ds x₀ ell L a κ read t y := by
  simp only [nonlinearAlphabet,mem_filter,mem_univ,true_and]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
Every actual read value produces an admissible finite nonlinear list. -/
theorem nonlinearListAdmissible (transform : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a : ℕ) (κ : ℕ → ℕ → ℕ) (read : ℕ → Prop) (t y : ℕ) :
    nonlinearList transform ds x₀ ell L a κ read t y ∈
      nonlinearAlphabet transform ds x₀ ell L a κ read t :=
  memNonlinearAlphabet.mpr ⟨y,rfl⟩

end LambertDigits.Additive
