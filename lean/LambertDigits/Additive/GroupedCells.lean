import LambertDigits.Additive.Model.TameKernelBudget
import LambertDigits.Additive.NonlinearFieldAtoms

/-! # The literal disjoint pattern groups and their uniform residue shift -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the fixed
period of the independent uniform grouping shift. -/
def patternSpan (F : Finset ℕ) : ℕ := F.sup id+1

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the number
of full original pattern blocks, with the exact right boundary removed. -/
def patternBlocks (F : Finset ℕ) (x₀ ell : ℕ) : ℕ :=
  (ell-x₀-F.sup id)/patternSpan F

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), all actual
groups have the same target set for every independent initial residue. -/
def groupedCells (F ds : Finset ℕ) (x₀ ell : ℕ) : Finset (ℕ×ℕ) :=
  ds×ˢrange (patternBlocks F x₀ ell)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
literal group starting position from the final manuscript. -/
def groupedStart (F : Finset ℕ) (x₀ : ℕ) (r : Fin (patternSpan F)) (u : ℕ) : ℕ :=
  x₀+1+r.val+patternSpan F*u

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), a genuine
group is hit exactly when one of its original pattern cells is hit. -/
def groupedTargets (F ds : Finset ℕ) (x₀ ell : ℕ) (r : Fin (patternSpan F))
    (A : Finset (ℕ×ℕ)) : Finset (ℕ×ℕ) :=
  (groupedCells F ds x₀ ell).filter fun du =>
    ∃f∈F,(du.1,groupedStart F x₀ r du.2+f)∈A

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
grouping modulus is positive even before nonemptiness of the pattern is used. -/
theorem patternSpanPositive (F : Finset ℕ) : 0<patternSpan F := Nat.succ_pos _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), each
literal pattern coordinate lies strictly below the grouping modulus. -/
theorem patternMemberLtSpan {F : Finset ℕ} {f : ℕ} (hf : f∈F) : f<patternSpan F :=
  Nat.lt_succ_of_le (le_sup (f := id) hf)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
number of actual groups is independent of the initial shift. -/
theorem groupedCellsCard (F ds : Finset ℕ) (x₀ ell : ℕ) :
    (groupedCells F ds x₀ ell).card=ds.card*patternBlocks F x₀ ell := by
  simp only [groupedCells,card_product,card_range]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), all
members of each retained literal group belong to the original interior. -/
theorem groupedMemberInside {F ds : Finset ℕ} {x₀ ell : ℕ}
    (r : Fin (patternSpan F)) {du : ℕ×ℕ} (hdu : du∈groupedCells F ds x₀ ell)
    {f : ℕ} (hf : f∈F) :
    (du.1,groupedStart F x₀ r du.2+f)∈cells ds x₀ ell := by
  obtain ⟨hd,hu⟩ := mem_product.mp hdu
  have hu := mem_range.mp hu
  have hprod := Nat.mul_le_mul_left (patternSpan F) (Nat.succ_le_of_lt hu)
  have hfloor := Nat.mul_div_le (ell-x₀-F.sup id) (patternSpan F)
  have hF : f≤F.sup id := le_sup (f := id) hf
  have hr := r.isLt
  have hspan := patternSpanPositive F
  have hpos : 0<patternSpan F*patternBlocks F x₀ ell := Nat.mul_pos hspan (by omega)
  have hbound : patternSpan F*patternBlocks F x₀ ell≤ell-x₀-F.sup id := by
    simpa only [patternBlocks] using hfloor
  have hpad : x₀+F.sup id≤ell := by omega
  have hprod' : patternSpan F*du.2+patternSpan F≤patternSpan F*patternBlocks F x₀ ell := by
    simpa only [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one] using hprod
  simp only [cells,mem_product,mem_Ioc]
  refine ⟨hd,?_,?_⟩
  · unfold groupedStart
    omega
  · unfold groupedStart patternSpan at *
    omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), fixing
the initial residue makes the original pattern groups pairwise disjoint. -/
theorem groupedMemberUnique {F : Finset ℕ} {x₀ : ℕ} (r : Fin (patternSpan F))
    {u v f g : ℕ} (hf : f∈F) (hg : g∈F)
    (h : groupedStart F x₀ r u+f=groupedStart F x₀ r v+g) : u=v ∧ f=g := by
  have hfM := patternMemberLtSpan hf
  have hgM := patternMemberLtSpan hg
  have hM := patternSpanPositive F
  have he : patternSpan F*u+f=patternSpan F*v+g := by
    unfold groupedStart at h
    omega
  have hfg := congrArg (fun n => n%patternSpan F) he
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hfM,Nat.mod_eq_of_lt hgM] at hfg
  have huv : patternSpan F*u=patternSpan F*v := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_left hM huv,hfg⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), decoding
an original hit recovers its unique group whenever it has a pattern label. -/
def groupOfCell (F : Finset ℕ) (x₀ : ℕ) (r : Fin (patternSpan F)) (dx : ℕ×ℕ) : ℕ×ℕ :=
  (dx.1,(dx.2-(x₀+1+r.val))/patternSpan F)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
literal original cell-to-group decoder is exact on every pattern member. -/
theorem groupOfMember {F : Finset ℕ} {x₀ : ℕ} (r : Fin (patternSpan F))
    (du : ℕ×ℕ) {f : ℕ} (hf : f∈F) :
    groupOfCell F x₀ r (du.1,groupedStart F x₀ r du.2+f)=du := by
  unfold groupOfCell
  apply Prod.ext
  · rfl
  change (groupedStart F x₀ r du.2+f-(x₀+1+r.val))/patternSpan F=du.2
  have he : groupedStart F x₀ r du.2+f-(x₀+1+r.val)=f+patternSpan F*du.2 := by
    unfold groupedStart
    omega
  rw [he,Nat.add_mul_div_left _ _ (patternSpanPositive F),
    Nat.div_eq_of_lt (patternMemberLtSpan hf),zero_add]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), grouping
does not increase the length of any hypothetical original target list. -/
theorem groupedTargetsCardLe (F ds : Finset ℕ) (x₀ ell : ℕ) (r : Fin (patternSpan F))
    (A : Finset (ℕ×ℕ)) : (groupedTargets F ds x₀ ell r A).card≤A.card := by
  apply (card_le_card (show groupedTargets F ds x₀ ell r A⊆A.image (groupOfCell F x₀ r) from ?_)).trans
    card_image_le
  intro du hdu
  obtain ⟨_,f,hf,ha⟩ := mem_filter.mp hdu
  exact mem_image.mpr ⟨(du.1,groupedStart F x₀ r du.2+f),ha,groupOfMember r du hf⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), no
group is hit by the empty original list. -/
theorem groupedTargetsEmpty (F ds : Finset ℕ) (x₀ ell : ℕ) (r : Fin (patternSpan F)) :
    groupedTargets F ds x₀ ell r ∅=∅ := by
  simp [groupedTargets]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), adjoining
the uniform residue enumerates consecutive group starts exactly. -/
def groupedStartRangeEquiv (F : Finset ℕ) (K : ℕ) :
    Fin (patternSpan F)×Fin K ≃ Fin (patternSpan F*K) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans
    (Equiv.cast (congrArg Fin (Nat.mul_comm K (patternSpan F)))))

end LambertDigits.Additive
