import LambertDigits.Additive.ColoredPhaseFieldLaw
import LambertDigits.Additive.ColoredSourceMeans

/-! # Exact arithmetic phase lists and restoration of deleted reads

The lists use the original arithmetic source, not a resampled source.  This
is the phase-restricted, prime-value-free part of the restoration argument.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal targets of the actual arithmetic inner sources in one phase. -/
def arithmeticPhaseTargets (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a n g : ℕ) (b : Fin g) (read : ℕ → Prop) (t : ℕ) :
    Finset (ℕ × ℕ) :=
  if read t then
    ((shiftIncidences ds L a t).image fun dj =>
      (dj.1, dj.2 + w (coverIndex dj.1 n + dj.2))).filter
        (fun dx => dx ∈ phaseCells ds x₀ ell a g b)
  else ∅

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every actual arithmetic target belongs to its original target phase. -/
theorem arithmeticPhaseTargetsSubset (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a n g : ℕ) (b : Fin g) (read : ℕ → Prop) (t : ℕ) :
    arithmeticPhaseTargets w ds x₀ ell L a n g b read t ⊆ phaseCells ds x₀ ell a g b := by
  unfold arithmeticPhaseTargets
  split_ifs
  · intro dx hdx
    exact (mem_filter.mp hdx).2
  · exact empty_subset _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The arithmetic target count is bounded by the actual source incidences. -/
theorem arithmeticPhaseTargetsCardLe (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a n g : ℕ) (b : Fin g) (read : ℕ → Prop) (t : ℕ) :
    (arithmeticPhaseTargets w ds x₀ ell L a n g b read t).card ≤
      (shiftIncidences ds L a t).card := by
  unfold arithmeticPhaseTargets
  split_ifs
  · exact (card_filter_le _ _).trans card_image_le
  · simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Membership in the true arithmetic target list is exactly an inner landing. -/
theorem memArithmeticPhaseTargets (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a n g : ℕ) (b : Fin g) (read : ℕ → Prop) (t d x : ℕ) :
    (d,x) ∈ arithmeticPhaseTargets w ds x₀ ell L a n g b read t ↔
      read t ∧ (d,x) ∈ phaseCells ds x₀ ell a g b ∧
        ∃ j ∈ Icc 1 L, sourceShift d a j = t ∧
          j + w (coverIndex d n + j) = x := by
  by_cases hr : read t
  · simp only [arithmeticPhaseTargets, if_pos hr, mem_filter, mem_image,
      shiftIncidences, incidences, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨d',j⟩, ⟨⟨hd,hj⟩,ht⟩,he⟩,hc⟩
      have hdd : d' = d := congrArg Prod.fst he
      subst d'
      exact ⟨hr,hc,j,hj,ht,congrArg Prod.snd he⟩
    · rintro ⟨_,hc,j,hj,ht,hland⟩
      have hd := ((memPhaseCells ds x₀ ell a g b d x).mp hc).1
      refine ⟨⟨(d,j),⟨⟨hd,hj⟩,ht⟩,?_⟩,hc⟩
      exact Prod.ext rfl hland
  · simp [arithmeticPhaseTargets,hr]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Encoding a phase sublist preserves literal membership in the decoded cell. -/
theorem memEncodePhaseCells (ds : Finset ℕ) (x₀ ell : ℕ) {g : ℕ}
    (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀) (a : ℕ) (b : Fin g)
    (A : Finset (ℕ × ℕ)) (c : Fin (phaseCellCount ds x₀ ell g)) :
    c ∈ encodePhaseCells ds x₀ ell hg hx hphase a b A ↔
      ((phaseCellCode ds x₀ ell hg hx hphase a b).symm c).val ∈ A := by
  constructor
  · intro hc
    obtain ⟨v,hv,hvc⟩ := mem_map.mp hc
    have he : v = (phaseCellCode ds x₀ ell hg hx hphase a b).symm c :=
      (phaseCellCode ds x₀ ell hg hx hphase a b).eq_symm_apply.mpr hvc
    subst v
    simpa only [mem_subtype] using hv
  · intro hc
    exact mem_map.mpr ⟨(phaseCellCode ds x₀ ell hg hx hphase a b).symm c,
      by simpa only [mem_subtype] using hc,
      (phaseCellCode ds x₀ ell hg hx hphase a b).apply_symm_apply c⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The encoded actual arithmetic phase path retains the original source n. -/
def arithmeticPhasePath (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell)
    (hphase : g ∣ ell-x₀) (a n : ℕ) (b : Fin g) (read : ℕ → Prop)
    (i : Fin T.card) : Finset (Fin (phaseCellCount ds x₀ ell g)) :=
  encodePhaseCells ds x₀ ell hg hx hphase a b
    (arithmeticPhaseTargets w ds x₀ ell L a n g b read (coloredOffsetEquiv T i).val)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
An unread arithmetic offset has exactly the empty list. -/
theorem arithmeticPhasePathEqIte (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell)
    (hphase : g ∣ ell-x₀) (a n : ℕ) (b : Fin g) (read : ℕ → Prop)
    (i : Fin T.card) :
    arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b read i =
      if read (coloredOffsetEquiv T i).val then
        arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b (fun _ => True) i else ∅ := by
  by_cases hr : read (coloredOffsetEquiv T i).val
  · simp only [arithmeticPhasePath,arithmeticPhaseTargets,hr,ite_true]
  · simp only [arithmeticPhasePath,arithmeticPhaseTargets,hr,ite_false,
      encodePhaseCellsEmpty]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Restoring every unread incidence costs at most its literal finite count. -/
theorem arithmeticPhaseVoidDeletion (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell)
    (hphase : g ∣ ell-x₀) (a n : ℕ) (b : Fin g) (read : ℕ → Prop) :
    (emptyCells (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b read)).card ≤
      (emptyCells (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b (fun _ => True))).card +
      ∑ i : Fin T.card, if read (coloredOffsetEquiv T i).val then 0 else
        (shiftIncidences ds L a (coloredOffsetEquiv T i).val).card := by
  apply (empty_loss_le_lists_differences _ _).trans
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i hi
  rw [arithmeticPhasePathEqIte w ds T x₀ ell L hg hx hphase a n b read i]
  split_ifs with hr
  · simp
  · rw [sdiff_empty]
    unfold arithmeticPhasePath
    rw [encodePhaseCellsCard _ _ _ _ _ _ _ _ _ (arithmeticPhaseTargetsSubset _ _ _ _ _ _ _ _ _ _ _)]
    exact arithmeticPhaseTargetsCardLe _ _ _ _ _ _ _ _ _ _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Inner arithmetic emptiness refers to the actual additive shift at each source. -/
def arithmeticInnerVoid (w : ℕ → ℕ) (m L x : ℕ) : Prop :=
  ∀ j ∈ Icc 1 L, j + w (m+j) ≠ x

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The full arithmetic path is empty at exactly the cells with no inner source. -/
theorem fullArithmeticPhaseVoidIff (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell)
    (hphase : g ∣ ell-x₀) (a n : ℕ) (b : Fin g)
    (hcover : ∀ d ∈ ds, ∀ j ∈ Icc 1 L, sourceShift d a j ∈ T)
    (c : Fin (phaseCellCount ds x₀ ell g)) :
    c ∈ emptyCells (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b (fun _ => True)) ↔
      arithmeticInnerVoid w
        (coverIndex ((phaseCellCode ds x₀ ell hg hx hphase a b).symm c).val.1 n) L
        ((phaseCellCode ds x₀ ell hg hx hphase a b).symm c).val.2 := by
  let v := (phaseCellCode ds x₀ ell hg hx hphase a b).symm c
  have hv := (memPhaseCells ds x₀ ell a g b v.val.1 v.val.2).mp v.property
  rw [mem_empty_cells]
  constructor
  · intro he j hj hjland
    let t : Offset T := ⟨sourceShift v.val.1 a j,hcover v.val.1 hv.1 j hj⟩
    let i := (coloredOffsetEquiv T).symm t
    apply he i
    apply (memEncodePhaseCells ds x₀ ell hg hx hphase a b _ c).mpr
    apply (memArithmeticPhaseTargets w ds x₀ ell L a n g b _ _ _ _).mpr
    refine ⟨trivial,v.property,j,hj,?_,hjland⟩
    exact congrArg Subtype.val ((coloredOffsetEquiv T).apply_symm_apply t).symm
  · intro he i hi
    have hvraw := (memEncodePhaseCells ds x₀ ell hg hx hphase a b _ c).mp hi
    obtain ⟨_,_,j,hj,_,hjland⟩ :=
      (memArithmeticPhaseTargets w ds x₀ ell L a n g b _ _ _ _).mp hvraw
    exact he j hj hjland

end LambertDigits.Additive
