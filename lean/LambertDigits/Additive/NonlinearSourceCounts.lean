import LambertDigits.Additive.NonlinearFieldLaw
import LambertDigits.Additive.ColoredPhaseHitCounts

/-! # Exact source multiplicities in the original nonlinear target cells -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), literal
source-list membership is exactly one original ceiling-indexed landing. -/
theorem memNonlinearSourceTargets (w : ℕ → ℕ) (ds : Finset ℕ)
    (hpos : ∀ d∈ds,0<d) (x₀ ell L a n : ℕ) (read : ℕ → Prop) (t d x : ℕ) :
    (d,x)∈nonlinearSourceTargets w ds x₀ ell L a n read t ↔
      read t ∧ d∈ds ∧ x₀<x ∧ x≤ell ∧
        ∃j,1≤j ∧ j≤L ∧ sourceShift d a j=t ∧ j+w (coverIndex d n+j)=x := by
  unfold nonlinearSourceTargets
  rw [mem_raw_target_list_iff]
  simp only [Nat.add_zero]
  constructor
  · rintro ⟨hr,hd,hx0,hxell,j,hj,hjL,ht,hx⟩
    refine ⟨hr,hd,hx0,hxell,j,hj,hjL,ht,?_⟩
    simpa only [positions_index_eq (hpos d hd) ht] using hx.symm
  · rintro ⟨hr,hd,hx0,hxell,j,hj,hjL,ht,hx⟩
    refine ⟨hr,hd,hx0,hxell,j,hj,hjL,ht,?_⟩
    simpa only [positions_index_eq (hpos d hd) ht] using hx.symm

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
arithmetic source sublist lies in its original complete target-cell set. -/
theorem nonlinearSourceTargetsSubset (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a n : ℕ) (read : ℕ → Prop) (t : ℕ) :
    nonlinearSourceTargets w ds x₀ ell L a n read t ⊆ cells ds x₀ ell :=
  raw_target_list_subset _ _ _ _ _ _ _ _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), source
sublist size never exceeds its real original incidence count. -/
theorem nonlinearSourcePathCardLe (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L a n : ℕ) (read : ℕ → Prop) (i : Fin T.card) :
    (nonlinearSourcePath w ds T x₀ ell L a n read i).card ≤
      (shiftIncidences ds L a (coloredOffsetEquiv T i).val).card := by
  unfold nonlinearSourcePath
  rw [card_encode_list (nonlinearSourceTargetsSubset w ds x₀ ell L a n read _)]
  exact (card_raw_target_list_le _ _ _ _ _ _ _ _ _).trans (by
    unfold listsMultiplicity
    split_ifs <;> omega)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
unread arithmetic source sublist is empty, with every read list unchanged. -/
theorem nonlinearSourcePathEqIte (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L a n : ℕ) (read : ℕ → Prop) (i : Fin T.card) :
    nonlinearSourcePath w ds T x₀ ell L a n read i=
      if read (coloredOffsetEquiv T i).val then
        nonlinearSourcePath w ds T x₀ ell L a n (fun _ => True) i else ∅ := by
  by_cases hr : read (coloredOffsetEquiv T i).val
  · simp only [nonlinearSourcePath,nonlinearSourceTargets,rawTargetList,hr,ite_true]
  · simp only [nonlinearSourcePath,nonlinearSourceTargets,rawTargetList,hr,ite_false]
    apply card_eq_zero.mp
    rw [card_encode_list (empty_subset _),card_empty]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every full
path hit is exactly one original inner source, counted with multiplicity. -/
theorem nonlinearFullSourceHitsEqInner (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L a n : ℕ) (hpos : ∀ d∈ds,0<d)
    (hcover : ∀d∈ds,∀j∈Icc 1 L,sourceShift d a j∈T)
    (c : Fin (ds.card*(ell-x₀))) :
    let dx := ((cellsEncoding ds x₀ ell).symm c).val
    ReadField.hits (nonlinearSourcePath w ds T x₀ ell L a n (fun _ => True)) c=
      arithmeticInnerCount w (coverIndex dx.1 n) L dx.2 := by
  let v := (cellsEncoding ds x₀ ell).symm c
  have hcell : v.val.1∈ds ∧ x₀<v.val.2 ∧ v.val.2≤ell := by
    simpa only [cells,mem_product,mem_Ioc] using v.property
  let A := (Icc 1 L).filter (fun j => j+w (coverIndex v.val.1 n+j)=v.val.2)
  have ht (j : ℕ) (hj : j∈A) : sourceShift v.val.1 a j∈T :=
    hcover v.val.1 hcell.1 j (mem_filter.mp hj).1
  change (univ.filter (fun i : Fin T.card => c∈
    nonlinearSourcePath w ds T x₀ ell L a n (fun _ => True) i)).card=A.card
  symm
  apply card_bij (fun j hj => (coloredOffsetEquiv T).symm ⟨sourceShift v.val.1 a j,ht j hj⟩)
  · intro j hj
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    apply (mem_encode_list_iff _ c).mpr
    apply (memNonlinearSourceTargets w ds hpos x₀ ell L a n _ _ _ _).mpr
    refine ⟨trivial,hcell.1,hcell.2.1,hcell.2.2,j,(mem_Icc.mp (mem_filter.mp hj).1).1,
      (mem_Icc.mp (mem_filter.mp hj).1).2,?_,(mem_filter.mp hj).2⟩
    simp [v]
  · intro j hj j' hj' he
    apply source_shift_injective (hpos v.val.1 hcell.1) a
    have he' := congrArg (fun i : Fin T.card => ((coloredOffsetEquiv T) i).val) he
    simpa only [Equiv.apply_symm_apply] using he'
  · intro i hi
    have hr := (mem_encode_list_iff _ c).mp (mem_filter.mp hi).2
    obtain ⟨_,_,_,_,j,hj,hjL,htj,hland⟩ :=
      (memNonlinearSourceTargets w ds hpos x₀ ell L a n _ _ _ _).mp hr
    refine ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,hjL⟩,hland⟩,?_⟩
    apply (coloredOffsetEquiv T).injective
    apply Subtype.ext
    simpa only [Equiv.apply_symm_apply] using htj

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), source
restoration pays each actual deleted incidence at most once. -/
theorem nonlinearSourceVoidDeletion (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L a n : ℕ) (read : ℕ → Prop) :
    emptyProportion (nonlinearSourcePath w ds T x₀ ell L a n read) ≤
      emptyProportion (nonlinearSourcePath w ds T x₀ ell L a n (fun _ => True))+
      (∑t∈T,if read t then (0 : ℝ) else (shiftIncidences ds L a t).card)/(ds.card*(ell-x₀) : ℕ) := by
  have h := empty_loss_le_lists_differences
    (nonlinearSourcePath w ds T x₀ ell L a n read)
    (nonlinearSourcePath w ds T x₀ ell L a n (fun _ => True))
  have hb : (∑i : Fin T.card,
      ((nonlinearSourcePath w ds T x₀ ell L a n (fun _ => True) i)\
        (nonlinearSourcePath w ds T x₀ ell L a n read i)).card) ≤
      ∑i : Fin T.card,if read (coloredOffsetEquiv T i).val then 0 else
        (shiftIncidences ds L a (coloredOffsetEquiv T i).val).card := by
    apply sum_le_sum
    intro i hi
    rw [nonlinearSourcePathEqIte w ds T x₀ ell L a n read i]
    split_ifs
    · simp
    · simp only [sdiff_empty]
      exact nonlinearSourcePathCardLe _ _ _ _ _ _ _ _ _ _
  have hr : ((emptyCells (nonlinearSourcePath w ds T x₀ ell L a n read)).card : ℝ) ≤
      (emptyCells (nonlinearSourcePath w ds T x₀ ell L a n (fun _ => True))).card+
      ∑i : Fin T.card,if read (coloredOffsetEquiv T i).val then (0 : ℝ) else
        (shiftIncidences ds L a (coloredOffsetEquiv T i).val).card := by
    exact_mod_cast h.trans (Nat.add_le_add_left hb _)
  have he : (∑i : Fin T.card,if read (coloredOffsetEquiv T i).val then (0 : ℝ) else
      (shiftIncidences ds L a (coloredOffsetEquiv T i).val).card)=
      ∑t∈T,if read t then (0 : ℝ) else (shiftIncidences ds L a t).card := by
    rw [←sum_coe_sort T]
    exact Fintype.sum_equiv (coloredOffsetEquiv T) _ _ (fun _ => rfl)
  rw [he] at hr
  exact (div_le_div_of_nonneg_right hr (Nat.cast_nonneg _)).trans_eq (add_div _ _ _)

end LambertDigits.Additive
