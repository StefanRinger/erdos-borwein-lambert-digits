import LambertDigits.Additive.GroupedTameField
import LambertDigits.Additive.GroupedPatternOutput
import LambertDigits.Additive.Model.TameCouplingMean
import LambertDigits.Additive.Model.TameDeletionCost

/-! # Genuine grouped arithmetic source lists and their exact model identity -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the existing
ordinary target code is injective on actual sublists of the original cells. -/
theorem rawCellListsEqOfCodesEq {ds : Finset ℕ} {x₀ ell : ℕ}
    {A B : Finset (ℕ×ℕ)} (hA : A⊆cells ds x₀ ell) (hB : B⊆cells ds x₀ ell)
    (h : encodeList ds x₀ ell A=encodeList ds x₀ ell B) : A=B := by
  ext dx
  by_cases hx : dx∈cells ds x₀ ell
  · let c := cellsEncoding ds x₀ ell ⟨dx,hx⟩
    have hc := congrArg (fun Z => c∈Z) h
    simpa only [mem_encode_list_iff,c,Equiv.symm_apply_apply] using (Iff.of_eq hc)
  · exact iff_of_false (fun ha => hx (hA ha)) (fun hb => hx (hB hb))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), membership
in any encoded genuine group list decodes without changing the target. -/
theorem memEncodedGroupedCells {F ds : Finset ℕ} {x₀ ell : ℕ}
    (A : Finset (ℕ×ℕ)) (c : Fin (groupedCellCount F ds x₀ ell)) :
    c∈encodeGroupedCells F ds x₀ ell A ↔
      ((groupedCellCode F ds x₀ ell).symm c).val∈A := by
  constructor
  · intro hc
    obtain ⟨v,hv,hvc⟩ := mem_map.mp hc
    have he : v=(groupedCellCode F ds x₀ ell).symm c :=
      (groupedCellCode F ds x₀ ell).eq_symm_apply.mpr hvc
    simpa only [he,mem_subtype] using hv
  · intro hc
    exact mem_map.mpr ⟨(groupedCellCode F ds x₀ ell).symm c,
      by simpa only [mem_subtype] using hc,
      (groupedCellCode F ds x₀ ell).apply_symm_apply c⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), actual
grouped source lists use the original arithmetic heights and actual read mask. -/
def groupedSourceList (F : Finset ℕ) (f : ℕ→ℕ) (ds : Finset ℕ)
    (x₀ ell L a n : ℕ) (read : ℕ→Prop) (r : Fin (patternSpan F)) (t : ℕ) :
    Finset (Fin (groupedCellCount F ds x₀ ell)) :=
  encodeGroupedCells F ds x₀ ell
    (groupedTargets F ds x₀ ell r (TameModel.rawPlusList f ds x₀ ell L a n read t))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
retained grouped source list is exactly its full list or the empty list. -/
theorem groupedSourceListEqIte (F : Finset ℕ) (f : ℕ→ℕ) (ds : Finset ℕ)
    (x₀ ell L a n : ℕ) (read : ℕ→Prop) (r : Fin (patternSpan F)) (t : ℕ) :
    groupedSourceList F f ds x₀ ell L a n read r t=
      if read t then groupedSourceList F f ds x₀ ell L a n (fun _=>True) r t else ∅ := by
  by_cases h : read t
  · simp only [groupedSourceList,TameModel.rawPlusList,h,if_true]
  · simp [groupedSourceList,TameModel.rawPlusList,h,
      groupedTargetsEmpty,encodeGroupedCells]
    ext du
    simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), grouping
cannot increase the actual per-offset incidence loss. -/
theorem groupedSourceListCardLe (F : Finset ℕ) (f : ℕ→ℕ) (ds : Finset ℕ)
    (x₀ ell L a n : ℕ) (read : ℕ→Prop) (r : Fin (patternSpan F)) (t : ℕ) :
    (groupedSourceList F f ds x₀ ell L a n read r t).card≤
      (shiftIncidences ds L a t).card := by
  unfold groupedSourceList
  rw [encodeGroupedCellsCard F ds x₀ ell _ (show
    groupedTargets F ds x₀ ell r _⊆groupedCells F ds x₀ ell from filter_subset _ _)]
  apply (groupedTargetsCardLe _ _ _ _ _ _).trans
  have h := TameModel.card_plus_list_le f ds x₀ ell L a n read t
  rwa [TameModel.plusList,card_encode_list
    (TameModel.raw_plus_list_subset _ _ _ _ _ _ _ _ _)] at h

namespace GroupedTame
open PaperParameter PaperArray TameModel

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the actual
grouped arithmetic path retains the original full sample and original read mask. -/
def sourcePath (F : Finset ℕ) (f : ℕ→ℕ) (C : ℕ) (Y η : ℝ)
    (good : Fin (Q Y)→Prop) (a : Fin (Q Y)) (r : Fin (patternSpan F))
    (n : ℕ) (i : Fin (k C Y)) : Finset (Fin (cellCount F C Y η)) :=
  groupedSourceList F f (words Y η) (TameParameters.x0 C Y) (ell Y)
    (TameParameters.LPrime C Y) a.val n (retained Y good a) r i.val

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the full
grouped source path uses every original inner source, before deletion. -/
def fullSourcePath (F : Finset ℕ) (f : ℕ→ℕ) (C : ℕ) (Y η : ℝ)
    (a : Fin (Q Y)) (r : Fin (patternSpan F)) (n : ℕ) (i : Fin (k C Y)) :
    Finset (Fin (cellCount F C Y η)) :=
  groupedSourceList F f (words Y η) (TameParameters.x0 C Y) (ell Y)
    (TameParameters.LPrime C Y) a.val n (fun _=>True) r i.val

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the genuine
model list equals the grouped arithmetic source list on precisely the original
common coupling, remainder-cap and prime-square good event. -/
theorem modelPathEqSourcePath (F : Finset ℕ) {f : ℕ→ℕ} (hf : Class f)
    (C : ℕ) (Y η : ℝ) (a : Fin (Q Y)) (r : Fin (patternSpan F))
    (K : TameParameters.ModelCoupling C Y a)
    (nz : ℕ×(TameParameters.Offset C Y→ℕ)) (hnz : K.law.mass nz≠0)
    (hdQ : ∀d∈words Y η,d∣Q Y) (hdP : ∀d∈words Y η,d≤P Y)
    (hcover : ∀d∈words Y η,∀p : ℕ,p.Prime→p≤P Y→p∣Q Y/d)
    (hPU : (P Y : ℝ)≤windowUpper Y)
    (hrest : ∀t∈TameParameters.candidates C Y,((nz.1+t).primeFactors.filter
      (fun p : ℕ=>windowUpper Y<(p : ℝ))).card≤w Y)
    (hsquare : ∀t∈TameParameters.candidates C Y,∀p : ℕ,
      p.Prime→P Y<p→¬p^2∣nz.1+t)
    (hmodel : ∀t : TameParameters.Offset C Y,meanCount Y nz.1 t.val=nz.2 t) :
    modelPath F f C Y η (goodClass C Y) a r nz=
      sourcePath F f C Y η (goodClass C Y) a r nz.1 := by
  funext i
  have h := TameModel.model_list_eq_arith_list hf C Y η a K nz hnz
    hdQ hdP hcover hPU hrest hsquare hmodel i
  have hraw := rawCellListsEqOfCodesEq (raw_target_list_subset _ _ _ _ _ _ _ _ _)
    (raw_plus_list_subset _ _ _ _ _ _ _ _ _) h
  change encodeGroupedCells _ _ _ _ (groupedTargets _ _ _ _ _ _)=
    encodeGroupedCells _ _ _ _ (groupedTargets _ _ _ _ _ _)
  rw [hraw]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), deleting
original reads costs at most their original incidence count, without a pattern factor. -/
theorem sourceVoidDeletion (F : Finset ℕ) (f : ℕ→ℕ) (C : ℕ) (Y η : ℝ)
    (good : Fin (Q Y)→Prop) (a : Fin (Q Y)) (r : Fin (patternSpan F)) (n : ℕ) :
    (emptyCells (sourcePath F f C Y η good a r n)).card≤
      (emptyCells (fullSourcePath F f C Y η a r n)).card+
      ∑i : Fin (k C Y),if retained Y good a i.val then 0
        else (shiftIncidences (words Y η) (TameParameters.LPrime C Y) a.val i.val).card := by
  apply (empty_loss_le_lists_differences _ _).trans
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i hi
  change (_ \ groupedSourceList _ _ _ _ _ _ _ _ _ _ _).card≤_
  rw [groupedSourceListEqIte]
  by_cases h : retained Y good a i.val
  · simp [h,fullSourcePath]
  · simp only [h,if_false,sdiff_empty]
    exact groupedSourceListCardLe _ _ _ _ _ _ _ _ _ _ _

end GroupedTame
end LambertDigits.Additive
