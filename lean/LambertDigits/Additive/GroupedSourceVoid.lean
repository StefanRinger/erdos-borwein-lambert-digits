import LambertDigits.Additive.GroupedTameSources

/-! # Exact grouped inner voids and the genuine deletion count -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace LambertDigits.Additive.GroupedTame
open PaperParameter PaperArray TameModel

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), an original
group is empty exactly when every member has no genuine inner source. -/
theorem fullSourceVoidIff (F : Finset ℕ) (f : ℕ→ℕ) (C : ℕ) (Y η : ℝ)
    (a : Fin (Q Y)) (r : Fin (patternSpan F)) (n : ℕ)
    (c : Fin (cellCount F C Y η)) :
    c∈emptyCells (fullSourcePath F f C Y η a r n) ↔
      ∀v∈F,innerEmpty f
        (coverIndex ((groupedCellCode F (words Y η) (TameParameters.x0 C Y)
          (ell Y)).symm c).val.1 n) (TameParameters.LPrime C Y)
        (groupedStart F (TameParameters.x0 C Y) r
          ((groupedCellCode F (words Y η) (TameParameters.x0 C Y)
            (ell Y)).symm c).val.2+v) := by
  let du := (groupedCellCode F (words Y η) (TameParameters.x0 C Y) (ell Y)).symm c
  rw [mem_empty_cells]
  change (∀i : Fin (k C Y),c∉fullSourcePath F f C Y η a r n i) ↔
    ∀v∈F,innerEmpty f (coverIndex du.val.1 n) (TameParameters.LPrime C Y)
      (groupedStart F (TameParameters.x0 C Y) r du.val.2+v)
  constructor
  · intro h v hv j hj hland
    have hdx := groupedMemberInside r du.property hv
    have hd : du.val.1∈words Y η := (mem_product.mp hdx).1
    have hx := mem_Ioc.mp (mem_product.mp hdx).2
    let t := sourceShift du.val.1 a.val j
    have ht : t<k C Y := (source_shift_lt (dilations_pos hd)
      (dilations_le hd) (mem_Icc.mp hj).2 a.val).trans_le (Nat.le_succ _)
    let i : Fin (k C Y) := ⟨t,ht⟩
    apply h i
    apply (memEncodedGroupedCells _ c).mpr
    apply mem_filter.mpr
    refine ⟨du.property,v,hv,?_⟩
    exact mem_raw_plus_list_iff.mpr ⟨trivial,hd,hx.1,hx.2,
      j,(mem_Icc.mp hj).1,(mem_Icc.mp hj).2,rfl,hland⟩
  · intro h i hi
    have hr := (memEncodedGroupedCells _ c).mp hi
    obtain ⟨_,v,hv,hr⟩ := mem_filter.mp hr
    obtain ⟨_,_,_,_,j,hj1,hjL,_,hland⟩ := mem_raw_plus_list_iff.mp hr
    exact h v hv j (mem_Icc.mpr ⟨hj1,hjL⟩) hland

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the full
grouped arithmetic empty fraction is exactly the original inner-pattern mean. -/
theorem fullSourceVoidEqInner (F : Finset ℕ) (f : ℕ→ℕ) (C : ℕ) (Y η : ℝ)
    (a : Fin (Q Y)) (r : Fin (patternSpan F)) (n : ℕ) :
    emptyProportion (fullSourcePath F f C Y η a r n)=
      groupedInnerVoidMean f F (words Y η) (TameParameters.x0 C Y) (ell Y)
        (TameParameters.LPrime C Y) r n := by
  rw [empty_proportion_eq_sum]
  unfold groupedInnerVoidMean
  apply congrArg (fun x : ℝ=>x/(cellCount F C Y η : ℝ))
  calc
    _ = ∑c : Fin (cellCount F C Y η),if
      (∀v∈F,innerEmpty f
        (coverIndex ((groupedCellCode F (words Y η) (TameParameters.x0 C Y)
          (ell Y)).symm c).val.1 n) (TameParameters.LPrime C Y)
        (groupedStart F (TameParameters.x0 C Y) r
          ((groupedCellCode F (words Y η) (TameParameters.x0 C Y)
            (ell Y)).symm c).val.2+v)) then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro c hc
      have heq : ReadField.hits (fullSourcePath F f C Y η a r n) c=0 ↔
          c∈emptyCells (fullSourcePath F f C Y η a r n) := by
        simp only [emptyCells,mem_filter,mem_univ,true_and]
      exact if_congr (heq.trans (fullSourceVoidIff F f C Y η a r n c)) rfl rfl
    _ = _ := by
      calc
        _ = ∑du : {du // du∈groupedCells F (words Y η) (TameParameters.x0 C Y) (ell Y)},
            if (∀v∈F,innerEmpty f (coverIndex du.val.1 n) (TameParameters.LPrime C Y)
              (groupedStart F (TameParameters.x0 C Y) r du.val.2+v)) then (1 : ℝ) else 0 :=
          Fintype.sum_equiv (groupedCellCode F (words Y η)
            (TameParameters.x0 C Y) (ell Y)).symm _ _ (fun _=>rfl)
        _ = _ := Finset.sum_coe_sort
          (groupedCells F (words Y η) (TameParameters.x0 C Y) (ell Y))
          (fun du : ℕ×ℕ => if (∀v∈F,innerEmpty f (coverIndex du.1 n)
            (TameParameters.LPrime C Y)
            (groupedStart F (TameParameters.x0 C Y) r du.2+v)) then (1 : ℝ) else 0)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), bad
initial classes retain their original mass, and each actual deleted
incidence is charged only once to the original group denominator. -/
theorem sourceVoidLeFull (F : Finset ℕ) (f : ℕ→ℕ) (C : ℕ) (Y η : ℝ)
    (a : Fin (Q Y)) (r : Fin (patternSpan F)) (n : ℕ) :
    emptyProportion (sourcePath F f C Y η (goodClass C Y) a r n)≤
      emptyProportion (fullSourcePath F f C Y η a r n)+
      (if ¬goodClass C Y a then 1 else 0)+deletionSum C Y η a/cellCount F C Y η := by
  by_cases ha : goodClass C Y a
  · simp only [ha,not_true_eq_false,ite_false,add_zero]
    have hNat := sourceVoidDeletion F f C Y η (goodClass C Y) a r n
    have hreal : ((emptyCells (sourcePath F f C Y η (goodClass C Y) a r n)).card : ℝ)≤
        ((emptyCells (fullSourcePath F f C Y η a r n)).card : ℝ)+deletionSum C Y η a := by
      rw [←deletion_sum_eq_on_good_class C Y η a ha]
      exact_mod_cast hNat
    unfold emptyProportion
    rw [←add_div]
    exact div_le_div_of_nonneg_right hreal (Nat.cast_nonneg _)
  · simp only [ha,not_false_eq_true,ite_true]
    have hd : 0≤deletionSum C Y η a/(cellCount F C Y η : ℝ) :=
      div_nonneg (deletionSum_nonneg C Y η a) (Nat.cast_nonneg _)
    linarith [empty_proportion_nonneg (fullSourcePath F f C Y η a r n),
      empty_proportion_le_one (sourcePath F f C Y η (goodClass C Y) a r n)]

end LambertDigits.Additive.GroupedTame
