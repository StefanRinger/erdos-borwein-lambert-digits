import LambertDigits.Additive.NonlinearFieldLaw
import LambertDigits.Additive.ColoredCollisionPairBound

/-! # True nonlinear list pair bounds without an offset-cardinality loss -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical BigOperators
namespace LambertDigits.Additive
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), hitting
offsets inject into genuine positions of the same nonlinear read word. -/
theorem nonlinearHitsLeLength (transform : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L a : ℕ) (κ : ℕ → ℕ → ℕ) (read : ℕ → Prop)
    (hpos : ∀d∈ds,0<d) (y : Fin T.card → ℕ)
    (c : Fin (ds.card*(ell-x₀))) :
    ReadField.hits (fun i => nonlinearList transform ds x₀ ell L a κ read
      (coloredOffsetEquiv T i).val (y i)) c≤L := by
  let v := (cellsEncoding ds x₀ ell).symm c
  have hd : v.val.1∈ds := (mem_product.mp v.property).1
  have hs (i : Fin T.card)
      (hi : c∈nonlinearList transform ds x₀ ell L a κ read (coloredOffsetEquiv T i).val (y i)) :
      positionsIndex v.val.1 a (coloredOffsetEquiv T i).val∈Icc 1 L ∧
        sourceShift v.val.1 a (positionsIndex v.val.1 a (coloredOffsetEquiv T i).val)=
          (coloredOffsetEquiv T i).val := by
    have hraw := (mem_encode_list_iff _ c).mp hi
    obtain ⟨_,_,_,_,j,hj,hjL,ht,_⟩ := memNonlinearRawTargets.mp hraw
    rw [positions_index_eq (hpos _ hd) ht]
    exact ⟨mem_Icc.mpr ⟨hj,hjL⟩,ht⟩
  change (univ.filter (fun i : Fin T.card =>
    c∈nonlinearList transform ds x₀ ell L a κ read (coloredOffsetEquiv T i).val (y i))).card≤L
  have hbound : (univ.filter (fun i : Fin T.card =>
      c∈nonlinearList transform ds x₀ ell L a κ read (coloredOffsetEquiv T i).val (y i))).card≤(Icc 1 L).card := by
    apply card_le_card_of_injOn (fun i : Fin T.card => positionsIndex v.val.1 a (coloredOffsetEquiv T i).val)
    · intro i hi
      exact (hs i (mem_filter.mp hi).2).1
    · intro i hi j hj he
      have hi' := (hs i (mem_filter.mp hi).2).2
      have hj' := (hs j (mem_filter.mp hj).2).2
      apply (coloredOffsetEquiv T).injective
      apply Subtype.ext
      exact hi'.symm.trans ((congrArg (sourceShift v.val.1 a) he).trans hj')
  simpa using hbound

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
hypothetical nonlinear pair test costs the true read length times the actual incidence count. -/
theorem nonlinearPairStatisticLeIncidences (transform : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L a : ℕ) (κ : ℕ → ℕ → ℕ) (read : ℕ → Prop)
    (hpos : ∀d∈ds,0<d) (y : Fin T.card → ℕ) :
    pairStatistic (fun i => nonlinearList transform ds x₀ ell L a κ read
      (coloredOffsetEquiv T i).val (y i))≤(L : ℝ)*(ds.card*L) := by
  apply (pair_statistic_le_of_hits_and_card_sum (I := ds.card*L) _
    (nonlinearHitsLeLength transform ds T x₀ ell L a κ read hpos y) ?_).trans_eq
    (by push_cast; ring)
  apply (sum_le_sum (fun i _ => ?_)).trans (coloredPhaseMultiplicitySum ds T L a read)
  rw [nonlinearListCard]
  exact nonlinearRawTargetsCard _ _ _ _ _ _ _ _ _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
coupled nonlinear path has the same length-incidence bound even on bad events. -/
theorem nonlinearModelPairStatisticBound (transform : ℕ → ℕ) (cap : ℕ) (upper : ℝ)
    (ds T : Finset ℕ) (x₀ ell L Q a : ℕ) (read : ℕ → Prop)
    (hpos : ∀d∈ds,0<d) (nz : ℕ × (Offset T × Fin 2 → ℕ)) :
    pairStatistic (nonlinearModelPath transform cap upper ds T x₀ ell L Q a read nz)≤
      (L : ℝ)*(ds.card*L) := by
  have he : nonlinearModelPath transform cap upper ds T x₀ ell L Q a read nz=
      fun i => nonlinearList transform ds x₀ ell L a
        (fun d v => omega (coloredSmallPart Q a v/d)) read (coloredOffsetEquiv T i).val
        (weightedColorPath 1 T nz.2 i+coloredRestPath omega 1 cap upper T (fun t => read t.val) nz.1 i) := by
    funext i
    exact (nonlinearListAtCoupling transform cap upper ds T x₀ ell L Q a read nz i).symm
  rw [he]
  exact nonlinearPairStatisticLeIncidences _ _ _ _ _ _ _ _ _ hpos _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), distinct
actual hitting offsets inject into the literal original source fiber. -/
theorem nonlinearSourceHitsLeFiber (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L a n : ℕ) (read : ℕ → Prop) (hpos : ∀d∈ds,0<d)
    (c : Fin (ds.card*(ell-x₀))) :
    let dx := ((cellsEncoding ds x₀ ell).symm c).val
    ReadField.hits (nonlinearSourcePath w ds T x₀ ell L a n read) c≤
      ((Ioc (coverIndex dx.1 n) (coverIndex dx.1 n+L)).filter
        (fun q => shift w q=coverIndex dx.1 n+dx.2)).card := by
  let v := (cellsEncoding ds x₀ ell).symm c
  have hd : v.val.1∈ds := (mem_product.mp v.property).1
  have hs (i : Fin T.card) (hi : c∈nonlinearSourcePath w ds T x₀ ell L a n read i) :
      let j := positionsIndex v.val.1 a (coloredOffsetEquiv T i).val
      (coverIndex v.val.1 n+j)∈
        (Ioc (coverIndex v.val.1 n) (coverIndex v.val.1 n+L)).filter
          (fun q => shift w q=coverIndex v.val.1 n+v.val.2) ∧
        sourceShift v.val.1 a j=(coloredOffsetEquiv T i).val := by
    have hraw := (mem_encode_list_iff _ c).mp hi
    obtain ⟨_,_,_,_,j,hj,hjL,ht,hland⟩ := mem_raw_target_list_iff.mp hraw
    dsimp only
    rw [positions_index_eq (hpos _ hd) ht]
    refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩,ht⟩
    change v.val.2=j+0+w (coverIndex v.val.1 n+positionsIndex v.val.1 a (coloredOffsetEquiv T i).val) at hland
    rw [positions_index_eq (hpos _ hd) ht] at hland
    unfold shift
    omega
  change (univ.filter (fun i : Fin T.card => c∈nonlinearSourcePath w ds T x₀ ell L a n read i)).card≤_
  apply card_le_card_of_injOn
    (fun i : Fin T.card => coverIndex v.val.1 n+positionsIndex v.val.1 a (coloredOffsetEquiv T i).val)
  · intro i hi
    exact (hs i (mem_filter.mp hi).2).1
  · intro i hi j hj he
    have hi' := (hs i (mem_filter.mp hi).2).2
    have hj' := (hs j (mem_filter.mp hj).2).2
    have he' := Nat.add_left_cancel he
    apply (coloredOffsetEquiv T).injective
    apply Subtype.ext
    exact hi'.symm.trans ((congrArg (sourceShift v.val.1 a) he').trans hj')

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the genuine
nonlinear source path counts no more pairs than the actual original sources. -/
theorem nonlinearSourcePairStatisticLeSources (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L a n : ℕ) (read : ℕ → Prop) (hpos : ∀d∈ds,0<d) :
    pairStatistic (nonlinearSourcePath w ds T x₀ ell L a n read)≤
      ∑d∈ds,((orderedSourcePairs w (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ) := by
  let F : ℕ×ℕ → ℝ := fun dx =>
    (((Ioc (coverIndex dx.1 n) (coverIndex dx.1 n+L)).filter
      (fun q => shift w q=coverIndex dx.1 n+dx.2)).card : ℝ)*
    ((((Ioc (coverIndex dx.1 n) (coverIndex dx.1 n+L)).filter
      (fun q => shift w q=coverIndex dx.1 n+dx.2)).card : ℝ)-1)
  unfold pairStatistic
  calc
    _ ≤ ∑c : Fin (ds.card*(ell-x₀)),F ((cellsEncoding ds x₀ ell).symm c).val := by
      apply sum_le_sum
      intro c hc
      have hh := nonlinearSourceHitsLeFiber w ds T x₀ ell L a n read hpos c
      dsimp only [F]
      rw [nat_factorial_two_cast,nat_factorial_two_cast]
      exact_mod_cast Nat.mul_le_mul hh (Nat.sub_le_sub_right hh 1)
    _ = ∑dx : {dx // dx∈cells ds x₀ ell},F dx.val :=
      Fintype.sum_equiv (cellsEncoding ds x₀ ell).symm _ _ (fun _ => rfl)
    _ = ∑dx∈cells ds x₀ ell,F dx := Finset.sum_coe_sort _ F
    _ = ∑d∈ds,∑x∈Ioc x₀ ell,F (d,x) := by simp only [cells,sum_product]
    _ ≤ _ := sum_le_sum (fun d _ => sourceWindowFactorialLeOrdered w (coverIndex d n) L x₀ ell)

end LambertDigits.Additive

#print axioms LambertDigits.Additive.nonlinearModelPairStatisticBound
#print axioms LambertDigits.Additive.nonlinearSourcePairStatisticLeSources
