import LambertDigits.Profiles.Adaptive.PositiveFiberTransportContribution

/-! # Exact nonlinear convolution of the genuine common-record row -/
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy PositiveTower PositiveCandidates LambertDigits.Arithmetic.Model.ModelImport
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), reindexing all actual hidden coordinates
by the constructive retained-candidate bijection leaves exactly one original row.
-/
theorem recordHiddenSum {B : ℕ} {f : ℕ → ℕ} {ψ : ℕ → ℤ}
    {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ} (a : Fin (frameworkModulus (dilation s Y)))
    (w : FullRecordValue B s Y) (center : CandidateRow s Y → ℕ → ℝ)
    (hH : 0 < initialCutoff B Y) (hL : 0 < blockMargin s Y)
    (hfit : initialCutoff B Y+blockMargin s Y ≤ ell Y)
    (e : Offset (offsets B s Y) → Option ℕ)
    (he : poissonCoarseRecordAdmissible (poissonMean s Y) (radius s Y)
      (retainedCandidateSet f B c Γ s Y a w) e)
    (z : Offset (offsets B s Y) → ℕ) (d : CandidateRow s Y) :
    (∑ i : hiddenCoordinate e, recordCoordinateContribution B f ψ a w center d i.val (z i.val)) =
      ∑ i : Fin (recordPivotLists B c Γ s Y a.val e d).length,
        recordListContribution B f ψ a w center d
          ((recordPivotLists B c Γ s Y a.val e d).get i)
          (z (candidateCoordinate B s Y a.val
            (d,(recordPivotLists B c Γ s Y a.val e d).get i))) := by
  let js := recordPivotLists B c Γ s Y a.val e
  let κ := recordPivotIndexEquiv hL hfit e he
  have hreindex := Fintype.sum_equiv κ
    (fun i => recordCoordinateContribution B f ψ a w center d i.val (z i.val))
    (fun di => recordCoordinateContribution B f ψ a w center d
      (κ.symm di).val (z (κ.symm di).val)) (by intro i; simp)
  rw [hreindex,Fintype.sum_sigma]
  have hterm (d' : CandidateRow s Y) (i : Fin (js d').length) :
      recordCoordinateContribution B f ψ a w center d (κ.symm ⟨d',i⟩).val
        (z (κ.symm ⟨d',i⟩).val) =
      if d'=d then recordListContribution B f ψ a w center d ((js d').get i)
        (z (candidateCoordinate B s Y a.val (d',(js d').get i))) else 0 := by
    change recordCoordinateContribution B f ψ a w center d
      (candidateCoordinate B s Y a.val (d',(js d').get i)) _ = _
    apply recordCoordinateAtCandidate a w center hH hL hfit
    exact ((memRecordPivotLists B c Γ s Y a.val e d' _).mp
      (List.get_mem (js d') i)).1
  simp_rw [hterm]
  rw [sum_eq_single d]
  · simp only [ite_true]
    rfl
  · intro d' _ hne
    simp only [if_neg hne,sum_const_zero]
  · simp

/-- Paper: prop:positive (Proposition F.32), the actual common-record row is
its revealed translation plus the genuine convolution observable.
-/
theorem recordModelSumOnFiber {B : ℕ} {f : ℕ → ℕ} {ψ : ℕ → ℤ}
    {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ} (a : Fin (frameworkModulus (dilation s Y)))
    (w : FullRecordValue B s Y)
    (hH : 0 < initialCutoff B Y) (hL : 0 < blockMargin s Y)
    (hfit : initialCutoff B Y+blockMargin s Y ≤ ell Y)
    (hμ : 0 < poissonMean s Y) (hu : 2 ≤ radius s Y) {R q θ : ℝ}
    (F : ∀ d : CandidateRow s Y, ProfileImageFamily ψ
      (fun j => recordRemainder f a w (candidateReadIndex (d,j)))
      (baseWeight B) (poissonMean s Y) (radius s Y) R q θ hμ hu)
    (e : Offset (offsets B s Y) → Option ℕ)
    (he : poissonCoarseRecordAdmissible (poissonMean s Y) (radius s Y)
      (retainedCandidateSet f B c Γ s Y a w) e)
    (z : poissonFiberValue (poissonMean s Y) (radius s Y) e) (d : CandidateRow s Y) :
    recordModelSum B f ψ a w z.val d =
      modelProfileTranslation B ψ (extendedLength B Y)
        (fun j => recordReadOffset a (recordRowIndex d j))
        (fun j => recordRemainder f a w (recordRowIndex d j))
        (fun j => recordCorrection w (recordRowIndex d j)) e
        (fun j => (F d).center (j.val+1)) +
      imageListSum (F d).family (recordPivotLists B c Γ s Y a.val e d)
        (poissonFiberRowsEquiv (poissonMean s Y) (radius s Y) e
          (recordPivotLists B c Γ s Y a.val e) (recordPivotIndexEquiv hL hfit e he) z d) := by
  unfold recordModelSum
  rw [modelProfileSumOnFiber]
  congr 1
  change (∑ i : hiddenCoordinate e,
    recordCoordinateContribution B f ψ a w (fun d => (F d).center) d i.val (z.val i.val)) = _
  rw [recordHiddenSum a w (fun d => (F d).center) hH hL hfit e he z.val d,
    imageListSumOnFiber (fun d => (F d).family)]
  apply sum_congr rfl
  intro i _
  have hj : (recordPivotLists B c Γ s Y a.val e d).get i ∈
      recordPivotLists B c Γ s Y a.val e d := List.get_mem _ i
  rw [(F d).valueEq _ (recordPivotRemainderBound hL hfit he hj)]
  rfl

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.recordHiddenSum
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.recordModelSumOnFiber
