import LambertDigits.Profiles.Adaptive.PositiveFiberTransportDecomposition

/-! # The genuine joint word-code/record atom cap -/
noncomputable section
open Finset Real LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Pivot
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy PositiveTower PositiveCandidates LambertDigits.Arithmetic.Model.ModelImport
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the actual full tuple of finite model word codes.
-/
def recordModelCodes (B : ℕ) (f : ℕ → ℕ) (ψ : ℕ → ℤ)
    {s : ℕ → ℝ} {Y : ℝ} (a : Fin (frameworkModulus (dilation s Y)))
    (w : FullRecordValue B s Y) (z : Offset (offsets B s Y) → ℕ) : CandidateRow s Y → ℕ :=
  fun d => modelWordCode B (ell Y) (recordModelSum B f ψ a w z d)

/-- Paper: prop:positive (Proposition F.32), actual joint word/record atoms
have the genuine pivot gain. All coordinate, decoder, nonlinear pushforward,
record-fiber and candidate-list hypotheses are discharged.
-/
theorem recordCodeAtomBound {B : ℕ} (hB : 2 ≤ B) {f : ℕ → ℕ} {ψ : ℕ → ℤ}
    {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ} (a : Fin (frameworkModulus (dilation s Y)))
    (w : FullRecordValue B s Y)
    (hH : 0 < initialCutoff B Y) (hL : 0 < blockMargin s Y)
    (hfit : initialCutoff B Y+blockMargin s Y ≤ ell Y) (hell : 1 ≤ ell Y)
    (hμ : 0 < poissonMean s Y) (hu : 2 ≤ radius s Y) {R q θ : ℝ}
    (hR : 0 ≤ R) (hθ : 0 < θ)
    (F : ∀ d : CandidateRow s Y, ProfileImageFamily ψ
      (fun j => recordRemainder f a w (candidateReadIndex (d,j)))
      (baseWeight B) (poissonMean s Y) (radius s Y) R q θ hμ hu)
    (hnum : baseWeight B (blockMargin s Y)+2*R*baseWeight B (pivotGap B c Γ s Y) < q)
    (hsize : 2*R*baseWeight B (initialCutoff B Y) < 1/2)
    (e : Offset (offsets B s Y) → Option ℕ)
    (he : poissonCoarseRecordAdmissible (poissonMean s Y) (radius s Y)
      (retainedCandidateSet f B c Γ s Y a w) e)
    (x : CandidateRow s Y → ℕ) :
    weightedEventMass (poissonReferenceProduct (I := Offset (offsets B s Y))
      (poissonMean s Y) hμ.le).mass
      {z | recordModelCodes B f ψ a w z = x ∧
        candidateCoarseRecord f B c Γ s Y a w z = e} ≤
      weightedEventMass (poissonReferenceProduct (I := Offset (offsets B s Y))
        (poissonMean s Y) hμ.le).mass
        {z | candidateCoarseRecord f B c Γ s Y a w z = e} *
          (2 : ℝ)^(-pivotGainBits θ (Fintype.card (hiddenCoordinate e))) := by
  let js := recordPivotLists B c Γ s Y a.val e
  let κ := recordPivotIndexEquiv hL hfit e he
  let σ : CandidateRow s Y → ℝ := fun d =>
    modelProfileTranslation B ψ (extendedLength B Y)
      (fun j => recordReadOffset a (recordRowIndex d j))
      (fun j => recordRemainder f a w (recordRowIndex d j))
      (fun j => recordCorrection w (recordRowIndex d j)) e
      (fun j => (F d).center (j.val+1))
  apply imagePoissonRecordAtomBound hμ hu
    (retainedCandidateSet f B c Γ s Y a w)
    (recordModelCodes B f ψ a) w x (fun d => (F d).family) e js κ hB hR hθ
    (k := pivotGap B c Γ s Y) (L0 := blockMargin s Y)
    (H0 := initialCutoff B Y) (ell := ell Y)
    (fun d => retainedRowListSeparation _ _ e _
      (fun d j t hj ht hjt => originalCandidateSeparation hL hj ht hjt) d)
    (fun d j hj => (originalCandidatePositions hL hfit
      ((memRecordPivotLists B c Γ s Y a.val e d j).mp hj).1).2)
    (fun d j hj => (originalCandidatePositions hL hfit
      ((memRecordPivotLists B c Γ s Y a.val e d j).mp hj).1).1)
    (fun d j _ => ((F d).widthEq j).le)
    (fun d j _ => by rw [(F d).capEq j]; exact (F d).concentration j)
    (fun d j _ => (F d).capEq j) hnum hsize (by norm_num : (0 : ℝ)<1/2)
    (fun d m => wordCellLeft B (ell Y) (x d) m)
    (fun d m => wordCellRight B (ell Y) (x d) m)
    (fun d m => (wordCellWidth B (ell Y) (x d) m).le)
    (fun d _ _ hmn => wordCellsSeparated hB hell (x d) _ _ hmn) σ
  intro z hz d
  have hcode : modelWordCode B (ell Y) (recordModelSum B f ψ a w z.val d)=x d :=
    congrFun hz d
  have hcell := modelWordCodeInCells (by omega : 0<B) (ell Y) (x d)
    (recordModelSum B f ψ a w z.val d) hcode
  rw [recordModelSumOnFiber a w hH hL hfit hμ hu F e he z d] at hcell
  exact hcell

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.recordCodeAtomBound
