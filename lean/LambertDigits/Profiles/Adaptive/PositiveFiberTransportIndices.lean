import LambertDigits.Profiles.Adaptive.PositiveRetainedCandidates
import LambertDigits.Profiles.Adaptive.PositiveFiberTransportCoordinates
import LambertDigits.Profiles.Adaptive.PositiveFiberTransportModel

/-! # The real retained lists and their constructive hidden-index bijection -/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy PositiveCandidates PositiveTower LambertDigits.Arithmetic.Model.ModelImport

/-- Paper: prop:positive (Proposition F.32), the actual retained
positions in a row of the original shared coordinate field.
-/
def recordPivotLists (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ) (a : ℕ)
    (e : Offset (offsets B s Y) → Option ℕ) : CandidateRow s Y → List ℕ :=
  retainedRowList (originalCandidateRows B c Γ s Y a) (candidateCoordinate B s Y a) e

/-- Paper: prop:positive (Proposition F.32), exact original
candidate and hidden-record membership of every retained list position.
-/
theorem memRecordPivotLists (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ) (a : ℕ)
    (e : Offset (offsets B s Y) → Option ℕ) (d : CandidateRow s Y) (j : ℕ) :
    j ∈ recordPivotLists B c Γ s Y a e d ↔
      (d,j) ∈ originalCandidateRows B c Γ s Y a ∧
        e (candidateCoordinate B s Y a (d,j)) = none :=
  memRetainedRowList _ _ _ _ _

/-- Paper: prop:positive (Proposition F.32), actual retained lists contain no duplicates.
-/
theorem recordPivotListsNodup (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ) (a : ℕ)
    (e : Offset (offsets B s Y) → Option ℕ) (d : CandidateRow s Y) :
    (recordPivotLists B c Γ s Y a e d).Nodup := retainedRowListNodup _ _ _ _

/-- Paper: prop:positive (Proposition F.32), every hidden
coordinate of the true rest-filtered record was an original candidate.
-/
theorem hiddenOriginalCandidate {f : ℕ → ℕ} {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ}
    {a : Fin (frameworkModulus (dilation s Y))} {w : FullRecordValue B s Y}
    {e : Offset (offsets B s Y) → Option ℕ}
    (he : poissonCoarseRecordAdmissible (poissonMean s Y) (radius s Y)
      (retainedCandidateSet f B c Γ s Y a w) e)
    (i : Offset (offsets B s Y)) (hi : e i = none) :
    i ∈ (originalCandidateRows B c Γ s Y a.val).image (candidateCoordinate B s Y a.val) := by
  obtain ⟨dj,hj,heq,_⟩ := hiddenCandidateWitness he i hi
  exact mem_image.mpr ⟨dj,hj,heq⟩

/-- Paper: prop:positive (Proposition F.32), the existing verified
bijection is instantiated with the actual retained original coordinates.
-/
def recordPivotIndexEquiv {f : ℕ → ℕ} {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ}
    {a : Fin (frameworkModulus (dilation s Y))} {w : FullRecordValue B s Y}
    (hL : 0 < blockMargin s Y) (hfit : initialCutoff B Y+blockMargin s Y ≤ ell Y)
    (e : Offset (offsets B s Y) → Option ℕ)
    (he : poissonCoarseRecordAdmissible (poissonMean s Y) (radius s Y)
      (retainedCandidateSet f B c Γ s Y a w) e) :
    hiddenCoordinate e ≃ (Σ d, Fin (recordPivotLists B c Γ s Y a.val e d).length) :=
  poissonPivotIndexEquiv (originalCandidateRows B c Γ s Y a.val)
    (candidateCoordinate B s Y a.val) (candidateCoordinateInjective hL hfit)
    e (hiddenOriginalCandidate he) (recordPivotLists B c Γ s Y a.val e)
    (memRecordPivotLists B c Γ s Y a.val e) (recordPivotListsNodup B c Γ s Y a.val e)

/-- Paper: prop:positive (Proposition F.32), the inverse bijection
is literally the original model offset at the listed row position.
-/
theorem recordPivotIndexEquivInverse {f : ℕ → ℕ} {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ}
    {a : Fin (frameworkModulus (dilation s Y))} {w : FullRecordValue B s Y}
    (hL : 0 < blockMargin s Y) (hfit : initialCutoff B Y+blockMargin s Y ≤ ell Y)
    (e : Offset (offsets B s Y) → Option ℕ)
    (he : poissonCoarseRecordAdmissible (poissonMean s Y) (radius s Y)
      (retainedCandidateSet f B c Γ s Y a w) e)
    (d : CandidateRow s Y) (i : Fin (recordPivotLists B c Γ s Y a.val e d).length) :
    ((recordPivotIndexEquiv hL hfit e he).symm ⟨d,i⟩).val =
      candidateCoordinate B s Y a.val (d,(recordPivotLists B c Γ s Y a.val e d).get i) := rfl

/-- Paper: prop:positive (Proposition F.32), a retained list
position has its actual bounded decoded remainder; no all-position
remainder hypothesis is inserted.
-/
theorem recordPivotRemainderBound {f : ℕ → ℕ} {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ}
    {a : Fin (frameworkModulus (dilation s Y))} {w : FullRecordValue B s Y}
    (hL : 0 < blockMargin s Y) (hfit : initialCutoff B Y+blockMargin s Y ≤ ell Y)
    {e : Offset (offsets B s Y) → Option ℕ}
    (he : poissonCoarseRecordAdmissible (poissonMean s Y) (radius s Y)
      (retainedCandidateSet f B c Γ s Y a w) e)
    {d : CandidateRow s Y} {j : ℕ} (hj : j ∈ recordPivotLists B c Γ s Y a.val e d) :
    (recordRemainder f a w (candidateReadIndex (d,j)) : ℝ) ≤ sqrt (poissonMean s Y) := by
  have hp := (memRecordPivotLists B c Γ s Y a.val e d j).mp hj
  obtain ⟨dj,hdj,hoff,hrest⟩ := hiddenCandidateWitness he _ hp.2
  have hd : dj = (d,j) := candidateCoordinateInjective hL hfit hdj hp.1 hoff
  simpa only [hd] using hrest

/-- Paper: prop:positive (Proposition F.32), an actual pivot
can be read only at its own row and original positive position.
-/
theorem candidateUniqueRead {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ}
    (a : Fin (frameworkModulus (dilation s Y)))
    (hL : 0 < blockMargin s Y) (hfit : initialCutoff B Y+blockMargin s Y ≤ ell Y)
    {dj : CandidateRow s Y × ℕ} (hj : dj ∈ originalCandidateRows B c Γ s Y a.val)
    (d : CandidateRow s Y) (u : Fin (extendedLength B Y))
    (heq : recordReadOffset a (recordRowIndex d u) = candidateCoordinate B s Y a.val dj) :
    dj.1 = d ∧ dj.2 = u.val+1 := by
  have hh := congrArg Subtype.val heq
  rw [candidateCoordinateValue hL hfit hj] at hh
  change candidateOffset d.val a.val (u.val+1) = candidateOffset dj.1.val a.val dj.2 at hh
  have hd : LambertDigits.Digits.Foundation.Pivot.InOctave (dilation s Y) d.val := by
    have hp := mem_Ioc.mp d.property
    constructor <;> omega
  have h := candidateOffsetUniqueAgainstRow (memCandidateRowField.mp hj) hd hh
  exact ⟨Subtype.ext h.1,h.2⟩

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.recordPivotIndexEquiv
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.recordPivotIndexEquivInverse
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.recordPivotRemainderBound
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.candidateUniqueRead
