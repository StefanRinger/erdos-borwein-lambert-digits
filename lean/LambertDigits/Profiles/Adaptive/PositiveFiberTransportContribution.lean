import LambertDigits.Profiles.Adaptive.PositiveFiberTransportIndices
import LambertDigits.Profiles.Adaptive.PositiveFiberTransportHidden

/-! # One actual hidden candidate contributes only to its own read -/
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy PositiveTower PositiveCandidates LambertDigits.Arithmetic.Model.ModelImport
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the positive row index is never clipped.
-/
theorem candidateReadIndexAtRead {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    (d : CandidateRow s Y) (u : Fin (extendedLength B Y)) :
    candidateReadIndex (B:=B) (d,u.val+1) = recordRowIndex d u := by
  unfold candidateReadIndex recordRowIndex
  congr 1
  apply Fin.ext
  change min (u.val+1) (extendedLength B Y)=u.val+1
  exact min_eq_left (by omega)

/-- Paper: prop:positive (Proposition F.32), the original one-based pivot contribution.
-/
def recordListContribution (B : ℕ) (f : ℕ → ℕ) (ψ : ℕ → ℤ)
    {s : ℕ → ℝ} {Y : ℝ} (a : Fin (frameworkModulus (dilation s Y)))
    (w : FullRecordValue B s Y) (center : CandidateRow s Y → ℕ → ℝ)
    (d : CandidateRow s Y) (j n : ℕ) : ℝ :=
  integerImageValue (fun z => ψ (z+recordRemainder f a w (candidateReadIndex (d,j))))
    (center d j) (baseWeight B j) n

/-- Paper: prop:positive (Proposition F.32), the exact row contribution of a shared original coordinate.
-/
def recordCoordinateContribution (B : ℕ) (f : ℕ → ℕ) (ψ : ℕ → ℤ)
    {s : ℕ → ℝ} {Y : ℝ} (a : Fin (frameworkModulus (dilation s Y)))
    (w : FullRecordValue B s Y) (center : CandidateRow s Y → ℕ → ℝ)
    (d : CandidateRow s Y) (i : Offset (offsets B s Y)) (n : ℕ) : ℝ :=
  modelCoordinateContribution B ψ (extendedLength B Y)
    (fun u => recordReadOffset a (recordRowIndex d u))
    (fun u => recordRemainder f a w (recordRowIndex d u))
    (fun u => center d (u.val+1)) i n

/-- Paper: prop:positive (Proposition F.32), uniqueness of the actual rough candidate
annuls every other row, and leaves its actual nonlinear profile value in its own row.
-/
theorem recordCoordinateAtCandidate {B : ℕ} {f : ℕ → ℕ} {ψ : ℕ → ℤ}
    {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ} (a : Fin (frameworkModulus (dilation s Y)))
    (w : FullRecordValue B s Y) (center : CandidateRow s Y → ℕ → ℝ)
    (hH : 0 < initialCutoff B Y) (hL : 0 < blockMargin s Y)
    (hfit : initialCutoff B Y+blockMargin s Y ≤ ell Y)
    {e : CandidateRow s Y} {j : ℕ} (hj : (e,j) ∈ originalCandidateRows B c Γ s Y a.val)
    (d : CandidateRow s Y) (n : ℕ) :
    recordCoordinateContribution B f ψ a w center d (candidateCoordinate B s Y a.val (e,j)) n =
      if e=d then recordListContribution B f ψ a w center d j n else 0 := by
  have hp := originalCandidatePositions hL hfit hj
  have hj0 : 0<j := by omega
  have hjL : j≤extendedLength B Y := by unfold extendedLength; omega
  let u : Fin (extendedLength B Y) := ⟨j-1,by omega⟩
  have hu : u.val+1=j := by dsimp [u]; omega
  by_cases hed : e=d
  · subst e
    rw [if_pos rfl]
    have hoff : recordReadOffset a (recordRowIndex d u)=candidateCoordinate B s Y a.val (d,j) := by
      rw [candidateCoordinateEqRead a hL hfit hj,← candidateReadIndexAtRead,hu]
    unfold recordCoordinateContribution modelCoordinateContribution
    rw [sum_eq_single u]
    · rw [if_pos hoff]
      unfold recordListContribution
      rw [← hu,candidateReadIndexAtRead]
    · intro v _ hv
      have hne : recordReadOffset a (recordRowIndex d v) ≠ candidateCoordinate B s Y a.val (d,j) := by
        intro hh
        have hvj := (candidateUniqueRead a hL hfit hj d v hh).2
        apply hv
        apply Fin.ext
        dsimp [u]
        omega
      rw [if_neg hne]
    · simp
  · rw [if_neg hed]
    unfold recordCoordinateContribution modelCoordinateContribution
    apply sum_eq_zero
    intro u _
    have hne : recordReadOffset a (recordRowIndex d u) ≠ candidateCoordinate B s Y a.val (e,j) := by
      intro hh
      exact hed (candidateUniqueRead a hL hfit hj d u hh).1
    rw [if_neg hne]

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.candidateReadIndexAtRead
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.recordCoordinateAtCandidate
