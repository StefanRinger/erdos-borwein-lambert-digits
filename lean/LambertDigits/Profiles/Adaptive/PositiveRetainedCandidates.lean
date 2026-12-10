import LambertDigits.Profiles.Adaptive.PositiveCandidateArithmetic
import LambertDigits.Profiles.Adaptive.PositiveCoupledCoverage

/-! # The real rest-dependent retained candidate set and its own Poisson record -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy PositiveCandidates LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

/-- Paper: prop:positive (Proposition F.32), the actual decoded-rest test at an original common-field candidate.
-/
def candidateRestTest (f : ℕ → ℕ) (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ)
    (a : Fin (frameworkModulus (dilation s Y))) (w : FullRecordValue B s Y)
    (i : Offset (offsets B s Y)) : Prop :=
  ∃ dj ∈ originalCandidateRows B c Γ s Y a.val,
    candidateCoordinate B s Y a.val dj=i ∧
      (recordRemainder f a w (candidateReadIndex dj) : ℝ) ≤ sqrt (poissonMean s Y)

/-- Paper: prop:positive (Proposition F.32), the candidate set after the true remainder test, before central Poisson conditioning.
-/
def retainedCandidateSet (f : ℕ → ℕ) (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ)
    (a : Fin (frameworkModulus (dilation s Y))) (w : FullRecordValue B s Y) :
    Finset (Offset (offsets B s Y)) :=
  (originalCandidateSet B c Γ s Y a.val).filter (candidateRestTest f B c Γ s Y a w)

/-- Paper: prop:positive (Proposition F.32), the genuine model-only central record, for a fixed arbitrary W parameter.
-/
def candidateCoarseRecord (f : ℕ → ℕ) (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ)
    (a : Fin (frameworkModulus (dilation s Y))) (w : FullRecordValue B s Y)
    (z : Offset (offsets B s Y) → ℕ) : Offset (offsets B s Y) → Option ℕ :=
  poissonCoarseRecord (poissonMean s Y) (radius s Y) (retainedCandidateSet f B c Γ s Y a w) z

/-- Paper: prop:positive (Proposition F.32), a retained coordinate comes from an actual original row with an actually bounded decoded remainder.
-/
theorem memRetainedCandidate {f : ℕ → ℕ} {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ}
    {a : Fin (frameworkModulus (dilation s Y))} {w : FullRecordValue B s Y}
    {i : Offset (offsets B s Y)} (hi : i∈retainedCandidateSet f B c Γ s Y a w) :
    ∃ dj∈originalCandidateRows B c Γ s Y a.val,
      candidateCoordinate B s Y a.val dj=i ∧
        (recordRemainder f a w (candidateReadIndex dj) : ℝ)≤sqrt (poissonMean s Y) :=
  (mem_filter.mp hi).2

/-- Paper: prop:positive (Proposition F.32), original candidate membership is preserved by the decoded-rest filter.
-/
theorem retainedCandidateSubset (f : ℕ → ℕ) (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ)
    (a : Fin (frameworkModulus (dilation s Y))) (w : FullRecordValue B s Y) :
    retainedCandidateSet f B c Γ s Y a w ⊆ originalCandidateSet B c Γ s Y a.val :=
  filter_subset _ _

/-- Paper: prop:positive (Proposition F.32), a hidden coordinate of an admissible true record has the actual retained-row witness.
-/
theorem hiddenCandidateWitness {f : ℕ → ℕ} {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ}
    {a : Fin (frameworkModulus (dilation s Y))} {w : FullRecordValue B s Y}
    {e : Offset (offsets B s Y)→Option ℕ}
    (he : poissonCoarseRecordAdmissible (poissonMean s Y) (radius s Y)
      (retainedCandidateSet f B c Γ s Y a w) e)
    (i : Offset (offsets B s Y)) (hi : e i=none) :
    ∃ dj∈originalCandidateRows B c Γ s Y a.val,
      candidateCoordinate B s Y a.val dj=i ∧
        (recordRemainder f a w (candidateReadIndex dj) : ℝ)≤sqrt (poissonMean s Y) :=
  memRetainedCandidate (poisson_coarse_record_none_mem _ _ he i hi)

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.hiddenCandidateWitness
