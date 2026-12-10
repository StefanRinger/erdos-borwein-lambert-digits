import LambertDigits.Profiles.Adaptive.PositiveFiberTransportAtoms
import LambertDigits.Profiles.Adaptive.PositiveBlockRates
import LambertDigits.Profiles.Adaptive.PositiveInitialRange
import LambertDigits.Profiles.Adaptive.PositivePivotBudget

/-! # The complete eventual atom adapter for the actual profile model

The numerical bounds and true image laws were proved. This module
only inserts them into the genuine record-fiber estimate, treats inaccessible
records, and recodes finite word codes as their actual digit names.
-/
noncomputable section
open Filter Finset Real LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy PositiveTower PositiveCandidates LambertDigits.Arithmetic.Model.ModelImport
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the actual tuple of model digit names.
-/
def recordModelNames (B : ℕ) (f : ℕ → ℕ) (ψ : ℕ → ℤ)
    {s : ℕ → ℝ} {Y : ℝ} (a : Fin (frameworkModulus (dilation s Y)))
    (w : FullRecordValue B s Y) (z : Offset (offsets B s Y) → ℕ) :
    CandidateRow s Y → Fin (ell Y) → ℕ :=
  fun d => modelDigitsName B (ell Y) (recordModelSum B f ψ a w z d)

/-- Paper: prop:positive (Proposition F.32), the genuine code/record atom
bound at every sufficiently large real scale, uniformly in the source class,
the arbitrary full rest parameter and every coarse record, including
inaccessible records. No remaining geometric or concentration hypothesis.
-/
theorem recordCodeAtomBoundEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) (f : ℕ → ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∃ hμ : 0 < poissonMean s Y,
      ∀ a : Fin (frameworkModulus (dilation s Y)), ∀ w : FullRecordValue B s Y,
      ∀ e : Offset (offsets B s Y) → Option ℕ, ∀ x : CandidateRow s Y → ℕ,
        weightedEventMass (poissonReferenceProduct (I := Offset (offsets B s Y))
          (poissonMean s Y) hμ.le).mass
          {z | recordModelCodes B f ψ a w z = x ∧
            candidateCoarseRecord f B c Γ s Y a w z = e} ≤
        weightedEventMass (poissonReferenceProduct (I := Offset (offsets B s Y))
          (poissonMean s Y) hμ.le).mass
          {z | candidateCoarseRecord f B c Γ s Y a w z = e} *
            (2 : ℝ)^(-pivotGainBits (intervalCap c Γ s Y)
              (Fintype.card (hiddenCoordinate e))) := by
  filter_upwards [profileImageFamiliesEventually hK hs,
    pivotBoundariesFitEventually hK hs hB,
    (blockMarginTendsto hK hs).eventually_gt_atTop 0,
    LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_gt_atTop 0,
    centralRangeNonnegEventually hK hs,
    intervalCapBoundsEventually hK hs,
    pivotSeparationEventually hK hs hB,
    initialPivotRangeSmallEventually hK hs hB]
      with Y himage hfit hL hell hlam hR hθ hnum hsize
  obtain ⟨hμ,hu,hfamilies⟩ := himage
  refine ⟨hμ,?_⟩
  intro a w e x
  by_cases he : poissonCoarseRecordAdmissible (poissonMean s Y) (radius s Y)
      (retainedCandidateSet f B c Γ s Y a w) e
  · let F : ∀ d : CandidateRow s Y, ProfileImageFamily ψ
        (fun j => recordRemainder f a w (candidateReadIndex (d,j)))
        (baseWeight B) (poissonMean s Y) (radius s Y)
        (centralRange c Γ s Y) (centralStep s Y) (intervalCap c Γ s Y) hμ hu :=
      fun d => Classical.choice (hfamilies
        (fun j => recordRemainder f a w (candidateReadIndex (d,j)))
        (baseWeight B) (baseWeightPositive hB))
    have hH : 0 < initialCutoff B Y :=
      Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) hlam) (baseLogPositive hB))
    exact recordCodeAtomBound hB a w hH hL hfit hell hμ hu hR hθ.1 F hnum hsize e he x
  · exact poisson_coarse_record_atom_inadmissible hμ.le
      (retainedCandidateSet f B c Γ s Y a w) (recordModelCodes B f ψ a) w x e
      ((2 : ℝ)^(-pivotGainBits (intervalCap c Γ s Y)
        (Fintype.card (hiddenCoordinate e)))) he

/-- Paper: prop:positive (Proposition F.32), the exact code-to-name
transport keeps the common Poisson marginal and its additional record.
-/
theorem recordDigitAtomBoundOfCodes
    {B : ℕ} (hB : 2 ≤ B) (f : ℕ → ℕ) (ψ : ℕ → ℤ)
    {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ} (hμ : 0 < poissonMean s Y)
    (a : Fin (frameworkModulus (dilation s Y))) (w : FullRecordValue B s Y)
    (hcode : ∀ e : Offset (offsets B s Y) → Option ℕ,
      ∀ x : CandidateRow s Y → ℕ,
        weightedEventMass (poissonReferenceProduct (I := Offset (offsets B s Y))
          (poissonMean s Y) hμ.le).mass
          {z | recordModelCodes B f ψ a w z = x ∧
            candidateCoarseRecord f B c Γ s Y a w z = e} ≤
        weightedEventMass (poissonReferenceProduct (I := Offset (offsets B s Y))
          (poissonMean s Y) hμ.le).mass
          {z | candidateCoarseRecord f B c Γ s Y a w z = e} *
            (2 : ℝ)^(-pivotGainBits (intervalCap c Γ s Y)
              (Fintype.card (hiddenCoordinate e)))) :
    ∀ e : Offset (offsets B s Y) → Option ℕ,
      ∀ x : CandidateRow s Y → Fin (ell Y) → ℕ,
        imageMass (poissonReferenceProduct (I := Offset (offsets B s Y))
          (poissonMean s Y) hμ.le).mass
          (fun z => (recordModelNames B f ψ a w z,
            candidateCoarseRecord f B c Γ s Y a w z)) (x,e) ≤
        imageMass (poissonReferenceProduct (I := Offset (offsets B s Y))
          (poissonMean s Y) hμ.le).mass
          (candidateCoarseRecord f B c Γ s Y a w) e *
            (2 : ℝ)^(-pivotGainBits (intervalCap c Γ s Y)
              (Fintype.card (hiddenCoordinate e))) := by
  let P := poissonReferenceProduct (I := Offset (offsets B s Y)) (poissonMean s Y) hμ.le
  have h := model_digits_atom_from_code (by omega : 0 < B) (ell Y) P.mass
    (fun z d => recordModelSum B f ψ a w z d)
    (candidateCoarseRecord f B c Γ s Y a w)
    (fun e => imageMass P.mass (candidateCoarseRecord f B c Γ s Y a w) e *
      (2 : ℝ)^(-pivotGainBits (intervalCap c Γ s Y)
        (Fintype.card (hiddenCoordinate e))))
    (fun e => mul_nonneg (by
      apply tsum_nonneg
      intro z
      split_ifs
      · exact P.nonneg z
      · exact le_refl 0)
      (Real.rpow_nonneg (by norm_num) _)) (fun x e => ?_)
  · intro e x
    exact h x e
  · have hc := hcode e x
    have hjoint : imageMass P.mass
        (fun z => ((fun d => modelWordCode B (ell Y) (recordModelSum B f ψ a w z d)),
          candidateCoarseRecord f B c Γ s Y a w z)) (x,e) =
        weightedEventMass P.mass {z | recordModelCodes B f ψ a w z=x ∧
          candidateCoarseRecord f B c Γ s Y a w z=e} := by
      unfold imageMass weightedEventMass
      apply tsum_congr
      intro z
      simp only [Set.indicator_apply,Set.mem_setOf_eq,Prod.mk.injEq]
      have hcodes : recordModelCodes B f ψ a w z =
          fun d => modelWordCode B (ell Y) (recordModelSum B f ψ a w z d) := rfl
      rw [hcodes]
    have hrecord : imageMass P.mass (candidateCoarseRecord f B c Γ s Y a w) e =
        weightedEventMass P.mass {z | candidateCoarseRecord f B c Γ s Y a w z=e} := by
      unfold imageMass weightedEventMass
      apply tsum_congr
      intro z
      simp only [Set.indicator_apply,Set.mem_setOf_eq]
      split_ifs <;> rfl
    rw [hjoint,hrecord]
    exact hc

/-- Paper: prop:positive (Proposition F.32), the final actual model-name
atom estimate through every sufficiently large real scale. The statement
is in the pushforward-law form needed by the entropy frame.
-/
theorem recordDigitAtomBoundEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) (f : ℕ → ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∃ hμ : 0 < poissonMean s Y,
      ∀ a : Fin (frameworkModulus (dilation s Y)), ∀ w : FullRecordValue B s Y,
      ∀ e : Offset (offsets B s Y) → Option ℕ,
      ∀ x : CandidateRow s Y → Fin (ell Y) → ℕ,
        imageMass (poissonReferenceProduct (I := Offset (offsets B s Y))
          (poissonMean s Y) hμ.le).mass
          (fun z => (recordModelNames B f ψ a w z,
            candidateCoarseRecord f B c Γ s Y a w z)) (x,e) ≤
        imageMass (poissonReferenceProduct (I := Offset (offsets B s Y))
          (poissonMean s Y) hμ.le).mass
          (candidateCoarseRecord f B c Γ s Y a w) e *
            (2 : ℝ)^(-pivotGainBits (intervalCap c Γ s Y)
              (Fintype.card (hiddenCoordinate e))) := by
  filter_upwards [recordCodeAtomBoundEventually hK hs hB f] with Y hY
  obtain ⟨hμ,hcode⟩ := hY
  exact ⟨hμ,fun a w => recordDigitAtomBoundOfCodes hB f ψ hμ a w (hcode a w)⟩

/-- Paper: prop:positive (Proposition F.32), the finite-source entropy is
unchanged when the true model word codes are recoded as digit names.
The rest and model vector may depend on the same source point.
-/
theorem recordModelNamesSampleEntropy {Ω : Type*}
    (S : LambertDigits.Averages.Sample Ω) {B : ℕ} (hB : 2 ≤ B)
    (f : ℕ → ℕ) (ψ : ℕ → ℤ) {s : ℕ → ℝ} {Y : ℝ}
    (a : Ω → Fin (frameworkModulus (dilation s Y)))
    (W : Ω → FullRecordValue B s Y) (Z : Ω → Offset (offsets B s Y) → ℕ) :
    S.H (fun ω => recordModelNames B f ψ (a ω) (W ω) (Z ω)) =
      S.H (fun ω => recordModelCodes B f ψ (a ω) (W ω) (Z ω)) :=
  model_digits_sample_entropy (by omega : 0 < B) (ell Y) S
    (fun ω d => recordModelSum B f ψ (a ω) (W ω) (Z ω) d)

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.recordCodeAtomBoundEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.recordDigitAtomBoundOfCodes
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.recordDigitAtomBoundEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.recordModelNamesSampleEntropy
