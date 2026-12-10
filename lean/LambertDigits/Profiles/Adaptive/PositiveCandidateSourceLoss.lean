import LambertDigits.Profiles.Adaptive.PositiveCandidateLossRates
import LambertDigits.Profiles.Adaptive.PositiveReadEvents

/-! # Actual candidate-loss events on the common arithmetic/Poisson source -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveCoverage
open LambertDigits.Averages

/-- Paper: prop:positive (Proposition F.32), finite Markov on the actual source, including dependent observables.
-/
theorem sampleMarkov {ι : Type*} (S : Sample ι) (V : ι → ℝ)
    (hV : ∀ i ∈ S.s, 0 ≤ V i) {a M : ℝ} (ha : 0 < a) (hM : S.mean V ≤ M) :
    sampleEvent S (fun i => a < V i) ≤ M/a := by
  calc
    _ ≤ S.mean (fun i => (1/a)*V i) := by
      apply S.mean_mono
      intro i hi
      by_cases h : a < V i
      · simp only [if_pos h]
        rw [one_div,mul_comm,← div_eq_mul_inv]
        exact (one_le_div ha).mpr h.le
      · simp only [if_neg h]
        exact mul_nonneg (by positivity) (hV i hi)
    _ = (1/a)*S.mean V := S.mean_const_mul _ _
    _ ≤ (1/a)*M := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = M/a := by ring
end LambertDigits.Profiles.Adaptive.PositiveCoverage

namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy PositiveSource PositiveCoverage LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

/-- Paper: prop:positive (Proposition F.32), the actual arithmetic bad event of one original candidate.
-/
def candidateSourceBad (s : ℕ → ℝ) (Y : ℝ) (t n : ℕ) : Prop :=
  sqrt (poissonMean s Y) < (remainderCount (dilation s Y) (primeWindow s Y) (n+t) : ℝ) ∨
    largePrimeSquare (dilation s Y) t n

/-- Paper: prop:positive (Proposition F.32), the true bad event is uniformly small in every original AP, for every field coordinate.
-/
theorem candidateSourceBadAPEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, ∃ hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y,
      ∀ a : Fin (frameworkModulus (dilation s Y)), ∀ t ∈ offsets B s Y,
        sampleEvent (naturalAPSample (sampleScale s Y) (frameworkModulus (dilation s Y)) a
          (framework_modulus_pos _) hN) (candidateSourceBad s Y t) ≤ candidateRestLoss s Y := by
  filter_upwards [remainderAPMeanEventually hK hs,squareExceptionAPEventually hK hs hB,
    offsetsLeScaleEventually s hB,(poissonMeanTendsto hK hs).eventually_gt_atTop 0]
    with Y hV hsq hoff hmu
  obtain ⟨hN,hV⟩ := hV
  obtain ⟨hN',hsq⟩ := hsq
  refine ⟨hN,?_⟩
  intro a t ht
  have hv := sampleMarkov
    (naturalAPSample (sampleScale s Y) (frameworkModulus (dilation s Y)) a (framework_modulus_pos _) hN)
    (fun n => (remainderCount (dilation s Y) (primeWindow s Y) (n+t) : ℝ))
    (fun n _ => Nat.cast_nonneg _) (sqrt_pos.mpr hmu) (hV a t (hoff t ht))
  exact (sampleEventOr _ _ _).trans (add_le_add hv (hsq a t ht))

/-- Paper: prop:positive (Proposition F.32), the same uniform bound holds on every actual full counter coupling.
-/
theorem candidateSourceBadCouplingEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, ∀ a : Fin (frameworkModulus (dilation s Y)),
      ∀ C : ArithmeticCoupling (sampleScale s Y) (lambda Y)
        (frameworkModulus (dilation s Y)) (offsets B s Y) (primeWindow s Y) a,
      ∀ t ∈ offsets B s Y,
        C.law.eventMass (fun nz => candidateSourceBad s Y t nz.1) ≤ candidateRestLoss s Y := by
  filter_upwards [candidateSourceBadAPEventually hK hs hB] with Y h
  obtain ⟨hN,h⟩ := h
  intro a C t ht
  have hS : (probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a).Nonempty :=
    initial_class_nonempty (framework_modulus_pos _) hN
  rw [C.sourceEvent hS]
  simpa only [sampleEvent,naturalAPSample,couplingProbeEqFrameProbe] using h a t ht

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.candidateSourceBadCouplingEventually
