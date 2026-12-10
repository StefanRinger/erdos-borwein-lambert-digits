import LambertDigits.Profiles.Adaptive.PositiveArithmeticRead
import LambertDigits.Profiles.Adaptive.PositiveCouplingEvents
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ResidueClassesPositions

/-! # Exact transfer between the two representations of an AP source -/

noncomputable section
open Finset Real
open scoped Classical BigOperators

namespace LambertDigits.Profiles.Adaptive.PositiveSource
open LambertDigits.Averages LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

/-- Paper: prop:positive (Proposition F.32), the coupling and frame
use exactly the same natural arithmetic progression.
-/
theorem couplingProbeEqFrameProbe (N : ℝ) (Q : ℕ) (a : Fin Q) :
    probe N Q a = residueClassesSample N Q a := by
  ext n
  simp only [probe,initialClass,sample,residueClassesSample,positions,mem_filter,
    Nat.ModEq,Nat.mod_eq_of_lt a.isLt]

/-- Paper: prop:positive (Proposition F.32), the genuine natural AP
and its integer representation have identical means of every observable.
-/
theorem naturalProgressionMean {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2*(Q : ℝ) ≤ N) (a : Fin Q)
    (hS : (probe N Q a).Nonempty) (F : ℕ → ℝ) :
    (Sample.uniformOn (probe N Q a) hS).mean F =
      (progressionSample N Q a.val hQ hN).mean (fun z => F z.toNat) := by
  have hN0 : 0 ≤ N := by
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
    linarith
  have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := Nat.cast_injective
  simp only [progressionSample,Sample.mean,Sample.uniformOn]
  rw [← residue_classes_sample_int_image hN0 hQ a,← couplingProbeEqFrameProbe,
    card_image_of_injective _ hinj,sum_image (fun _ _ _ _ h => hinj h)]
  simp only [Int.toNat_natCast]

/-- Paper: prop:positive (Proposition F.32), every event is transported
exactly between the natural coupling source and the integer AP sample.
-/
theorem naturalProgressionEvent {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2*(Q : ℝ) ≤ N) (a : Fin Q)
    (hS : (probe N Q a).Nonempty) (E : ℕ → Prop) :
    sampleEvent (Sample.uniformOn (probe N Q a) hS) E =
      sampleEvent (progressionSample N Q a.val hQ hN) (fun z => E z.toNat) :=
  naturalProgressionMean hQ hN a hS (fun n => if E n then 1 else 0)

/-- Paper: prop:positive (Proposition F.32), uniform component means
remain uniform after the actual equal-weight residue mixture.
-/
theorem progressionMixtureMeanBound {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2*(Q : ℝ) ≤ N)
    (F : (Σ _a : Fin Q, ℤ) → ℝ) (M : ℝ)
    (hF : ∀ a : Fin Q,
      (progressionSample N Q a.val hQ hN).mean (fun z => F ⟨a,z⟩) ≤ M) :
    (progressionMixture N Q hQ hN).mean F ≤ M := by
  rw [progressionMixture,Sample.mixture_mean]
  calc
    _ ≤ ∑ a : Fin Q, (1/(Q : ℝ))*M := by
      apply sum_le_sum
      intro a _
      simp only [Sample.uniformOn,card_univ,Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (hF a) (by positivity)
    _ = M := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
      field_simp

/-- Paper: prop:positive (Proposition F.32), the same uniform event
bound holds on the actual residue mixture, for residue-dependent events.
-/
theorem progressionMixtureEventBound {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2*(Q : ℝ) ≤ N)
    (E : (Σ _a : Fin Q, ℤ) → Prop) (M : ℝ)
    (hE : ∀ a : Fin Q,
      sampleEvent (progressionSample N Q a.val hQ hN) (fun z => E ⟨a,z⟩) ≤ M) :
    sampleEvent (progressionMixture N Q hQ hN) E ≤ M :=
  progressionMixtureMeanBound hQ hN (fun an => if E an then 1 else 0) M hE

end LambertDigits.Profiles.Adaptive.PositiveSource

#print axioms LambertDigits.Profiles.Adaptive.PositiveSource.naturalProgressionMean
#print axioms LambertDigits.Profiles.Adaptive.PositiveSource.progressionMixtureEventBound
