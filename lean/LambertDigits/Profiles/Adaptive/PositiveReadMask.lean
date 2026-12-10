import LambertDigits.Profiles.Adaptive.PositiveRareReading
import LambertDigits.Profiles.Adaptive.PositiveDivisorRate
import LambertDigits.Profiles.Adaptive.PositiveArithmeticRead
import LambertDigits.Foundations.Entropy.FrameworkParameter

/-! # The literal once-per-offset read mask

The mask depends only on the source residue. All coordinates use a fixed
finite type and an Option value, so a coordinate is stored once even when
several rows read it. Extra mask coordinates can later be projected away.
-/
noncomputable section
open Finset Real Filter
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveEntropy
open LambertDigits.Averages LambertDigits.Foundations.Entropy

/-- Paper: prop:positive (Proposition F.32), the actual uniform outer
source in the equal-weight residue mixture.
-/
def readClassSample (D : ℕ) : Sample (Fin (frameworkModulus D)) :=
  Sample.uniformOn univ ⟨⟨0, framework_modulus_pos D⟩, mem_univ _⟩

/-- Paper: prop:positive (Proposition F.32), the actual divisibility
mask, independent of the value read at the offset.
-/
def readPredicate (D t : ℕ) (a : Fin (frameworkModulus D)) : Prop :=
  ∃ d ∈ Ioc (D/2) D, d ∣ a.val+t

/-- Paper: prop:positive (Proposition F.32), the actual read mass is
exactly the existing divisor density at every numerical offset.
-/
theorem readMaskMass (D t : ℕ) :
    eventMass (readClassSample D) (readPredicate D t) = LambertDigits.Arithmetic.Model.divisorDensity D := by
  have h := LambertDigits.Arithmetic.Model.fin_mean_divisor_support
    (framework_modulus_pos D) (dvd_mul_right (LambertDigits.Arithmetic.Model.divisorModulus D) _) t
  simpa only [eventMass, readClassSample, readPredicate, Sample.uniformOn,
    card_univ, Fintype.card_fin, sum_filter, one_div, mul_ite, mul_one, mul_zero] using h

/-- Paper: prop:positive (Proposition F.32), a fixed finite record
type stores each actual read offset only once.
-/
def maskedOffsetRecord (D : ℕ) (T : Finset ℕ) (X : ℕ → ℤ → ℤ)
    (an : Σ _a : Fin (frameworkModulus D), ℤ) (j : Fin T.card) : Option ℤ :=
  if readPredicate D (T.equivFin.symm j).val an.1 then
    some (X (T.equivFin.symm j).val an.2) else none

/-- Paper: prop:positive (Proposition F.32), the entire genuine
masked record is bounded on the same AP mixture as its actual moments.
-/
theorem maskedOffsetEntropyBound (D : ℕ) (T : Finset ℕ) {N C : ℝ}
    (hN : 2*(frameworkModulus D : ℝ) ≤ N) (X : ℕ → ℤ → ℤ)
    (hM : ∀ t ∈ T, (progressionMixture N (frameworkModulus D) (framework_modulus_pos _) hN).mean
      (fun an => |(X t an.2 : ℝ)|) ≤ C) :
    (1/(frameworkModulus D : ℝ)) *
      (∑ a : Fin (frameworkModulus D),
        (progressionSample N (frameworkModulus D) a.val (framework_modulus_pos _) hN).H
          (fun n => maskedOffsetRecord D T X ⟨a,n⟩)) ≤
      (T.card : ℝ)*rareReadEntropyBound (LambertDigits.Arithmetic.Model.divisorDensity D) C := by
  let Q := readClassSample D
  let S (a : Fin (frameworkModulus D)) :=
    progressionSample N (frameworkModulus D) a.val (framework_modulus_pos _) hN
  let reading (j : Fin T.card) := readPredicate D (T.equivFin.symm j).val
  let values (an : Σ _a : Fin (frameworkModulus D), ℤ) (j : Fin T.card) :=
    X (T.equivFin.symm j).val an.2
  have h := rareVectorEntropyBound Q S reading values
    (fun j => readMaskMass D (T.equivFin.symm j).val)
    (fun j => hM _ (T.equivFin.symm j).property)
  change (∑ a ∈ Q.s, Q.w a*(S a).H
    (fun n => maskedOffsetRecord D T X ⟨a,n⟩)) ≤ _ at h
  simpa only [Q, S, readClassSample, Sample.uniformOn, card_univ,
    Fintype.card_fin, ← mul_sum] using h

end LambertDigits.Profiles.Adaptive.PositiveEntropy
#print axioms LambertDigits.Profiles.Adaptive.PositiveEntropy.readMaskMass
#print axioms LambertDigits.Profiles.Adaptive.PositiveEntropy.maskedOffsetEntropyBound
