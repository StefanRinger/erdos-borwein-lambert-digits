import LambertDigits.Profiles.Adaptive.PositiveReadMask
import LambertDigits.Profiles.Adaptive.PositiveExcessSource
import LambertDigits.Profiles.Adaptive.PositiveSteepGeometry
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ArithmeticElementary

/-! # The genuine joint V/excess record on the actual AP source

Both coordinates are read once per offset on the exact divisibility mask.
The excess is evaluated at n+t, not independently at each row cofactor.
The row factor is a known quantity and is removed only when decoding.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy PositiveEntropy PositiveSource
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the actual omitted
large-prime count at an original source offset.
-/
def omittedOffsetValue (s : ℕ → ℝ) (Y : ℝ) (t : ℕ) (n : ℤ) : ℤ :=
  remainderCount (dilation s Y) (primeWindow s Y) (n.toNat+t)

/-- Paper: prop:positive (Proposition F.32), the actual shared
Omega-minus-omega value at the original source offset.
-/
def excessOffsetValue (t : ℕ) (n : ℤ) : ℤ := omegaExcess (n.toNat+t)

/-- Paper: prop:positive (Proposition F.32), the entire genuine
steep record as a fixed pair of masked finite vectors.
-/
def steepRestRecord (B : ℕ) (s : ℕ → ℝ) (Y : ℝ) (an : ReadPoint s Y) :=
  (maskedOffsetRecord (dilation s Y) (offsets B s Y) (omittedOffsetValue s Y) an,
   maskedOffsetRecord (dilation s Y) (offsets B s Y) excessOffsetValue an)

/-- Paper: prop:positive (Proposition F.32), the actual equal-AP
mean entropy of the complete steep remainder record.
-/
def steepRestAPMean (B : ℕ) (s : ℕ → ℝ) (Y : ℝ)
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y) : ℝ :=
  (1/(frameworkModulus (dilation s Y) : ℝ))*
    ∑ a : Fin (frameworkModulus (dilation s Y)),
      (progressionSample (sampleScale s Y) (frameworkModulus (dilation s Y)) a.val
        (framework_modulus_pos _) hN).H (fun n => steepRestRecord B s Y ⟨a,n⟩)

/-- Paper: prop:positive (Proposition F.32), positivity of the
actual AP-averaged steep record entropy.
-/
theorem steepRestAPMeanNonneg (B : ℕ) (s : ℕ → ℝ) (Y : ℝ)
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y) :
    0 ≤ steepRestAPMean B s Y hN := by
  apply mul_nonneg (by positivity)
  exact sum_nonneg fun a _ => Sample.H_nonneg _ _

/-- Paper: prop:positive (Proposition F.32), the complete finite
V/excess record budget. Its sole V-input is an actual source mean;
the actual excess moment is discharged in this theorem.
-/
theorem steepRestAPMeanBound (B : ℕ) (s : ℕ → ℝ) (Y : ℝ)
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    {C : ℝ}
    (hM : ∀ t ∈ offsets B s Y, (readSample s Y hN).mean
      (fun an => (remainderCount (dilation s Y) (primeWindow s Y) (an.2.toNat+t) : ℝ)) ≤ C)
    (hT : ∀ t ∈ offsets B s Y, (t : ℝ) ≤ sampleScale s Y) :
    steepRestAPMean B s Y hN ≤ ((offsets B s Y).card : ℝ)*
      (rareReadEntropyBound (LambertDigits.Arithmetic.Model.divisorDensity (dilation s Y)) C+
       rareReadEntropyBound (LambertDigits.Arithmetic.Model.divisorDensity (dilation s Y)) (6*(16*exp 9))) := by
  let D := dilation s Y
  let T := offsets B s Y
  let Q := frameworkModulus D
  let S (a : Fin Q) := progressionSample (sampleScale s Y) Q a.val (framework_modulus_pos D) hN
  let V := maskedOffsetRecord D T (omittedOffsetValue s Y)
  let E := maskedOffsetRecord D T excessOffsetValue
  have hV := maskedOffsetEntropyBound D T hN (omittedOffsetValue s Y) (C := C) (by
    intro t ht
    have h := hM t ht
    have habs (n : ℕ) : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg _ )
    simpa only [omittedOffsetValue, Int.cast_natCast, habs, readSample, D] using h)
  have hE := maskedOffsetEntropyBound D T hN excessOffsetValue (C := 6*(16*exp 9)) (by
    intro t ht
    exact shiftedMixtureExcessMeanBound (framework_modulus_pos _) hN t (hT t ht))
  have hadd : steepRestAPMean B s Y hN ≤
      (1/(Q : ℝ))*(∑ a : Fin Q, (S a).H (fun n => V ⟨a,n⟩))+
      (1/(Q : ℝ))*(∑ a : Fin Q, (S a).H (fun n => E ⟨a,n⟩)) := by
    change (1/(Q : ℝ))*(∑ a : Fin Q, (S a).H (fun n => (V ⟨a,n⟩,E ⟨a,n⟩))) ≤ _
    rw [← mul_add, ← sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_le_sum fun a _ => (S a).H_prod_le (fun n => V ⟨a,n⟩) (fun n => E ⟨a,n⟩)
  have htotal := hadd.trans (add_le_add hV hE)
  simpa only [mul_add] using htotal

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.steepRestAPMeanBound
