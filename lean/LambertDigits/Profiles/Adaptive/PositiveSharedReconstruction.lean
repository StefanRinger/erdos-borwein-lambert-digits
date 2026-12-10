import LambertDigits.Profiles.Adaptive.PositiveSteepRecords
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Arithmetic

/-! # Exact reconstruction from the once-per-offset shared values

The shared excess is Ω(n+t)-ω(n+t). A row subtracts its known Ω(d)
only while decoding. The genuine equality proves that no natural-number
truncation changes any actually observed value, including residue zero.
-/
noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Profiles.Adaptive.PositiveSource
open LambertDigits.Foundations.Entropy

/-- Paper: prop:positive (Proposition F.32), the row-specific
nonnegative remainder decoded from the shared V and excess values.
-/
def omegaRemainderFromShared (d gamma V E : ℕ) : ℕ :=
  V+gamma+E-ArithmeticFunction.cardFactors d

/-- Paper: prop:positive (Proposition F.32), exact Omega
reconstruction before fixing the source residue.
-/
theorem omegaFromSharedValues {D d m : ℕ} (P : Finset ℕ)
    (hd : 0 < d) (hdD : d ≤ D) (hm : 0 < m) (hP : ∀ p ∈ P, D < p) :
    ArithmeticFunction.cardFactors m = windowCount P (d*m)+
      omegaRemainderFromShared d (smallCount D (d*m))
        (remainderCount D P (d*m)) (omegaExcess (d*m)) := by
  have hwhole := omega_three_way_split D (d*m) P hP
  have hread := structure_omega P hd hdD hm hP
  have hle := distinctFactorsLeFactors m
  have hbalance := Nat.sub_add_cancel (distinctFactorsLeFactors (d*m))
  have hmul := ArithmeticFunction.cardFactors_mul hd.ne' hm.ne'
  unfold omegaRemainderFromShared omegaExcess
  omega

/-- Paper: prop:positive (Proposition F.32), a positive canonical
representative fixes the whole-number small-prime count even at residue zero.
-/
def fixedSmallCount (D a t : ℕ) : ℕ :=
  smallCount D (frameworkModulus D+a+t)

/-- Paper: prop:positive (Proposition F.32), the small count is
fixed on every actually observed positive source progression.
-/
theorem smallCountOnResidue {D n a t : ℕ} (hD : 1 ≤ D)
    (hpos : 0 < n+t) (hns : Nat.ModEq (frameworkModulus D) n a) :
    smallCount D (n+t) = fixedSmallCount D a t := by
  have hQ := framework_modulus_pos D
  have hrep : Nat.ModEq (frameworkModulus D) (frameworkModulus D+a+t) (a+t) := by
    simpa only [Nat.add_assoc,zero_add] using
      (Nat.modulus_modEq_zero (n := frameworkModulus D)).add_right (a+t)
  apply small_count_constant_framework_modulus
    (d := 1) (by decide) hD hpos (by omega)
  simpa only [one_mul] using (hns.add_right t).trans hrep.symm

/-- Paper: prop:positive (Proposition F.32), every Omega row
reads the same shared original offset record and subtracts only known data.
-/
theorem omegaReadFromSharedValues {D d m n a t : ℕ} (P : Finset ℕ)
    (hd : 0 < d) (hdD : d ≤ D) (hm : 0 < m) (hP : ∀ p ∈ P, D < p)
    (hsite : d*m = n+t) (hns : Nat.ModEq (frameworkModulus D) n a) :
    ArithmeticFunction.cardFactors m = windowCount P (n+t)+
      omegaRemainderFromShared d (fixedSmallCount D a t)
        (remainderCount D P (n+t)) (omegaExcess (n+t)) := by
  have h := omegaFromSharedValues P hd hdD hm hP
  rw [hsite] at h
  have hp : 0 < n+t := by rw [← hsite]; exact Nat.mul_pos hd hm
  rwa [smallCountOnResidue (by omega) hp hns] at h

/-- Paper: prop:positive (Proposition F.32), the distinct-factor
case needs only the shared V value and its fixed cofactor small count.
-/
theorem distinctReadFromSharedValue {D d m m' : ℕ} (P : Finset ℕ)
    (hd : 0 < d) (hdD : d ≤ D) (hm : 0 < m) (hm' : 0 < m')
    (hP : ∀ p ∈ P, D < p)
    (hmod : Nat.ModEq (frameworkModulus D) (d*m) (d*m')) :
    ArithmeticFunction.cardDistinctFactors m = windowCount P (d*m)+
      (remainderCount D P (d*m)+smallCount D m') := by
  have h := structure_omega P hd hdD hm hP
  rw [small_count_constant_framework_modulus hd hdD hm hm' hmod] at h
  simpa only [Nat.add_assoc] using h

end LambertDigits.Profiles.Adaptive.PositiveSource
#print axioms LambertDigits.Profiles.Adaptive.PositiveSource.omegaReadFromSharedValues
#print axioms LambertDigits.Profiles.Adaptive.PositiveSource.distinctReadFromSharedValue
