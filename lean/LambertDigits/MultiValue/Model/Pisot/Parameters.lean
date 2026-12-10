import LambertDigits.MultiValue.Model.Pisot.GrowthRescale
import LambertDigits.MultiValue.Model.WindowMass
import LambertDigits.Normality.Divergence.Pisot.Parameters

/-!
# Literal signed parameters for several active values

The signed window depends only on the union of active prime classes and
the growth constant. Each color retains its own actual Poisson mean.
-/
noncomputable section
open Finset Filter Real LambertDigits.Foundations.Entropy
open scoped Classical Topology BigOperators

namespace LambertDigits.MultiValue.Model.Pisot
variable {rank : ℕ} {a : Fin rank → ℕ}

abbrev multiplicativeLambda (d : MultiValueData a) :=
  LambertDigits.Normality.Divergence.Pisot.multiplicativeLambda d.majorantModel
abbrev multiplicativeNu (d : MultiValueData a) :=
  LambertDigits.Normality.Divergence.Pisot.multiplicativeNu d.majorantModel
abbrev multiplicativeD (d : MultiValueData a) :=
  LambertDigits.Normality.Divergence.Pisot.multiplicativeD d.majorantModel
abbrev multiplicativeN (d : MultiValueData a) :=
  LambertDigits.Normality.Divergence.Pisot.multiplicativeN d.majorantModel
abbrev multiplicativeEll (d : MultiValueData a) :=
  LambertDigits.Normality.Divergence.Pisot.multiplicativeEll d.majorantModel
abbrev multiplicativeH (d : MultiValueData a) :=
  LambertDigits.Normality.Divergence.Pisot.multiplicativeH d.majorantModel
abbrev multiplicativeLPrime (d : MultiValueData a) :=
  LambertDigits.Normality.Divergence.Pisot.multiplicativeLPrime d.majorantModel
abbrev multiplicativePrimes (d : MultiValueData a) :=
  LambertDigits.Normality.Divergence.Pisot.multiplicativePrimes d.majorantModel
abbrev multiplicativeShifts (d : MultiValueData a) :=
  LambertDigits.Normality.Divergence.Pisot.multiplicativeShifts d.majorantModel

/-- all primes of one class in the common window.
-/
abbrev multiplicativeClassPrimes (d : MultiValueData a) (Y : ℕ) (b : Fin rank) :=
  d.classWindowPrimes (Y : ℝ) b

/-- the actual mean of each original prime class.
-/
abbrev multiplicativeModelMass (d : MultiValueData a) (Y : ℕ) (b : Fin rank) :=
  d.classWindowMass (Y : ℝ) b

/-- the unique original class of a signed-model prime.
-/
def multiplicativePrimeColor (d : MultiValueData a) (Y : ℕ)
    (p : ↥(multiplicativePrimes d Y)) : Fin rank :=
  Classical.choose (d.mem_activeWindowPrimes_active p.property)

/-- each chosen color contains its prime.
-/
theorem multiplicative_prime_color_mem (d : MultiValueData a) (Y : ℕ)
    (p : ↥(multiplicativePrimes d Y)) :
    p.val ∈ d.P (multiplicativePrimeColor d Y p) :=
  Classical.choose_spec (d.mem_activeWindowPrimes_active p.property)

/-- disjoint classes determine the exact prime color.
-/
theorem multiplicative_prime_color_eq_iff (d : MultiValueData a) (Y : ℕ)
    (p : ↥(multiplicativePrimes d Y)) (b : Fin rank) :
    b = multiplicativePrimeColor d Y p ↔ p.val ∈ d.P b := by
  constructor
  · intro h
    rw [h]
    exact multiplicative_prime_color_mem d Y p
  · intro hp
    exact d.class_unique hp (multiplicative_prime_color_mem d Y p)

/-- every signed-source class mean is nonnegative.
-/
theorem multiplicative_model_mass_nonneg (d : MultiValueData a) (Y : ℕ)
    (b : Fin rank) : 0 ≤ multiplicativeModelMass d Y b :=
  d.classWindowMass_nonneg Y b

end LambertDigits.MultiValue.Model.Pisot
