import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.Names

/-! # The literal framework data of the binary omega example

All fields use the same source, the same genuine counts, the same
Poisson model, the same single remainder record, and the same arithmetic
rows. This definition alone does not assert any framework hypothesis;
the corresponding verifications are collected separately.
-/

noncomputable section
open scoped Classical BigOperators

namespace LambertDigits.Examples.Poisson
open LambertDigits.Foundations.Entropy LambertDigits.Foundations.Entropy.ExampleParameters

/-- One concrete scale, including the genuine common count coupling. -/
def omegaFrameworkScale (Y : ℝ) : FrameworkScale PUnit.{1} where
  D := D Y
  ell := ell Y
  p := omegaMass Y
  source := omegaSource Y
  Z := omegaZ Y
  zStar := omegaZStar Y
  W := omegaW Y
  restAlphabet := omegaRestAlphabet Y
  modelName := omegaModelName Y
  eta := omegaEta Y
  gain := omegaGain Y

/-- Proposition with exactly the data prescribed.
-/
def omegaFrameworkData : FrameworkData PUnit.{1} where
  a := fun _ => LambertDigits.Digits.Foundation.BinaryObstruction.digitAt 2
    (∑' n : ℕ, (ArithmeticFunction.cardDistinctFactors n : ℝ) / (2 : ℝ)^n)
  K := fun r => 2^r
  alphabet := fun r _ => Fintype.piFinset (fun _ : Fin r => Finset.range 2)
  scale := omegaFrameworkScale
  h := Real.logb 2 2
  error := fun Y => 4 / lambda Y ^ 4
  gainError := fun Y => 1 - gainAssemblyFactor Y

@[simp] theorem omega_framework_data_digits (θ : PUnit.{1}) :
    omegaFrameworkData.a θ = LambertDigits.Digits.Foundation.BinaryObstruction.digitAt 2
      (∑' n : ℕ, (ArithmeticFunction.cardDistinctFactors n : ℝ) / (2 : ℝ)^n) := rfl

@[simp] theorem omega_framework_data_capacity :
    omegaFrameworkData.h = Real.logb 2 2 := rfl

#print omegaFrameworkData
#print axioms omegaFrameworkData
#print axioms omega_framework_data_digits
#print axioms omega_framework_data_capacity

end LambertDigits.Examples.Poisson
