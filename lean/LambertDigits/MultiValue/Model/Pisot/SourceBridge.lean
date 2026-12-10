import LambertDigits.MultiValue.Model.Pisot.ForwardProjection
import LambertDigits.MultiValue.Model.Pisot.RemainderSource
import LambertDigits.MultiValue.Model.Exponential.RowCoupling

/-! # The same original AP marginal in the forward and bilateral couplings -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.MultiValue.Model.Exponential
open scoped Classical

namespace LambertDigits.MultiValue.Model.Pisot

/-- the actual signed-source gain and exact coupling transport.
-/
theorem multiplicative_arithmetic_data_source_weight {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD d Y))) :
    (multiplicativeArithmeticData d theta pivot).sourceWeight Y s.val =
      uniformMass (residueClassesSample (multiplicativeN d Y)
        (frameworkModulus (multiplicativeD d Y)) s) := by
  rw [← LambertDigits.Examples.Poisson.sieve_sample_eq_framework_sample, ModelComparison.probe_eq_apClass]
  funext n
  simp only [ModelData.sourceWeight, ModelData.scale,
    multiplicativeArithmeticData, multiplicativeN, uniformMass, one_div]
  rfl

/-- the actual signed-source gain and exact coupling transport.
-/
theorem multiplicative_couplings_equal_source_marginal {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD d Y)))
    (hK : Nonempty (multiplicativeCoupling d Y s))
    (hN : 2 * frameworkModulus (multiplicativeD d Y) ≤ multiplicativeN d Y) :
    weightedPushforward ((multiplicativeArithmeticData d theta pivot).coupling
        Y s.val) Prod.fst =
      imageMass (multiplicativeMassNat d Y s)
        (multiplicativeSourceNat d Y s) := by
  rw [multiplicative_source_nat_uniform d Y s hK,
    ← multiplicative_arithmetic_data_source_weight d theta pivot Y s]
  funext n
  exact ModelData.coupling_first_marginal _ Y s.val (framework_modulus_pos _) hN n

end LambertDigits.MultiValue.Model.Pisot

#print axioms LambertDigits.MultiValue.Model.Pisot.multiplicative_couplings_equal_source_marginal
