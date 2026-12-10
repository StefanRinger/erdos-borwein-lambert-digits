import LambertDigits.Rates.Pisot.Arithmetic.ForwardProjection
import LambertDigits.Rates.Pisot.Arithmetic.RemainderSource
import LambertDigits.Normality.Divergence.Exponential.RowCoupling

/-! # The same original AP marginal in the forward and bilateral couplings -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Normality.Divergence (MStarDataDiv)
open scoped Classical

namespace LambertDigits.Rates.Pisot.Arithmetic

/-- Exact gain transport on the genuine optimized signed source. -/
theorem multiplicative_arithmetic_data_source_weight {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d padding)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD d padding Y))) :
    (multiplicativeArithmeticData d padding theta pivot).sourceWeight Y s.val =
      uniformMass (residueClassesSample (multiplicativeN d padding Y)
        (frameworkModulus (multiplicativeD d padding Y)) s) := by
  rw [← LambertDigits.Examples.Poisson.sieve_sample_eq_framework_sample, ModelComparison.probe_eq_apClass]
  funext n
  simp only [ModelData.sourceWeight, ModelData.scale,
    multiplicativeArithmeticData, multiplicativeN, uniformMass, one_div]
  rfl

/-- Exact gain transport on the genuine optimized signed source. -/
theorem multiplicative_couplings_equal_source_marginal {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d padding)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD d padding Y)))
    (hK : Nonempty (multiplicativeCoupling d padding Y s))
    (hN : 2 * frameworkModulus (multiplicativeD d padding Y) ≤ multiplicativeN d padding Y) :
    weightedPushforward ((multiplicativeArithmeticData d padding theta pivot).coupling
        Y s.val) Prod.fst =
      imageMass (multiplicativeMassNat d padding Y s)
        (multiplicativeSourceNat d padding Y s) := by
  rw [multiplicative_source_nat_uniform d padding Y s hK,
    ← multiplicative_arithmetic_data_source_weight d padding theta pivot Y s]
  funext n
  exact ModelData.coupling_first_marginal _ Y s.val (framework_modulus_pos _) hN n

end LambertDigits.Rates.Pisot.Arithmetic

#check LambertDigits.Rates.Pisot.Arithmetic.multiplicative_arithmetic_data_source_weight
#print axioms LambertDigits.Rates.Pisot.Arithmetic.multiplicative_arithmetic_data_source_weight

#check LambertDigits.Rates.Pisot.Arithmetic.multiplicative_couplings_equal_source_marginal
#print axioms LambertDigits.Rates.Pisot.Arithmetic.multiplicative_couplings_equal_source_marginal
