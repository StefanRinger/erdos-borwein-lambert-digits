import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticProjection
import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticRemainderSource
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RowsCoupling

/-! # The same original AP marginal in the forward and bilateral couplings -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical

namespace LambertDigits.Pisot.Transfer

theorem multiplicative_arithmetic_data_source_weight {a : ℕ} (d : MStarData a)
    (eta c : ℝ) (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d eta c)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD Y))) :
    (multiplicativeArithmeticData d eta c theta pivot).sourceWeight Y s.val =
      uniformMass (residueClassesSample (multiplicativeN Y)
        (frameworkModulus (multiplicativeD Y)) s) := by
  rw [← LambertDigits.Examples.Poisson.sieve_sample_eq_framework_sample, ModelComparison.probe_eq_apClass]
  funext n
  simp only [ExponentialData.sourceWeight, ExponentialData.scale,
    multiplicativeArithmeticData, multiplicativeN, uniformMass, one_div]

theorem multiplicative_couplings_equal_source_marginal {a : ℕ} (d : MStarData a)
    (eta c : ℝ) (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d eta c)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD Y)))
    (hK : Nonempty (multiplicativeCoupling d eta c Y s))
    (hN : 2 * frameworkModulus (multiplicativeD Y) ≤ multiplicativeN Y) :
    weightedPushforward ((multiplicativeArithmeticData d eta c theta pivot).coupling
        Y s.val) Prod.fst =
      imageMass (multiplicativeMassNat d eta c Y s)
        (multiplicativeSourceNat eta c Y s) := by
  rw [multiplicative_source_nat_uniform d eta c Y s hK,
    ← multiplicative_arithmetic_data_source_weight d eta c theta pivot Y s]
  funext n
  exact ExponentialData.coupling_first_marginal _ Y s.val (framework_modulus_pos _) hN n

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.multiplicative_arithmetic_data_source_weight
#print axioms LambertDigits.Pisot.Transfer.multiplicative_couplings_equal_source_marginal
