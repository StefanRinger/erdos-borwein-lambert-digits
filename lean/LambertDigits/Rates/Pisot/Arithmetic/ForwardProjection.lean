import LambertDigits.Rates.Pisot.Arithmetic.ArithmeticData
import LambertDigits.Arithmetic.Model.ModelOffsetTransport
import LambertDigits.Normality.Divergence.Pisot.ForwardProjection

/-! This is an exact marginal of the full signed source, not a claim
that two separately chosen maximal couplings are equal. -/
noncomputable section
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Pisot
set_option backward.isDefEq.respectTransparency false
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Normality.Divergence.Exponential
open scoped Classical BigOperators

namespace LambertDigits.Rates.Pisot.Arithmetic

/-- Exact forward projection of the full signed arithmetic and Poisson fields. -/
theorem multiplicative_reference_poisson_product {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (Y : ℕ) :
    (multiplicativeReference d padding Y).mass =
      poissonProductWeight (fun _ : ↥(multiplicativeShifts d padding Y) =>
        multiplicativeModelMass d padding Y) := rfl

/-- Exact forward projection of the full signed arithmetic and Poisson fields. -/
theorem multiplicative_forward_projection_marginal {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d padding)
    (Y : ℕ) :
    weightedPushforward (multiplicativeReference d padding Y).mass
      (multiplicativeForwardProjection d padding Y) =
        (multiplicativeArithmeticData d padding theta pivot).reference Y := by
  funext x
  rw [multiplicative_reference_poisson_product]
  change weightedPushforward _
    (fun (z : multiplicativeField d padding Y) (t : multiplicativeForwardOffset d padding Y) =>
      z (multiplicativeForwardIndex d padding Y t)) x = _
  rw [poisson_product_injective_projection _ (multiplicative_forward_index_injective d padding Y)
    (fun _ => multiplicative_model_mass_nonneg d padding Y)]
  simp only [ModelData.reference, multiplicative_arithmetic_data_mean]
  rfl

/-- Exact forward projection of the full signed arithmetic and Poisson fields. -/
theorem multiplicative_forward_projection_actual_count {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d padding)
    (Y n : ℕ) :
    multiplicativeForwardProjection d padding Y (multiplicativeActualCount d padding Y n) =
      (multiplicativeArithmeticData d padding theta pivot).counts Y n := by
  funext t
  simp only [multiplicativeForwardProjection, multiplicativeActualCount,
    fullCount, multiplicativeForwardIndex, ModelData.counts,
    multiplicative_arithmetic_data_primes]
  congr 1
  apply filter_congr
  intro p hp
  exact (nat_dvd_add_iff_int_dvd_add p n t.val).symm

/-- Exact forward projection of the full signed arithmetic and Poisson fields. -/
theorem multiplicative_source_nat_forward_marginal {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d padding)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD d padding Y)))
    (hK : Nonempty (multiplicativeCoupling d padding Y s)) :
    weightedPushforward (multiplicativeMassNat d padding Y s)
      (fun omega => multiplicativeForwardProjection d padding Y
        ((multiplicativeSourcesCode d padding Y).decode omega).2) =
      (multiplicativeArithmeticData d padding theta pivot).reference Y := by
  rw [← image_mass_eq_weighted_pushforward]
  rw [← image_mass_composition (multiplicative_mass_nat_has_sum d padding Y s).summable]
  rw [multiplicative_source_nat_model_marginal d padding Y s hK]
  rw [image_mass_eq_weighted_pushforward]
  exact multiplicative_forward_projection_marginal d padding theta pivot Y

#print axioms poisson_product_injective_projection
#print axioms multiplicative_source_nat_forward_marginal

end LambertDigits.Rates.Pisot.Arithmetic
