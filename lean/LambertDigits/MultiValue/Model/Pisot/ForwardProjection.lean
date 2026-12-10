import LambertDigits.MultiValue.Model.Pisot.ArithmeticData
import LambertDigits.MultiValue.Model.Pisot.CountIdentity
import LambertDigits.Normality.Divergence.Pisot.ForwardProjection
import LambertDigits.Arithmetic.Model.ModelOffsetTransport

/-! This is an exact marginal of the full signed source, not a claim
that two separately chosen maximal couplings are equal. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Arithmetic.Model.ModelImport LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Pisot (poisson_product_injective_projection)
open scoped Classical BigOperators

namespace LambertDigits.MultiValue.Model.Pisot

/-- Exact forward projection of the full signed arithmetic and Poisson fields.
-/
theorem multiplicative_reference_poisson_product {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (Y : ℕ) :
    (multiplicativeReference d Y).mass =
      poissonProductWeight (fun tb : ↥(multiplicativeShifts d Y) × Fin rank =>
        multiplicativeModelMass d Y tb.2) := rfl

/-- Exact forward projection of the full signed arithmetic and Poisson fields.
-/
theorem multiplicative_forward_projection_marginal {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d)
    (Y : ℕ) :
    weightedPushforward (multiplicativeReference d Y).mass
      (multiplicativeForwardProjection d Y) =
        (multiplicativeArithmeticData d theta pivot).reference Y := by
  funext x
  rw [multiplicative_reference_poisson_product]
  change weightedPushforward _
    (fun (z : multiplicativeField d Y) (tb : multiplicativeForwardOffset d Y × Fin rank) =>
      z (multiplicativeForwardIndex d Y tb.1, tb.2)) x = _
  have hinj : Function.Injective
      (fun tb : multiplicativeForwardOffset d Y × Fin rank =>
        (multiplicativeForwardIndex d Y tb.1, tb.2)) := by
    intro x y he
    exact Prod.ext
      (multiplicative_forward_index_injective d Y (congrArg Prod.fst he))
      (congrArg (fun z : ↥(multiplicativeShifts d Y) × Fin rank => z.2) he)
  rw [poisson_product_injective_projection _ hinj
    (fun tb => multiplicative_model_mass_nonneg d Y tb.2)]
  simp only [ModelData.reference, multiplicative_arithmetic_data_mean]
  rfl

/-- Exact forward projection of the full signed arithmetic and Poisson fields.
-/
theorem multiplicative_forward_projection_actual_count {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d)
    (Y n : ℕ) :
    multiplicativeForwardProjection d Y (multiplicativeActualCount d Y n) =
      (multiplicativeArithmeticData d theta pivot).counts Y n := by
  funext tb
  change multiplicativeActualCount d Y n
    (multiplicativeForwardIndex d Y tb.1, tb.2) = _
  rw [multiplicative_actual_count_eq_filter]
  simp only [multiplicativeForwardIndex, ModelData.counts,
    multiplicative_arithmetic_data_primes]
  congr 1
  apply filter_congr
  intro p hp
  exact (nat_dvd_add_iff_int_dvd_add p n tb.1.val).symm

/-- Exact forward projection of the full signed arithmetic and Poisson fields.
-/
theorem multiplicative_source_nat_forward_marginal {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD d Y)))
    (hK : Nonempty (multiplicativeCoupling d Y s)) :
    weightedPushforward (multiplicativeMassNat d Y s)
      (fun omega => multiplicativeForwardProjection d Y
        ((multiplicativeSourcesCode d Y).decode omega).2) =
      (multiplicativeArithmeticData d theta pivot).reference Y := by
  rw [← image_mass_eq_weighted_pushforward]
  rw [← image_mass_composition (multiplicative_mass_nat_has_sum d Y s).summable]
  rw [multiplicative_source_nat_model_marginal d Y s hK]
  rw [image_mass_eq_weighted_pushforward]
  exact multiplicative_forward_projection_marginal d theta pivot Y

#print axioms poisson_product_injective_projection
#print axioms multiplicative_source_nat_forward_marginal

end LambertDigits.MultiValue.Model.Pisot
