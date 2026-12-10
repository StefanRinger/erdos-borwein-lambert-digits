import LambertDigits.Normality.Divergence.Pisot.ArithmeticData
import LambertDigits.Arithmetic.Model.ModelOffsetTransport

/-! This is an exact marginal of the full signed source, not a claim
that two separately chosen maximal couplings are equal. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Normality.Divergence.Exponential
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence.Pisot

/-- Paper: thm:J (Theorem 7.1), exact forward projection of the full signed arithmetic and Poisson fields. -/
theorem poisson_product_injective_projection {I J : Type*} [Fintype I] [Fintype J]
    (e : J → I) (he : Function.Injective e) {mu : I → ℝ} (hmu : ∀ i, 0 ≤ mu i)
    (y : J → ℕ) :
    weightedPushforward (poissonProductWeight mu) (fun x j => x (e j)) y =
      poissonProductWeight (fun j => mu (e j)) y := by
  let S : Finset I := univ.image e
  let E : I → Set ℕ := fun i => {n | ∀ j, e j = i → n = y j}
  have hE (j : J) : E (e j) = {y j} := by
    ext n
    simp only [E, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      exact h j rfl
    · intro hn k hk
      have hj := he hk
      subst k
      exact hn
  have hset : {x : I → ℕ | ∀ i ∈ S, x i ∈ E i} =
      {x | (fun j => x (e j)) = y} := by
    ext x
    constructor
    · intro hx
      funext j
      exact (hx (e j) (mem_image.mpr ⟨j, mem_univ _, rfl⟩)) j rfl
    · intro hx i hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      rw [hE]
      exact congrFun hx j
  unfold weightedPushforward
  rw [← hset]
  change weightedEventMass (finiteProductWeight (fun i => poissonWeight (mu i))) _ = _
  rw [weightedEventMass_partial_rectangle (fun i => poissonWeight_nonneg (hmu i))
    (fun i => hasSum_poissonWeight (hmu i)) S E]
  rw [show S = univ.image e from rfl,
    prod_image (fun i _ j _ h => he h)]
  unfold poissonProductWeight finiteProductWeight
  apply prod_congr rfl
  intro j _
  rw [hE]
  simp [weightedEventMass]

/-- Paper: thm:J (Theorem 7.1), exact forward projection of the full signed arithmetic and Poisson fields. -/
theorem multiplicative_reference_poisson_product {a : ℕ} (d : MStarDataDiv a)
    (Y : ℕ) :
    (multiplicativeReference d Y).mass =
      poissonProductWeight (fun _ : ↥(multiplicativeShifts d Y) =>
        multiplicativeModelMass d Y) := rfl

/-- Paper: thm:J (Theorem 7.1), exact forward projection of the full signed arithmetic and Poisson fields. -/
theorem multiplicative_forward_projection_marginal {a : ℕ} (d : MStarDataDiv a)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d)
    (Y : ℕ) :
    weightedPushforward (multiplicativeReference d Y).mass
      (multiplicativeForwardProjection d Y) =
        (multiplicativeArithmeticData d theta pivot).reference Y := by
  funext x
  rw [multiplicative_reference_poisson_product]
  change weightedPushforward _
    (fun (z : multiplicativeField d Y) (t : multiplicativeForwardOffset d Y) =>
      z (multiplicativeForwardIndex d Y t)) x = _
  rw [poisson_product_injective_projection _ (multiplicative_forward_index_injective d Y)
    (fun _ => multiplicative_model_mass_nonneg d Y)]
  simp only [ModelData.reference, multiplicative_arithmetic_data_mean]
  rfl

/-- Paper: thm:J (Theorem 7.1), exact forward projection of the full signed arithmetic and Poisson fields. -/
theorem multiplicative_forward_projection_actual_count {a : ℕ} (d : MStarDataDiv a)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d)
    (Y n : ℕ) :
    multiplicativeForwardProjection d Y (multiplicativeActualCount d Y n) =
      (multiplicativeArithmeticData d theta pivot).counts Y n := by
  funext t
  simp only [multiplicativeForwardProjection, multiplicativeActualCount,
    fullCount, multiplicativeForwardIndex, ModelData.counts,
    multiplicative_arithmetic_data_primes]
  congr 1
  apply filter_congr
  intro p hp
  exact (nat_dvd_add_iff_int_dvd_add p n t.val).symm

/-- Paper: thm:J (Theorem 7.1), exact forward projection of the full signed arithmetic and Poisson fields. -/
theorem multiplicative_source_nat_forward_marginal {a : ℕ} (d : MStarDataDiv a)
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

end LambertDigits.Normality.Divergence.Pisot
