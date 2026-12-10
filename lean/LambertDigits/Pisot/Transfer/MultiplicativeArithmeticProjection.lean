import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticData
import LambertDigits.Pisot.Transfer.ColorRevelation

/-!
# The genuine forward marginal of the full signed field

The reference product projects exactly. The original arithmetic count
field projects exactly as well; no equality between two different
maximal couplings is asserted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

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

theorem multiplicative_reference_poisson_product {a : ℕ} (d : MStarData a)
    (eta c : ℝ) (Y : ℕ) :
    (multiplicativeReference d eta c Y).mass =
      poissonProductWeight (fun _ : ↥(multiplicativeShifts eta c Y) =>
        multiplicativeModelMass d Y) := rfl

theorem multiplicative_forward_projection_marginal {a : ℕ} (d : MStarData a)
    (eta c : ℝ) (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d eta c)
    (Y : ℕ) :
    weightedPushforward (multiplicativeReference d eta c Y).mass
      (multiplicativeForwardProjection eta c Y) =
        (multiplicativeArithmeticData d eta c theta pivot).reference Y := by
  funext x
  rw [multiplicative_reference_poisson_product]
  change weightedPushforward _
    (fun (z : multiplicativeField eta c Y) (t : multiplicativeForwardOffset eta c Y) =>
      z (multiplicativeForwardIndex eta c Y t)) x = _
  rw [poisson_product_injective_projection _ (multiplicative_forward_index_injective eta c Y)
    (fun _ => multiplicative_model_mass_nonneg d Y)]
  simp only [ExponentialData.reference, multiplicative_arithmetic_data_mean]
  rfl

theorem multiplicative_forward_projection_actual_count {a : ℕ} (d : MStarData a)
    (eta c : ℝ) (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d eta c)
    (Y n : ℕ) :
    multiplicativeForwardProjection eta c Y (multiplicativeActualCount d eta c Y n) =
      (multiplicativeArithmeticData d eta c theta pivot).counts Y n := by
  funext t
  simp only [multiplicativeForwardProjection, multiplicativeActualCount,
    fullCount, multiplicativeForwardIndex, ExponentialData.counts,
    multiplicative_arithmetic_data_primes]
  congr 1
  apply filter_congr
  intro p hp
  exact (nat_dvd_add_iff_int_dvd_add p n t.val).symm

theorem multiplicative_source_nat_forward_marginal {a : ℕ} (d : MStarData a)
    (eta c : ℝ) (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d eta c)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD Y)))
    (hK : Nonempty (multiplicativeCoupling d eta c Y s)) :
    weightedPushforward (multiplicativeMassNat d eta c Y s)
      (fun omega => multiplicativeForwardProjection eta c Y
        ((multiplicativeSourcesCode eta c Y).decode omega).2) =
      (multiplicativeArithmeticData d eta c theta pivot).reference Y := by
  rw [← image_mass_eq_weighted_pushforward]
  rw [← image_mass_composition (multiplicative_mass_nat_has_sum d eta c Y s).summable]
  rw [multiplicative_source_nat_model_marginal d eta c Y s hK]
  rw [image_mass_eq_weighted_pushforward]
  exact multiplicative_forward_projection_marginal d eta c theta pivot Y

#print axioms poisson_product_injective_projection
#print axioms multiplicative_source_nat_forward_marginal

end LambertDigits.Pisot.Transfer
