import LambertDigits.Probability.Entropy

/-! # Finite coordinatewise projection of the product reference

The finite part of Lemma / S-P. The exact reference projection,
KL data processing and reference hit mass are established. The countable
adapter and the change of conditional filtration are separate tasks;
this module asserts no equality of compensators.
-/
noncomputable section
open scoped BigOperators
open Finset
namespace LambertDigits.Probability

/-- A coordinatewise image of a finite product weight is the product
of the image weights, as an exact algebraic identity. -/
theorem image_weight_product {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (q : ι → α → ℝ) (f : ι → α → β) :
    imageWeight (fun x : ι → α => ∏ i, q i (x i))
        (fun x : ι → α => fun i => f i (x i)) =
      (fun y : ι → β => ∏ i, imageWeight (q i) (f i) (y i)) := by
  classical
  funext y
  unfold imageWeight
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  rw [Fintype.prod_ite_zero]
  simp only [funext_iff]

/-- The finite KL formulation of S-P with the actually projected product reference. -/
theorem projection_kl_le {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    {P : (ι → α) → ℝ} {q : ι → α → ℝ}
    (hP : ∀ x, 0 ≤ P x) (hq : ∀ i a, 0 ≤ q i a)
    (hPq : absoluteContinuous P (fun x => ∏ i, q i (x i)))
    (f : ι → α → β) :
    kl (imageWeight P (fun x : ι → α => fun i => f i (x i)))
        (fun y : ι → β => ∏ i, imageWeight (q i) (f i) (y i)) ≤
      kl P (fun x : ι → α => ∏ i, q i (x i)) := by
  rw [← image_weight_product q f]
  exact kl_data_processing hP
    (fun x => prod_nonneg (fun i _ => hq i (x i))) hPq _

/-- The reference mass of a hit event is preserved exactly under
projection to target lists. -/
theorem projection_hit_mass {α : Type*} [Fintype α] {J : ℕ}
    (q : α → ℝ) (A : α → Finset (Fin J)) (a : Fin J) :
    (∑ B : Finset (Fin J), if a ∈ B then imageWeight q A B else 0) =
      ∑ z, if a ∈ A z then q z else 0 := by
  have h := image_weight_expectation q A (fun B => if a ∈ B then (1 : ℝ) else 0)
  simpa only [expectation, mul_ite, mul_one, mul_zero] using h

end LambertDigits.Probability
