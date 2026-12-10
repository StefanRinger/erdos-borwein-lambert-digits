import LambertDigits.Probability.ProjectionData

/-!
# Recoding without information loss through injective target lists

General projection gives only KL and S₂ inequalities. This module
establishes exact equalities under the additional, explicitly stated
injectivity of each site encoding. The counterexamples use this special
form to transfer their raw-alphabet calculations to the required reading field.
-/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability

/-- Injective images do not change the mass of the encoded atom. -/
theorem image_weight_injective {α β : Type*} [Fintype α]
    (p : α → ℝ) (f : α → β) (hf : Function.Injective f) (a : α) :
    imageWeight p f (f a) = p a := by
  classical
  simp [imageWeight, hf.eq_iff]

/-- The algebraic KL sum is exactly invariant under injective recoding. -/
theorem kl_image_injective {α β : Type*} [Fintype α] [Fintype β]
    (p q : α → ℝ) (f : α → β) (hf : Function.Injective f) :
    kl (imageWeight p f) (imageWeight q f) = kl p q := by
  change expectation (imageWeight p f)
    (fun b => Real.log (imageWeight p f b / imageWeight q f b)) = _
  rw [image_weight_expectation]
  simp only [image_weight_injective p f hf, image_weight_injective q f hf]
  rfl

variable {α β : Type*} [Fintype α] [Fintype β] {k : ℕ}

/-- Each coordinate is injective, so the entire path encoding is injective. -/
theorem coordinates_image_injective (f : Fin k → α → β)
    (hf : ∀ i, Function.Injective (f i)) : Function.Injective (coordinates_image f) := by
  intro x y h
  funext i
  exact hf i (congrFun h i)

/-- Injective site encodings preserve every individual prefix fiber. -/
theorem equal_to_coordinates_image_iff (f : Fin k → α → β)
    (hf : ∀ i, Function.Injective (f i)) (n : ℕ) (x y : Fin k → α) :
    equalTo n (coordinates_image f x) (coordinates_image f y) ↔ equalTo n x y := by
  constructor
  · intro h i hi
    exact hf i (h i hi)
  · intro h
    exact h.coordinates_image f

/-- Zero-mass prefixes also agree exactly under injective recoding. -/
theorem prefix_mass_injective_projection (P : (Fin k → α) → ℝ)
    (f : Fin k → α → β) (hf : ∀ i, Function.Injective (f i))
    (n : ℕ) (x : Fin k → α) :
    prefixMass (imageWeight P (coordinates_image f)) n (coordinates_image f x) =
      prefixMass P n x := by
  have h := image_weight_expectation P (coordinates_image f)
    (fun y => if equalTo n (coordinates_image f x) y then (1 : ℝ) else 0)
  simpa only [expectation, mul_ite, mul_one, mul_zero,
    equal_to_coordinates_image_iff f hf, prefixMass] using h

/-- Actual conditional expectation is preserved by injective encoding. -/
theorem conditional_expectation_injective_projection (P : (Fin k → α) → ℝ)
    (f : Fin k → α → β) (hf : ∀ i, Function.Injective (f i))
    (n : ℕ) (h : (Fin k → β) → ℝ) (x : Fin k → α) :
    conditionalExpectation (imageWeight P (coordinates_image f)) n h (coordinates_image f x) =
      conditionalExpectation P n (fun y => h (coordinates_image f y)) x := by
  have hnum := image_weight_expectation P (coordinates_image f)
    (fun y => if equalTo n (coordinates_image f x) y then h y else 0)
  simp only [expectation, mul_ite, mul_zero,
    equal_to_coordinates_image_iff f hf] at hnum
  unfold conditionalExpectation
  rw [prefix_mass_injective_projection P f hf, hnum]

/-- The sum of squares of conditional hit probabilities is preserved
exactly by injective target lists. -/
theorem projection_s2_eq_of_injective {J : ℕ} (P : (Fin k → α) → ℝ)
    (A : Fin k → α → targetList J) (hA : ∀ i, Function.Injective (A i)) :
    rawS2 (imageWeight P (coordinates_image A)) (fun _ z => z) = rawS2 P A := by
  unfold rawS2
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  rw [image_weight_expectation]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  rw [conditional_expectation_injective_projection P A hA]
  rfl

namespace SourceField
variable {S : Type*} [Fintype S] {J : ℕ} (Q : SourceField S α J k)

/-- The exact entropy budget in the required reading field with injective lists. -/
theorem projection_k_eq_of_injective (s : S)
    (hA : ∀ i, Function.Injective (Q.A s i)) :
    Q.projection.K s = kl (Q.P s) (fun x => ∏ i, Q.q s i (x i)) := by
  change kl (imageWeight (Q.P s) (coordinates_image (Q.A s)))
    (fun y => ∏ i, imageWeight (Q.q s i) (Q.A s i) (y i)) = _
  rw [← image_weight_product (Q.q s) (Q.A s)]
  exact kl_image_injective _ _ _ (coordinates_image_injective (Q.A s) hA)

/-- The exact conditional square sum in the reading field with injective lists. -/
theorem projection_s2_at_eq_of_injective (s : S)
    (hA : ∀ i, Function.Injective (Q.A s i)) :
    Q.projection.s2At s = rawS2 (Q.P s) (Q.A s) := by
  rw [ReadField.s2_at_eq_raw_s2]
  exact projection_s2_eq_of_injective (Q.P s) (Q.A s) hA

end SourceField
#print axioms kl_image_injective
#print axioms conditional_expectation_injective_projection
#print axioms SourceField.projection_s2_at_eq_of_injective
end LambertDigits.Probability
