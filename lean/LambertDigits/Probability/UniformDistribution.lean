import LambertDigits.Probability.BudgetBasis
import LambertDigits.Probability.Prefixes

/-!
# Uniform distributions and finite fiber ratios

The source mass is the actual uniform distribution on a finite nonempty
underlying space. Images and prefix fibers are counted exactly.
-/

noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability

/-- The uniform distribution on a finite nonempty alphabet. -/
def equalLaw (α : Type*) [Fintype α] [Nonempty α] : Law α where
  mass _ := 1 / (Fintype.card α : ℝ)
  nonneg _ := by positivity
  sum_eq_one := by
    have h : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [h]

@[simp] theorem equal_law_mass {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    (equalLaw α).mass a = 1 / (Fintype.card α : ℝ) := rfl

theorem equal_law_mass_pos {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    0 < (equalLaw α).mass a := by
  exact one_div_pos.mpr (by exact_mod_cast Fintype.card_pos)

/-- The normalized image of a finite law. -/
def imageLaw {α β : Type*} [Fintype α] [Fintype β]
    (P : Law α) (f : α → β) : Law β where
  mass := imageWeight P.mass f
  nonneg := image_weight_nonneg P.nonneg f
  sum_eq_one := (image_weight_sum P.mass f).trans P.sum_eq_one

@[simp] theorem image_law_mass {α β : Type*} [Fintype α] [Fintype β]
    (P : Law α) (f : α → β) (b : β) :
    (imageLaw P f).mass b = imageWeight P.mass f b := rfl

/-- For an injective map, a nonempty fiber consists of one atom. -/
theorem image_weight_injective_atom {α β : Type*} [Fintype α]
    (P : α → ℝ) (f : α → β) (hf : Function.Injective f) (a : α) :
    imageWeight P f (f a) = P a := by
  simp [imageWeight, hf.eq_iff]

/-- Image mass is the fiber size divided by the underlying-space size. -/
theorem equal_image_fiber {Ω β : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → β) (b : β) :
    imageWeight (equalLaw Ω).mass X b =
      ((univ.filter (fun ω => X ω = b)).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold imageWeight
  rw [← sum_filter]
  simp only [equal_law_mass, sum_const, nsmul_eq_mul]
  ring

/-- The expectation of an arbitrary function under the uniform distribution. -/
theorem expectation_equal_law {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    expectation (equalLaw Ω).mass f = (∑ ω, f ω) / (Fintype.card Ω : ℝ) := by
  simp only [expectation, equal_law_mass, div_eq_mul_inv, one_mul, sum_mul]
  apply sum_congr rfl
  intro ω _
  ring

/-- The exact probability of a finite uniform event fiber. -/
theorem equal_law_event {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p : Ω → Prop) [DecidablePred p] :
    expectation (equalLaw Ω).mass (fun ω => if p ω then 1 else 0) =
      ((univ.filter p).card : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [expectation_equal_law]
  congr 1
  rw [← sum_filter]
  simp

/-- The mass of a prefix fiber of the uniform image law. -/
theorem prefix_mass_equal_image {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype α] {k : ℕ} (X : Ω → Fin k → α) (n : ℕ) (x : Fin k → α) :
    prefixMass (imageWeight (equalLaw Ω).mass X) n x =
      ((univ.filter (fun ω => equalTo n x (X ω))).card : ℝ) /
        (Fintype.card Ω : ℝ) := by
  have he : prefixMass (imageWeight (equalLaw Ω).mass X) n x =
      expectation (imageWeight (equalLaw Ω).mass X)
        (fun y => if equalTo n x y then 1 else 0) := by
    simp only [prefixMass, expectation, mul_ite, mul_one, mul_zero]
  rw [he, image_weight_expectation]
  exact equal_law_event (Ω := Ω) (fun ω => equalTo n x (X ω))

/-- The joint mass of prefix and current value as a fiber size. -/
theorem rows_mass_equal_image {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype α] {k : ℕ} (X : Ω → Fin k → α) (i : Fin k)
    (x : Fin k → α) (z : α) :
    rowsMass (imageWeight (equalLaw Ω).mass X) i x z =
      ((univ.filter (fun ω => equalTo i.val x (X ω) ∧ X ω i = z)).card : ℝ) /
        (Fintype.card Ω : ℝ) := by
  have he : rowsMass (imageWeight (equalLaw Ω).mass X) i x z =
      expectation (imageWeight (equalLaw Ω).mass X)
        (fun y => if equalTo i.val x y ∧ y i = z then 1 else 0) := by
    simp only [rowsMass, expectation, mul_ite, mul_one, mul_zero]
  rw [he, image_weight_expectation]
  exact equal_law_event (Ω := Ω) (fun ω => equalTo i.val x (X ω) ∧ X ω i = z)

/-- On positive prefixes, conditional mass is exactly the ratio of two
fiber sizes; the fixed fallback row plays no role there. -/
theorem conditional_row_equal_image {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype α] {k : ℕ} (X : Ω → Fin k → α) (q : Fin k → α → ℝ)
    (i : Fin k) (x : Fin k → α) (z : α)
    (hx : prefixMass (imageWeight (equalLaw Ω).mass X) i.val x ≠ 0) :
    conditionalRow (imageWeight (equalLaw Ω).mass X) q i x z =
      ((univ.filter (fun ω => equalTo i.val x (X ω) ∧ X ω i = z)).card : ℝ) /
        ((univ.filter (fun ω => equalTo i.val x (X ω))).card : ℝ) := by
  rw [conditionalRow, if_neg hx, rows_mass_equal_image, prefix_mass_equal_image]
  apply div_div_div_cancel_right₀
  exact_mod_cast Fintype.card_ne_zero

/-- The full expectation ratio on a uniform prefix fiber.
Zero fibers are also handled correctly by the agreed total division. -/
theorem conditional_expectation_equal_image {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype α] {k : ℕ} (X : Ω → Fin k → α) (n : ℕ)
    (f : (Fin k → α) → ℝ) (x : Fin k → α) :
    conditionalExpectation (imageWeight (equalLaw Ω).mass X) n f x =
      (∑ ω, if equalTo n x (X ω) then f (X ω) else 0) /
        ((univ.filter (fun ω => equalTo n x (X ω))).card : ℝ) := by
  have he : (∑ y, if equalTo n x y then
      imageWeight (equalLaw Ω).mass X y * f y else 0) =
      expectation (imageWeight (equalLaw Ω).mass X)
        (fun y => if equalTo n x y then f y else 0) := by
    simp only [expectation, mul_ite, mul_zero]
  rw [conditionalExpectation, he, image_weight_expectation, expectation_equal_law,
    prefix_mass_equal_image]
  apply div_div_div_cancel_right₀
  exact_mod_cast Fintype.card_ne_zero

#print axioms conditional_row_equal_image
#print axioms conditional_expectation_equal_image

end LambertDigits.Probability
