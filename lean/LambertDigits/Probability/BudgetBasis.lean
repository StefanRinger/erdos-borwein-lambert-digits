import LambertDigits.Probability.EntropyProjection

/-!
# Finite entropy and image components for the reading-site budget

Every entropy uses the natural logarithm. The alphabets may depend on
the reading site. Zero summands vanish because of their zero factor.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability

/-- Shannon entropy of a finite law, in nats. -/
def entropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  -(∑ a, p a * Real.log (p a))

theorem entropy_eq_expectation {α : Type*} [Fintype α] (p : α → ℝ) :
    entropy p = expectation p (fun a => -Real.log (p a)) := by
  simp only [entropy, expectation, mul_neg, sum_neg_distrib]

/-- Each atom value is bounded by the total mass of its image atom. -/
theorem weight_le_image_weight {α β : Type*} [Fintype α]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (f : α → β) (a : α) :
    p a ≤ imageWeight p f (f a) := by
  unfold imageWeight
  have h := single_le_sum (s := (univ : Finset α))
    (f := fun b => if f b = f a then p b else 0)
    (fun b _ => by split_ifs <;> simp [hp b]) (mem_univ a)
  simpa only [if_true] using h

/-- Composition of deterministic image laws. -/
theorem image_weight_comp {α β γ : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (f : α → β) (g : β → γ) :
    imageWeight (imageWeight p f) g = imageWeight p (fun a => g (f a)) := by
  funext c
  have h := image_weight_expectation p f (fun b => if g b = c then (1 : ℝ) else 0)
  simpa only [expectation, mul_ite, mul_one, mul_zero, imageWeight] using h

/-- Nonnegativity of finite Shannon entropy. -/
theorem entropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) : 0 ≤ entropy p := by
  unfold entropy
  apply neg_nonneg.mpr
  apply sum_nonpos
  intro a _
  have hle : p a ≤ 1 := by
    rw [← hp1]
    exact single_le_sum (fun b _ => hp b) (mem_univ a)
  exact mul_nonpos_of_nonneg_of_nonpos (hp a) (Real.log_nonpos (hp a) hle)

/-- The entropy of an image law as the expectation of its own information value. -/
theorem entropy_image_weight {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (f : α → β) :
    entropy (imageWeight p f) =
      expectation p (fun a => -Real.log (imageWeight p f (f a))) := by
  rw [entropy_eq_expectation, image_weight_expectation]

/-- Product references are mapped exactly coordinatewise, also for
alphabets depending on the site. -/
theorem image_weight_product_dependent {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (q : ∀ i, α i → ℝ) (f : ∀ i, α i → β i) :
    imageWeight (fun x : ∀ i, α i => ∏ i, q i (x i))
        (fun x : ∀ i, α i => fun i => f i (x i)) =
      (fun y : ∀ i, β i => ∏ i, imageWeight (q i) (f i) (y i)) := by
  funext y
  unfold imageWeight
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  rw [Fintype.prod_ite_zero]
  simp only [funext_iff]

end LambertDigits.Probability
