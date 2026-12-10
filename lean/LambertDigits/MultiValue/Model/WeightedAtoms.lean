import LambertDigits.Normality.Divergence.ZeroAtoms

/-! # Atom bounds after weighting and independent convolution

The argument conditions on every class except a class of largest
reciprocal mass. A positive integer coefficient does not increase a
point-atom bound. Independent convolution then preserves that bound.
The statements below use literal finite sums, including the actual
Bernoulli law of subsets of a prime window.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model

open Finset LambertDigits.Digits.Foundation.Resonant
open scoped BigOperators Classical

/-- positive weighting and translation preserve a
uniform bound on the mass of each integer count fiber.
-/
theorem affine_count_atom_le {α : Type*} (s : Finset α)
    (mass : α → ℝ) (count : α → ℕ) {atom : ℝ}
    (hatom0 : 0 ≤ atom)
    (hatom : ∀ k : ℕ, (∑ x ∈ s with count x = k, mass x) ≤ atom)
    {weight : ℕ} (hweight : 0 < weight) (offset target : ℕ) :
    (∑ x ∈ s with weight * count x + offset = target, mass x) ≤ atom := by
  let fiber := s.filter (fun x => weight * count x + offset = target)
  change (∑ x ∈ fiber, mass x) ≤ atom
  by_cases hfiber : fiber.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hfiber
    have hx₀' : x₀ ∈ s ∧ weight * count x₀ + offset = target :=
      mem_filter.mp hx₀
    have heq : fiber = s.filter (fun x => count x = count x₀) := by
      ext x
      simp only [fiber, mem_filter]
      constructor
      · rintro ⟨hx, he⟩
        exact ⟨hx, Nat.eq_of_mul_eq_mul_left hweight
          (Nat.add_right_cancel (he.trans hx₀'.2.symm))⟩
      · rintro ⟨hx, hcount⟩
        exact ⟨hx, by simpa only [hcount] using hx₀'.2⟩
    rw [heq]
    exact hatom (count x₀)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hfiber, sum_empty]
    exact hatom0

/-- averaging a weighted point atom over an
independent finite probability law preserves its bound.
-/
theorem independent_weighted_atom_le {α β : Type*}
    (s : Finset α) (t : Finset β) (mass : α → ℝ) (outerMass : β → ℝ)
    (count : α → ℕ) (outerCount : β → ℕ) {atom : ℝ}
    (hatom0 : 0 ≤ atom)
    (hatom : ∀ k : ℕ, (∑ x ∈ s with count x = k, mass x) ≤ atom)
    (houter0 : ∀ y ∈ t, 0 ≤ outerMass y)
    (houter : (∑ y ∈ t, outerMass y) = 1)
    {weight : ℕ} (hweight : 0 < weight) (target : ℕ) :
    (∑ y ∈ t, ∑ x ∈ s with weight * count x + outerCount y = target,
      mass x * outerMass y) ≤ atom := by
  calc
    _ ≤ ∑ y ∈ t, atom * outerMass y := by
      apply sum_le_sum
      intro y hy
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (affine_count_atom_le s mass count hatom0 hatom hweight (outerCount y) target)
        (houter0 y hy)
    _ = atom * ∑ y ∈ t, outerMass y := (mul_sum t outerMass atom).symm
    _ = atom := by rw [houter, mul_one]

/-- the exact prime-window Bernoulli bound remains
valid for a positively weighted pivot count plus independent counts of
all remaining classes. The parameter `A` is twice a lower bound for
the reciprocal mass of the chosen pivot window.
-/
theorem weighted_prime_window_atom_le {β : Type*} {P : Finset ℕ} {w z : ℕ}
    (hw : 8 ≤ w) (hP : P ⊆ middleWindow w z)
    {A : ℝ} (hA : 4 ≤ A)
    (hmean : A / 2 ≤ ∑ p ∈ P, (p : ℝ)⁻¹)
    (t : Finset β) (outerMass : β → ℝ) (outerCount : β → ℕ)
    (houter0 : ∀ y ∈ t, 0 ≤ outerMass y)
    (houter : (∑ y ∈ t, outerMass y) = 1)
    {weight : ℕ} (hweight : 0 < weight) (target : ℕ) :
    (∑ y ∈ t, ∑ d ∈ P.powerset with weight * d.card + outerCount y = target,
      bernoulliWeight P d * outerMass y) ≤ 2 / Real.sqrt A := by
  apply independent_weighted_atom_le P.powerset t (bernoulliWeight P)
    outerMass Finset.card outerCount (by positivity)
    (fun k => LambertDigits.Normality.Divergence.activePrimeAtom_le_two_div_sqrt hw hP hA hmean k)
    houter0 houter hweight target

end LambertDigits.MultiValue.Model
