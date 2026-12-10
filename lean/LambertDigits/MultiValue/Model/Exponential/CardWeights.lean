import LambertDigits.Resonance.Geometry.Converse.Interchange
import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.PermutationOrbitWeights

/-! # Site-independent card factors in the conditional exchange law

The construction factors a card's probability into the pivot Poisson
factor, which depends on the site, and the remaining class factors,
which depend only on the card. They cancel from the normalized
assignment law. The local exchange comparison remains valid even when
some extra factors are zero. This supplies the weight comparison
without marking identical cards by their original sites.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- factors depending only on the card multiply every
permutation by the same constant. No injectivity of card values is used.
-/
theorem assignmentWeight_card_factors (p : α → α → ℝ) (factor : α → ℝ)
    (σ : Equiv.Perm α) :
    assignmentWeight (fun u c => p u c * factor c) σ =
      (∏ c : α, factor c) * assignmentWeight p σ := by
  simp only [assignmentWeight_eq_card_product, prod_mul_distrib]
  ring

/-- The card-only factor cancels from
any ratio of finite assignment masses, including arbitrary opened-card
fibers. The nonzero condition applies to the actual recorded multiset.
-/
theorem assignment_ratio_cancel_card_factors (p : α → α → ℝ) (factor : α → ℝ)
    (numerator denominator : Finset (Equiv.Perm α))
    (hfactor : (∏ c : α, factor c) ≠ 0) :
    (∑ σ ∈ numerator, assignmentWeight (fun u c => p u c * factor c) σ) /
        (∑ σ ∈ denominator, assignmentWeight (fun u c => p u c * factor c) σ) =
      (∑ σ ∈ numerator, assignmentWeight p σ) /
        (∑ σ ∈ denominator, assignmentWeight p σ) := by
  simp_rw [assignmentWeight_card_factors]
  rw [← mul_sum, ← mul_sum]
  exact mul_div_mul_left _ _ hfactor

/-- Positive recorded mass forces the
card-only product to be nonzero, including models with zero class means.
-/
theorem card_factor_ne_zero_of_positive_mass (p : α → α → ℝ) (factor : α → ℝ)
    (fiber : Finset (Equiv.Perm α))
    (hpositive : 0 < ∑ σ ∈ fiber,
      assignmentWeight (fun u c => p u c * factor c) σ) :
    (∏ c : α, factor c) ≠ 0 := by
  intro hzero
  simp_rw [assignmentWeight_card_factors, hzero, zero_mul] at hpositive
  simpa only [sum_const_zero, lt_self_iff_false] using hpositive

/-- multiplying by nonnegative card-only factors
preserves the distinguished-card pair comparison, including zero factors.
-/
theorem fixedCardComparison_card_factors
    (s : Finset α) (τ : Equiv.Perm α) (c₀ : α)
    (p : α → α → ℝ) (factor : α → ℝ) (Λ : ℝ)
    (hfactor : ∀ c, 0 ≤ factor c)
    (hpair : fixedCardComparison s τ c₀ p Λ) :
    fixedCardComparison s τ c₀ (fun u c => p u c * factor c) Λ := by
  intro u hu v hv huv c hc hcc
  have h := mul_le_mul_of_nonneg_right (hpair u hu v hv huv c hc hcc)
    (mul_nonneg (hfactor c₀) (hfactor c))
  convert h using 1 <;> ring

/-- the existing conditional exchange theorem
applies to the full multi-class card weight with precisely the pivot
comparison constant. Positive total mass is the only fiber positivity
condition; individual assignments may have zero mass.
-/
theorem exchange_conditional_card_factors
    (s : Finset α) (τ : Equiv.Perm α) (c₀ : α) (hc₀ : c₀ ∉ s)
    (S : Finset α) (p : α → α → ℝ) (hp : ∀ u c, 0 ≤ p u c)
    (factor : α → ℝ) (hfactor : ∀ c, 0 ≤ factor c)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (htotal : 0 < ∑ σ ∈ prefixPerms s τ,
      assignmentWeight (fun u c => p u c * factor c) σ)
    (hpair : fixedCardComparison s τ c₀ p Λ) :
    (∑ σ ∈ placementEvent s τ c₀ S,
      assignmentWeight (fun u c => p u c * factor c) σ) /
        (∑ σ ∈ prefixPerms s τ,
          assignmentWeight (fun u c => p u c * factor c) σ) ≤
      Λ * S.card / (availableLabels s τ).card :=
  exchange_conditional s τ c₀ hc₀ S (fun u c => p u c * factor c)
    (fun u c => mul_nonneg (hp u c) (hfactor c)) Λ hΛ htotal
    (fixedCardComparison_card_factors s τ c₀ p factor Λ hfactor hpair)

/-- The permutation cover has the
same multiplicity at every arrangement of the full card multiset. The
card type may contain both the pivot integer and every other class count.
-/
theorem full_card_multiset_constant_multiplicity {Card : Type*} [DecidableEq Card]
    (cards : α → Card) {arrangement : α → Card}
    (hmultiset : valueMultiset arrangement = valueMultiset cards) :
    (tokenFiber cards arrangement).card = tokenMultiplicity cards :=
  tokenFiber_card cards ((mem_orbitAssignments_iff_multiset cards arrangement).mpr hmultiset)

end LambertDigits.MultiValue.Model.Exponential
