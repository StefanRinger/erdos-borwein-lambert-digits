import LambertDigits.MultiValue.Model.Exponential.CardWeights
import LambertDigits.Resonance.Geometry.Converse.ChartsWeights
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonProduct

/-! # Full cards for the multi-class Poisson model

The construction uses the complete card consisting of
the integer pivot height and every nonpivot count. The physical card is
not marked by its former site. This file gives the literal count/card
bijection and the exact product-Poisson weight, including zero means.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical

variable {rank : ℕ}

/-- All classes other than the currently selected pivot class. -/
abbrev NonPivot (pivot : Fin rank) := {b : Fin rank // b ≠ pivot}

/-- a physical card stores the pivot height and all
other Poisson counts. The pivot can vary with the scale.
-/
@[ext] structure MultiCard (pivot : Fin rank) where
  pivotHeight : ℤ
  otherCounts : NonPivot pivot → ℕ
  deriving DecidableEq

/-- convert the complete count vector at one site to
its physical card using the site's integer pivot offset.
-/
def cardOfCounts (pivot : Fin rank) (offset : ℤ) (counts : Fin rank → ℕ) :
    MultiCard pivot where
  pivotHeight := (counts pivot : ℤ) - offset
  otherCounts := fun b => counts b

/-- Recover the count vector when a physical card is placed at a site.
Negative pivot exponents are excluded by `ValidCard`. -/
def cardCounts {pivot : Fin rank} (offset : ℤ) (card : MultiCard pivot) :
    Fin rank → ℕ := fun b =>
  if h : b = pivot then (offset + card.pivotHeight).toNat
  else card.otherCounts ⟨b, h⟩

/-- A card has nonzero support only at sites with a nonnegative pivot exponent. -/
def ValidCard {pivot : Fin rank} (offset : ℤ) (card : MultiCard pivot) : Prop :=
  0 ≤ offset + card.pivotHeight

/-- Every actual count vector gives a valid physical card. -/
theorem cardOfCounts_valid (pivot : Fin rank) (offset : ℤ) (counts : Fin rank → ℕ) :
    ValidCard offset (cardOfCounts pivot offset counts) := by
  simp [ValidCard, cardOfCounts]

/-- The complete count vector is recovered from its physical card. -/
theorem cardCounts_cardOfCounts (pivot : Fin rank) (offset : ℤ)
    (counts : Fin rank → ℕ) :
    cardCounts offset (cardOfCounts pivot offset counts) = counts := by
  funext b
  by_cases hb : b = pivot
  · subst b
    simp [cardCounts, cardOfCounts]
  · simp [cardCounts, cardOfCounts, hb]

/-- A valid physical card is recovered from its count vector. -/
theorem cardOfCounts_cardCounts {pivot : Fin rank} (offset : ℤ)
    (card : MultiCard pivot) (hvalid : ValidCard offset card) :
    cardOfCounts pivot offset (cardCounts offset card) = card := by
  apply MultiCard.ext
  · simp only [cardOfCounts, cardCounts, dite_true]
    rw [Int.toNat_of_nonneg hvalid]
    omega
  · funext b
    simp [cardOfCounts, cardCounts, b.property]

/-- the physical-card representation is an exact
bijection, rather than a further conditioning of the random source.
-/
def countCardEquiv (pivot : Fin rank) (offset : ℤ) :
    (Fin rank → ℕ) ≃ {card : MultiCard pivot // ValidCard offset card} where
  toFun counts := ⟨cardOfCounts pivot offset counts, cardOfCounts_valid pivot offset counts⟩
  invFun card := cardCounts offset card.1
  left_inv := cardCounts_cardOfCounts pivot offset
  right_inv card := Subtype.ext (cardOfCounts_cardCounts offset card.1 card.2)

/-- real logarithmic size of a full card. The `theta`
coordinates are logarithms to the pivot value; only the pivot height is
an integer.
-/
def cardSize {pivot : Fin rank} (theta : Fin rank → ℝ) (vbar : Fin rank → ℤ)
    (card : MultiCard pivot) : ℝ :=
  (card.pivotHeight : ℝ) +
    ∑ b : NonPivot pivot, theta b * ((card.otherCounts b : ℝ) + (vbar b : ℝ))

/-- Split a finite product into its pivot coordinate and all other coordinates. -/
theorem product_eq_pivot_mul_other {M : Type*} [CommMonoid M]
    (pivot : Fin rank) (f : Fin rank → M) :
    (∏ b : Fin rank, f b) = f pivot * ∏ b : NonPivot pivot, f b := by
  rw [Fintype.prod_eq_mul_prod_compl pivot]
  congr 1
  exact Finset.prod_subtype _ (by simp [Ne, eq_comm]) f

/-- Split a finite sum into its pivot coordinate and all other coordinates. -/
theorem sum_eq_pivot_add_other {M : Type*} [AddCommMonoid M]
    (pivot : Fin rank) (f : Fin rank → M) :
    (∑ b : Fin rank, f b) = f pivot + ∑ b : NonPivot pivot, f b := by
  rw [Fintype.sum_eq_add_sum_compl pivot]
  congr 1
  exact Finset.sum_subtype _ (by simp [Ne, eq_comm]) f

/-- The nonpivot Poisson factor depends only on the physical card. -/
def fullCardFactor {pivot : Fin rank} (mean : Fin rank → ℝ) (card : MultiCard pivot) : ℝ :=
  ∏ b : NonPivot pivot, poissonWeight (mean b) (card.otherCounts b)

/-- the full card weight at one site.
-/
def fullCardWeight {pivot : Fin rank} (mean : Fin rank → ℝ) (offset : ℤ)
    (card : MultiCard pivot) : ℝ :=
  integerPoissonWeight (mean pivot) (offset + card.pivotHeight) * fullCardFactor mean card

/-- equality with the literal product-Poisson mass of
all class counts, with no class count placed in the remainder.
-/
theorem fullCardWeight_cardOfCounts (pivot : Fin rank) (mean : Fin rank → ℝ)
    (offset : ℤ) (counts : Fin rank → ℕ) :
    fullCardWeight mean offset (cardOfCounts pivot offset counts) =
      ∏ b : Fin rank, poissonWeight (mean b) (counts b) := by
  rw [product_eq_pivot_mul_other pivot]
  simp [fullCardWeight, fullCardFactor, cardOfCounts, integerPoissonWeight]

/-- The card-only factor is nonnegative even when some class means vanish. -/
theorem fullCardFactor_nonneg {pivot : Fin rank} {mean : Fin rank → ℝ}
    (hmean : ∀ b, 0 ≤ mean b) (card : MultiCard pivot) :
    0 ≤ fullCardFactor mean card :=
  Finset.prod_nonneg (fun b _ => poissonWeight_nonneg (hmean b) _)

/-- The entire physical-card weight is nonnegative, including invalid
reassignments, whose pivot mass is zero. -/
theorem fullCardWeight_nonneg {pivot : Fin rank} {mean : Fin rank → ℝ}
    (hmean : ∀ b, 0 ≤ mean b) (offset : ℤ) (card : MultiCard pivot) :
    0 ≤ fullCardWeight mean offset card := by
  apply mul_nonneg _ (fullCardFactor_nonneg hmean card)
  unfold integerPoissonWeight
  split_ifs
  · exact poissonWeight_nonneg (hmean pivot) _
  · exact le_rfl

/-- Invalid reassignments have exactly zero mass. -/
theorem fullCardWeight_eq_zero_of_invalid {pivot : Fin rank}
    (mean : Fin rank → ℝ) (offset : ℤ) (card : MultiCard pivot)
    (hvalid : ¬ ValidCard offset card) : fullCardWeight mean offset card = 0 := by
  change ¬ 0 ≤ offset + card.pivotHeight at hvalid
  unfold fullCardWeight integerPoissonWeight
  rw [if_neg hvalid, zero_mul]

section Assignments

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {pivot : Fin rank}

/-- The literal product-Poisson weight of a physical card arrangement. -/
def fullArrangementWeight (mean : Fin rank → ℝ) (offset : ι → ℤ)
    (arrangement : ι → MultiCard pivot) : ℝ :=
  ∏ u : ι, fullCardWeight mean (offset u) (arrangement u)

/-- Forgetting labels of identical
full cards gives exactly the normalized physical arrangement law.
-/
theorem normalized_full_card_event (mean : Fin rank → ℝ) (offset : ι → ℤ)
    (cards : ι → MultiCard pivot) (event : (ι → MultiCard pivot) → Prop)
    [DecidablePred event] :
    (∑ σ : Equiv.Perm ι, if event (assignmentProfile cards σ)
      then fullArrangementWeight mean offset (assignmentProfile cards σ) else 0) /
        (∑ σ : Equiv.Perm ι, fullArrangementWeight mean offset (assignmentProfile cards σ)) =
      (∑ arrangement ∈ profileImage cards,
        if event arrangement then fullArrangementWeight mean offset arrangement else 0) /
        (∑ arrangement ∈ profileImage cards, fullArrangementWeight mean offset arrangement) :=
  normalized_profile_event cards (fullArrangementWeight mean offset) event

/-- every assignment has the same product of
nonpivot factors. Hence the conditional exchange law only sees pivot
Poisson factors, as proved in `CardWeights`.
-/
theorem full_card_assignment_factorization (mean : Fin rank → ℝ) (offset : ι → ℤ)
    (cards : ι → MultiCard pivot) (σ : Equiv.Perm ι) :
    assignmentWeight (fun u c => fullCardWeight mean (offset u) (cards c)) σ =
      (∏ c : ι, fullCardFactor mean (cards c)) *
        assignmentWeight (fun u c =>
          integerPoissonWeight (mean pivot) (offset u + (cards c).pivotHeight)) σ :=
  assignmentWeight_card_factors _ _ σ

end Assignments

#print axioms countCardEquiv
#print axioms fullCardWeight_cardOfCounts
#print axioms normalized_full_card_event
#print axioms full_card_assignment_factorization

end LambertDigits.MultiValue.Model.Exponential
