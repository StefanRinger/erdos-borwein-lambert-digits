import LambertDigits.MultiValue.Model.Exponential.FullCards

/-! # Reassignment geometry of typical full cards

The exchange argument uses real card
sizes while the pivot Poisson exponent remains integral. The complete
nonpivot count vector moves with its card. These estimates apply to all
free sites and unopened cards, and permit zero means in nonpivot classes.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical

variable {rank : ℕ} {pivot : Fin rank}

/-- The expected nonpivot contribution to the real card size. -/
def otherMeanSize (theta mean : Fin rank → ℝ) (vbar : Fin rank → ℤ) : ℝ :=
  ∑ b : NonPivot pivot, theta b * (mean b + (vbar b : ℝ))

/-- the centered contribution of all nonpivot counts.
-/
def cardDeviation (theta mean : Fin rank → ℝ) (card : MultiCard pivot) : ℝ :=
  ∑ b : NonPivot pivot, theta b * ((card.otherCounts b : ℝ) - mean b)

/-- A typical full card has controlled nonpivot fluctuation. -/
def IsTypicalCard (theta mean : Fin rank → ℝ) (L H : ℝ)
    (card : MultiCard pivot) : Prop :=
  |cardDeviation theta mean card| ≤ L * H

/-- A cell is centered using the means of all classes, although only the
pivot exponent depends on the site after the full multiset is fixed. -/
def InMultiCell (theta mean : Fin rank → ℝ) (vbar : Fin rank → ℤ)
    (α b H : ℝ) (j : ℤ) : Prop :=
  InPaperCell α (mean pivot + otherMeanSize (pivot := pivot) theta mean vbar)
    b H (vbar pivot) j

/-- Real size is the integral pivot height plus its nonpivot mean and
centered nonpivot fluctuation. No relation among the logarithms is needed. -/
theorem cardSize_eq_height_add_mean_add_deviation
    (theta mean : Fin rank → ℝ) (vbar : Fin rank → ℤ) (card : MultiCard pivot) :
    cardSize theta vbar card =
      (card.pivotHeight : ℝ) + otherMeanSize (pivot := pivot) theta mean vbar +
        cardDeviation theta mean card := by
  unfold cardSize otherMeanSize cardDeviation
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

/-- every reassignment in a cell stays in the pivot
Poisson bulk, even when the order of pivot heights differs from size order.
-/
theorem typical_multi_cell_exponent_bounds
    {theta mean : Fin rank → ℝ} {vbar : Fin rank → ℤ}
    {α b H L : ℝ} {j : ℤ} {card : MultiCard pivot}
    (hcell : InMultiCell (pivot := pivot) theta mean vbar α b H j)
    (htypical : IsTypicalCard theta mean L H card)
    (hsize : b - 2 * H ≤ cardSize theta vbar card ∧
      cardSize theta vbar card < b + H) :
    mean pivot - (L + 3) * H ≤
        ((siteOffset α (vbar pivot) j + card.pivotHeight : ℤ) : ℝ) ∧
      ((siteOffset α (vbar pivot) j + card.pivotHeight : ℤ) : ℝ) ≤
        mean pivot + (L + 1) * H + 1 := by
  have hn := siteOffset_bounds hcell
  have hid := cardSize_eq_height_add_mean_add_deviation theta mean vbar card
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp htypical
  rw [Int.cast_add]
  constructor <;> linarith [hn.1, hn.2, hsize.1, hsize.2]

/-- the stated uniform deviation bound for all
reassignments of typical cards in the half-open size band.
-/
theorem typical_multi_cell_exponent_abs
    {theta mean : Fin rank → ℝ} {vbar : Fin rank → ℤ}
    {α b H L : ℝ} {j : ℤ} {card : MultiCard pivot}
    (hH : 1 ≤ H) (hcell : InMultiCell (pivot := pivot) theta mean vbar α b H j)
    (htypical : IsTypicalCard theta mean L H card)
    (hsize : b - 2 * H ≤ cardSize theta vbar card ∧
      cardSize theta vbar card < b + H) :
    |((siteOffset α (vbar pivot) j + card.pivotHeight : ℤ) : ℝ) - mean pivot| ≤
      (L + 4) * H := by
  have hn := typical_multi_cell_exponent_bounds hcell htypical hsize
  rw [abs_le]
  constructor <;> linarith [hn.1, hn.2]

/-- the scale inequality places every relevant
integer Poisson argument above half the pivot mean.
-/
theorem typical_multi_cell_exponent_half_mean
    {theta mean : Fin rank → ℝ} {vbar : Fin rank → ℤ}
    {α b H L : ℝ} {j : ℤ} {card : MultiCard pivot}
    (hH : 1 ≤ H) (hbulk : (L + 4) * H ≤ mean pivot / 2)
    (hcell : InMultiCell (pivot := pivot) theta mean vbar α b H j)
    (htypical : IsTypicalCard theta mean L H card)
    (hsize : b - 2 * H ≤ cardSize theta vbar card ∧
      cardSize theta vbar card < b + H) :
    mean pivot / 2 ≤
      ((siteOffset α (vbar pivot) j + card.pivotHeight : ℤ) : ℝ) := by
  have hn := (abs_le.mp (typical_multi_cell_exponent_abs hH hcell htypical hsize)).1
  linarith

/-- Two typical card heights in one real size band differ by at most
`(2 L + 3) H`. This bound concerns full cards, not an ordering of heights. -/
theorem typical_card_height_span
    {theta mean : Fin rank → ℝ} {vbar : Fin rank → ℤ}
    {b H L : ℝ} {card₁ card₂ : MultiCard pivot}
    (htypical₁ : IsTypicalCard theta mean L H card₁)
    (htypical₂ : IsTypicalCard theta mean L H card₂)
    (hsize₁ : b - 2 * H ≤ cardSize theta vbar card₁ ∧
      cardSize theta vbar card₁ < b + H)
    (hsize₂ : b - 2 * H ≤ cardSize theta vbar card₂ ∧
      cardSize theta vbar card₂ < b + H) :
    |(card₁.pivotHeight : ℝ) - card₂.pivotHeight| ≤ (2 * L + 3) * H := by
  have hid₁ := cardSize_eq_height_add_mean_add_deviation theta mean vbar card₁
  have hid₂ := cardSize_eq_height_add_mean_add_deviation theta mean vbar card₂
  obtain ⟨hdlo₁, hdhi₁⟩ := abs_le.mp htypical₁
  obtain ⟨hdlo₂, hdhi₂⟩ := abs_le.mp htypical₂
  rw [abs_le]
  constructor <;> linarith [hsize₁.1, hsize₁.2, hsize₂.1, hsize₂.2]

/-- The cell site offsets retain the one-dimensional span bound. -/
theorem multi_cell_site_offset_span
    {theta mean : Fin rank → ℝ} {vbar : Fin rank → ℤ}
    {α b H : ℝ} {j k : ℤ}
    (hj : InMultiCell (pivot := pivot) theta mean vbar α b H j)
    (hk : InMultiCell (pivot := pivot) theta mean vbar α b H k) :
    |(siteOffset α (vbar pivot) k : ℝ) - siteOffset α (vbar pivot) j| ≤ H + 1 :=
  siteOffset_span hj hk

/-- The explicit eventual exchange constant.
The numerical thresholds are sufficient finite-scale conditions.
-/
theorem multi_card_swap_exponent_le {μ H L : ℝ}
    (hμ : 0 < μ) (hH : 16 ≤ H) (hL : 16 ≤ L) (hsquare : H ^ 2 ≤ μ) :
    ((2 * L + 3) * H) * (H + 2) / (μ / 2) ≤ 5 * L := by
  have hrow : H + 2 ≤ (9 / 8 : ℝ) * H := by linarith
  have hconstant : (2 * L + 3) * (9 / 8 : ℝ) ≤ (5 / 2 : ℝ) * L := by
    linarith
  have hbound : ((2 * L + 3) * H) * (H + 2) ≤ (5 * L) * (μ / 2) := by
    calc
      ((2 * L + 3) * H) * (H + 2) ≤
          ((2 * L + 3) * H) * ((9 / 8 : ℝ) * H) :=
        mul_le_mul_of_nonneg_left hrow (mul_nonneg (by linarith) (by linarith))
      _ = ((2 * L + 3) * (9 / 8 : ℝ)) * H ^ 2 := by ring
      _ ≤ ((5 / 2 : ℝ) * L) * H ^ 2 :=
        mul_le_mul_of_nonneg_right hconstant (sq_nonneg H)
      _ ≤ ((5 / 2 : ℝ) * L) * μ :=
        mul_le_mul_of_nonneg_left hsquare (by linarith)
      _ = (5 * L) * (μ / 2) := by ring
  exact (div_le_iff₀ (by linarith : 0 < μ / 2)).mpr hbound

section Exchange

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the pivot Poisson exchange comparison for
arbitrary typical full cards and free sites of one cell.
-/
theorem fixedCardComparison_pivot_of_multi_cell
    {theta mean : Fin rank → ℝ} (vbar : Fin rank → ℤ)
    {α b H L : ℝ} (hμ : 0 < mean pivot)
    (hH : 16 ≤ H) (hL : 16 ≤ L) (hsquare : H ^ 2 ≤ mean pivot)
    (hbulk : (L + 4) * H ≤ mean pivot / 2)
    (j : ι → ℤ) (cards : ι → MultiCard pivot)
    (s : Finset ι) (τ : Equiv.Perm ι) (c₀ : ι) (hc₀ : c₀ ∉ s)
    (hcell : ∀ u ∈ availableLabels s τ,
      InMultiCell (pivot := pivot) theta mean vbar α b H (j u))
    (htypical : ∀ c, c ∉ s → IsTypicalCard theta mean L H (cards c))
    (hcards : ∀ c, c ∉ s →
      b - 2 * H ≤ cardSize theta vbar (cards c) ∧
        cardSize theta vbar (cards c) < b + H) :
    fixedCardComparison s τ c₀
      (paperCardWeight (mean pivot) α (vbar pivot) j (fun c => (cards c).pivotHeight))
      (Real.exp (5 * L)) := by
  intro u hu v hv huv c hc hcc
  have hH₁ : 1 ≤ H := by linarith
  have hur := typical_multi_cell_exponent_half_mean hH₁ hbulk
    (hcell u hu) (htypical c₀ hc₀) (hcards c₀ hc₀)
  have hus := typical_multi_cell_exponent_half_mean hH₁ hbulk
    (hcell u hu) (htypical c hc) (hcards c hc)
  have hvr := typical_multi_cell_exponent_half_mean hH₁ hbulk
    (hcell v hv) (htypical c₀ hc₀) (hcards c₀ hc₀)
  have hvs := typical_multi_cell_exponent_half_mean hH₁ hbulk
    (hcell v hv) (htypical c hc) (hcards c hc)
  have hrow : |(siteOffset α (vbar pivot) (j v) : ℝ) -
      siteOffset α (vbar pivot) (j u)| ≤ H + 2 :=
    (multi_cell_site_offset_span (hcell u hu) (hcell v hv)).trans (by linarith)
  have hcol := typical_card_height_span (htypical c₀ hc₀) (htypical c hc)
    (hcards c₀ hc₀) (hcards c hc)
  have hpair := integerPoisson_pair_le_exp hμ (by linarith : 0 < mean pivot / 2)
    (siteOffset α (vbar pivot) (j u)) (siteOffset α (vbar pivot) (j v))
    (cards c₀).pivotHeight (cards c).pivotHeight hur hus hvr hvs hrow hcol
  have hexp := Real.exp_le_exp.mpr (multi_card_swap_exponent_le hμ hH hL hsquare)
  have hfinal := hpair.trans (mul_le_mul_of_nonneg_right hexp
    (mul_nonneg (integerPoissonWeight_nonneg hμ _) (integerPoissonWeight_nonneg hμ _)))
  simpa only [paperCardWeight, mul_comm] using hfinal

/-- The full multivalue assignment
has exchange constant `exp (5 L)`. Nonpivot means may vanish.
-/
theorem fixedCardComparison_full_of_multi_cell
    {theta mean : Fin rank → ℝ} (vbar : Fin rank → ℤ)
    {α b H L : ℝ} (hmean : ∀ b, 0 ≤ mean b) (hμ : 0 < mean pivot)
    (hH : 16 ≤ H) (hL : 16 ≤ L) (hsquare : H ^ 2 ≤ mean pivot)
    (hbulk : (L + 4) * H ≤ mean pivot / 2)
    (j : ι → ℤ) (cards : ι → MultiCard pivot)
    (s : Finset ι) (τ : Equiv.Perm ι) (c₀ : ι) (hc₀ : c₀ ∉ s)
    (hcell : ∀ u ∈ availableLabels s τ,
      InMultiCell (pivot := pivot) theta mean vbar α b H (j u))
    (htypical : ∀ c, c ∉ s → IsTypicalCard theta mean L H (cards c))
    (hcards : ∀ c, c ∉ s →
      b - 2 * H ≤ cardSize theta vbar (cards c) ∧
        cardSize theta vbar (cards c) < b + H) :
    fixedCardComparison s τ c₀
      (fun u c => fullCardWeight mean (siteOffset α (vbar pivot) (j u)) (cards c))
      (Real.exp (5 * L)) := by
  have hp := fixedCardComparison_pivot_of_multi_cell vbar hμ hH hL hsquare hbulk
    j cards s τ c₀ hc₀ hcell htypical hcards
  exact fixedCardComparison_card_factors s τ c₀ _
    (fun c => fullCardFactor mean (cards c)) _
    (fun c => fullCardFactor_nonneg hmean (cards c)) hp

end Exchange

#print axioms typical_multi_cell_exponent_abs
#print axioms typical_card_height_span
#print axioms multi_card_swap_exponent_le
#print axioms fixedCardComparison_full_of_multi_cell

end LambertDigits.MultiValue.Model.Exponential
