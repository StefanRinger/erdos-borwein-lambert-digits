import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.PoissonPermutation
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Permutation-invariant safe cells

Subtracting the common fractional lattice offset turns each exponent
into the integer `A label - q rank`. The safe position interval is chosen
using both extrema of `A`, so every reassignment remains nonnegative and
inside the Poisson bulk. The natural exponent matrix is constructed here,
rather than supplied through an unproved closure hypothesis.
-/

namespace LambertDigits.Digits.Foundation.PoissonCells

noncomputable section

variable {α : Type*}

def safeExponents (A q : α → ℤ) (u r : α) : ℕ := (A u - q r).toNat

lemma safeExponents_cast (A q : α → ℤ)
    (h : ∀ u r, 0 ≤ A u - q r) (u r : α) :
    (safeExponents A q u r : ℝ) = (A u : ℝ) - q r := by
  have hi : ((safeExponents A q u r : ℕ) : ℤ) = A u - q r :=
    Int.toNat_of_nonneg (h u r)
  exact_mod_cast hi

lemma safeExponents_rectangle (A q : α → ℤ)
    (h : ∀ u r, 0 ≤ A u - q r) (u v r t : α) :
    safeExponents A q u r + safeExponents A q v t =
      safeExponents A q u t + safeExponents A q v r := by
  have hreal : (safeExponents A q u r : ℝ) + safeExponents A q v t =
      (safeExponents A q u t : ℝ) + safeExponents A q v r := by
    simp only [safeExponents_cast A q h]
    ring
  exact_mod_cast hreal

def safePositions (q : α → ℤ) (aLo aHi μ H : ℝ) : Prop :=
  ∀ r, aHi - μ - H ≤ (q r : ℝ) ∧ (q r : ℝ) ≤ aLo - μ + H

/-- Safety depends only on the multiset of positions, since arbitrary permutation of
the rank tokens preserves it in both directions. -/
theorem safePositions_perm_iff (q : α → ℤ) (aLo aHi μ H : ℝ) (σ : Equiv.Perm α) :
    safePositions (fun r => q (σ r)) aLo aHi μ H ↔ safePositions q aLo aHi μ H := by
  constructor
  · intro h r
    simpa only [Equiv.apply_symm_apply] using h (σ.symm r)
  · intro h r
    exact h (σ r)

/-- Every possible label/rank pairing lies in the same real bulk interval. -/
theorem safe_position_pair_bulk (A q : α → ℤ) {aLo aHi μ H : ℝ}
    (hA : ∀ u, aLo ≤ (A u : ℝ) ∧ (A u : ℝ) ≤ aHi)
    (hq : safePositions q aLo aHi μ H) (u r : α) :
    μ - H ≤ (A u : ℝ) - q r ∧ (A u : ℝ) - q r ≤ μ + H := by
  obtain ⟨ha0, ha1⟩ := hA u
  obtain ⟨hq0, hq1⟩ := hq r
  constructor <;> linarith

/-- In particular, every reassigned exponent is nonnegative as an integer. -/
theorem safe_position_pair_nonneg (A q : α → ℤ) {aLo aHi μ H : ℝ}
    (hH : H < μ) (hA : ∀ u, aLo ≤ (A u : ℝ) ∧ (A u : ℝ) ≤ aHi)
    (hq : safePositions q aLo aHi μ H) (u r : α) : 0 ≤ A u - q r := by
  have hreal : (0 : ℝ) ≤ (A u : ℝ) - q r :=
    (sub_pos.mpr hH).le.trans (safe_position_pair_bulk A q hA hq u r).1
  exact_mod_cast hreal

/-- The original assignment's narrower bulk and the offset diameter guarantee safety. -/
theorem narrow_bulk_implies_safe_positions (A q : α → ℤ) {aLo aHi μ H : ℝ}
    (hA : ∀ u, aLo ≤ (A u : ℝ) ∧ (A u : ℝ) ≤ aHi)
    (hdiam : aHi - aLo ≤ H / 2)
    (hbulk : ∀ u, |((A u : ℝ) - q u) - μ| ≤ H / 2) :
    safePositions q aLo aHi μ H := by
  intro r
  obtain ⟨ha0, ha1⟩ := hA r
  obtain ⟨hb0, hb1⟩ := abs_le.mp (hbulk r)
  constructor <;> linarith

lemma safeExponents_row_bound (A q : α → ℤ)
    (h : ∀ u r, 0 ≤ A u - q r) {D : ℝ}
    (hA : ∀ u v, |(A v : ℝ) - A u| ≤ D) (u v r : α) :
    |(safeExponents A q v r : ℝ) - safeExponents A q u r| ≤ D := by
  rw [safeExponents_cast A q h, safeExponents_cast A q h]
  have heq : ((A v : ℝ) - q r) - ((A u : ℝ) - q r) = (A v : ℝ) - A u := by ring
  rw [heq]
  exact hA u v

lemma safeExponents_column_bound (A q : α → ℤ)
    (h : ∀ u r, 0 ≤ A u - q r) {R : ℝ}
    (hq : ∀ r t, |(q t : ℝ) - q r| ≤ R) (u r t : α) :
    |(safeExponents A q u t : ℝ) - safeExponents A q u r| ≤ R := by
  rw [safeExponents_cast A q h, safeExponents_cast A q h]
  have heq : ((A u : ℝ) - q t) - ((A u : ℝ) - q r) = (q r : ℝ) - q t := by ring
  rw [heq]
  exact hq t r

/-- The full safe-cell word atom theorem, with the natural exponent matrix constructed
from the original integer offsets and multiset position tokens. -/
theorem safe_cell_word_probability_le [Fintype α] [DecidableEq α]
    {β : Type*} [DecidableEq β] (A q : α → ℤ) {aLo aHi μ H R D : ℝ}
    (hμ : 0 < μ) (hH : H < μ) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hA : ∀ u, aLo ≤ (A u : ℝ) ∧ (A u : ℝ) ≤ aHi)
    (hq : safePositions q aLo aHi μ H)
    (hrow : ∀ u v, |(A v : ℝ) - A u| ≤ D)
    (hcol : ∀ r t, |(q t : ℝ) - q r| ≤ R)
    (s : Finset α) (τ : Equiv.Perm α) (r : α) (hr : r ∉ s)
    (code : α → β) (hcode : ∀ u ∈ availableLabels s τ,
      ∀ v ∈ availableLabels s τ, code u = code v → u = v) (b : β) :
    (∑ σ ∈ wordFiber s τ r code b,
        poissonAssignmentWeight μ (safeExponents A q) σ) /
      (∑ σ ∈ prefixPerms s τ, poissonAssignmentWeight μ (safeExponents A q) σ) ≤
        Real.exp (R * D / (μ - H)) / (availableLabels s τ).card := by
  have hnonneg := safe_position_pair_nonneg A q hH hA hq
  apply poisson_word_probability_le hμ (sub_pos.mpr hH) hR hD (safeExponents A q)
    (safeExponents_rectangle A q hnonneg)
  · intro u t
    rw [safeExponents_cast A q hnonneg]
    have hbulk := (safe_position_pair_bulk A q hA hq u t).1
    linarith
  · exact safeExponents_row_bound A q hnonneg hrow
  · exact safeExponents_column_bound A q hnonneg hcol
  · exact hr
  · exact hcode

end

end LambertDigits.Digits.Foundation.PoissonCells
