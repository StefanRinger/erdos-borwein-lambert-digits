import LambertDigits.Applications.Classical.Definitions

/-!
# Positive support counting for (9.8)

The paper indices start at one. A possible natural index zero is therefore
not counted in the support count.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

/-- The number of positive elements of `S` up to the real bound `t`. -/
def supportCount (S : Set ℕ) (t : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊t⌋₊).filter (· ∈ S)).card

/-- The literal power bound (9.8), with a fixed positive constant. -/
def HasSparseSupport (S : Set ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
    (supportCount S t : ℝ) ≤ C * t ^ ((1 : ℝ) / 10)

theorem supportCount_le {S : Set ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (supportCount S t : ℝ) ≤ t := by
  have hcard : supportCount S t ≤ ⌊t⌋₊ := by
    unfold supportCount
    calc
      ((Icc 1 ⌊t⌋₊).filter (· ∈ S)).card ≤ (Icc 1 ⌊t⌋₊).card :=
        Finset.card_filter_le _ _
      _ = ⌊t⌋₊ := by simp
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le ht)

end LambertDigits.Thin
