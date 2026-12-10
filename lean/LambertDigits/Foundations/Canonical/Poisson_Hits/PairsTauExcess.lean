import LambertDigits.Foundations.Canonical.Poisson_Hits.PairsMinus

/-!
# The full marked collision mean and its positive excess

The marks are summed only after taking the positive excess in each cell.
The theorem changes neither the dilation set nor the target weights.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- The full source-collision mean of a fixed mark. -/
def tauCollisionMean (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (Y : ℝ) : ℝ :=
  (∑ d ∈ fullWords Y, LambertDigits.Sieve.Shared.Ctau R γ ((D Y : ℝ) * Y / d)) /
    ((fullWords Y).card : ℝ)

theorem excess_tau_nonneg (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ) (Y : ℝ) :
    0 ≤ LambertDigits.Sieve.Shared.excessTau π R Y := by
  unfold LambertDigits.Sieve.Shared.excessTau
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg (fun d hd => sum_nonneg (fun γ hγ => le_max_left _ _))

/-- The source-pair side summed over all marks is controlled by the
prescribed target square sum and exactly the shared positive excess. -/
theorem tau_collision_mean_sum_le (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ) (Y : ℝ) :
    2 * (∑ γ : LambertDigits.Digits.Laws.OddResidue R, tauCollisionMean R γ Y) ≤
      (∑ γ : LambertDigits.Digits.Laws.OddResidue R, (π R γ) ^ 2) +
        2 * LambertDigits.Sieve.Shared.excessTau π R Y := by
  have hM : (fullWords Y).Nonempty := by
    rw [← words_half_eq_full]
    exact card_pos.mp (M_pos Y (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num))
  have heach (γ : LambertDigits.Digits.Laws.OddResidue R) :
      tauCollisionMean R γ Y ≤ (π R γ) ^ 2 / 2 +
        (∑ d ∈ fullWords Y,
          max 0 (LambertDigits.Sieve.Shared.Ctau R γ ((D Y : ℝ) * Y / d) - (π R γ) ^ 2 / 2)) /
          ((fullWords Y).card : ℝ) :=
    mean_le_target_add_positive_excess (fullWords Y) hM
      (fun d => LambertDigits.Sieve.Shared.Ctau R γ ((D Y : ℝ) * Y / d)) ((π R γ) ^ 2 / 2)
  have hs := sum_le_sum (s := (univ : Finset (LambertDigits.Digits.Laws.OddResidue R)))
    (fun γ _ => heach γ)
  rw [sum_add_distrib, ← sum_div] at hs
  have he :
      (∑ γ : LambertDigits.Digits.Laws.OddResidue R,
        (∑ d ∈ fullWords Y,
          max 0 (LambertDigits.Sieve.Shared.Ctau R γ ((D Y : ℝ) * Y / d) - (π R γ) ^ 2 / 2)) /
          ((fullWords Y).card : ℝ)) = LambertDigits.Sieve.Shared.excessTau π R Y := by
    rw [← sum_div, sum_comm]
    rfl
  rw [he] at hs
  linarith

#print axioms tau_collision_mean_sum_le

end LambertDigits.Poisson.Hits
