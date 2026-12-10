import LambertDigits.Additive.Model.TameDistantPairRates
import LambertDigits.Collision.PairDistances

/-!
# Finite nearby-pair decomposition for an arbitrary plus shift

The statistic `C_f` counts unordered pairs through the orientation n<m.
The generic source-boundary lemmas are applied unchanged to n+f(n).
Neither additivity nor tameness is assumed here.
-/

noncomputable section
open Finset LambertDigits.Collision
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

theorem plus_pair_partition_f (f : ℕ → ℕ) (S : Finset ℕ) (K : ℕ) :
    (plusPairsF f S).card =
      (nearPairs (shift f) S K).card + (farPairsF f S K).card := by
  have hs := card_filter_add_card_filter_not (s := plusPairsF f S)
    (fun p => p.2 - p.1 ≤ K)
  have hnear : (plusPairsF f S).filter (fun p => p.2 - p.1 ≤ K) =
      nearPairs (shift f) S K := by
    ext p
    simp [plusPairsF, nearPairs, and_assoc]
  have hfar : (plusPairsF f S).filter (fun p => ¬p.2 - p.1 ≤ K) =
      farPairsF f S K := by
    simp only [farPairsF, not_le]
  rw [hnear, hfar] at hs
  exact hs.symm

def fullPlusShortSumF (f : ℕ → ℕ) (X u : ℝ) : ℝ :=
  (∑ b ∈ Icc 1 (LambertDigits.Collision.H X),
    ((fullPairSources (shift f) ⌊u⌋₊ ⌊2 * u⌋₊ b).card : ℝ)) / u

/-- The only finite boundary error arises because the second source
in the full distance sum may lie outside the window. -/
theorem c_f_sub_full_plus_short_sum (f : ℕ → ℕ) {X u : ℝ} (hu : 0 < u) :
    |C_f f u - fullPlusShortSumF f X u| ≤
      farF f X u + (LambertDigits.Collision.H X : ℝ) ^ 2 / u := by
  have hpart := plus_pair_partition_f f (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) (LambertDigits.Collision.H X)
  rw [near_pairs_card] at hpart
  have hb := sum_full_pair_sources_bounds (shift f) ⌊u⌋₊ ⌊2 * u⌋₊
    (LambertDigits.Collision.H X)
  have hpartR : ((plusPairsF f (Ioc ⌊u⌋₊ ⌊2 * u⌋₊)).card : ℝ) =
      (∑ b ∈ Icc 1 (LambertDigits.Collision.H X),
        ((pairSources (shift f) (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) b).card : ℝ)) +
        ((farPairsF f (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) (LambertDigits.Collision.H X)).card : ℝ) := by
    exact_mod_cast hpart
  have hlo : (∑ b ∈ Icc 1 (LambertDigits.Collision.H X),
      ((pairSources (shift f) (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) b).card : ℝ)) ≤
      ∑ b ∈ Icc 1 (LambertDigits.Collision.H X),
        ((fullPairSources (shift f) ⌊u⌋₊ ⌊2 * u⌋₊ b).card : ℝ) := by
    exact_mod_cast hb.1
  have hhi : (∑ b ∈ Icc 1 (LambertDigits.Collision.H X),
      ((fullPairSources (shift f) ⌊u⌋₊ ⌊2 * u⌋₊ b).card : ℝ)) ≤
      (∑ b ∈ Icc 1 (LambertDigits.Collision.H X),
        ((pairSources (shift f) (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) b).card : ℝ)) +
        (LambertDigits.Collision.H X : ℝ) ^ 2 := by
    exact_mod_cast hb.2
  unfold C_f fullPlusShortSumF farF
  rw [hpartR]
  rw [← sub_div, abs_div, abs_of_pos hu, ← add_div]
  apply div_le_div_of_nonneg_right _ hu.le
  have hf0 : (0 : ℝ) ≤
      ((farPairsF f (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) (LambertDigits.Collision.H X)).card : ℝ) :=
    Nat.cast_nonneg _
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (LambertDigits.Collision.H X : ℝ)]

#print axioms plus_pair_partition_f
#print axioms c_f_sub_full_plus_short_sum

end LambertDigits.Additive.Model
