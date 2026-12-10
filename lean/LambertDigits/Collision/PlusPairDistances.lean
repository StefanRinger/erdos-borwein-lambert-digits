import LambertDigits.Collision.PairDistances
import LambertDigits.Collision.DistantPairsPlus

/-! # Positive source gaps and the boundary for n + ω(n)

The common interface `LambertDigits.Arithmetic.Model.Cplus`
counts the same unordered pairs. The finite source boundary lemmas
are independent of the sign of the height function.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

theorem plus_pair_partition (S : Finset ℕ) (K : ℕ) :
    (collisionPairs S).card =
      (nearPairs hPlus S K).card + (farPairsPlus S K).card := by
  have hs := card_filter_add_card_filter_not (s := collisionPairs S)
    (fun p => p.2 - p.1 ≤ K)
  have hnear : (collisionPairs S).filter (fun p => p.2 - p.1 ≤ K) =
      nearPairs hPlus S K := by
    ext p
    simp [collisionPairs, nearPairs, and_assoc]
  have hfar : (collisionPairs S).filter (fun p => ¬p.2 - p.1 ≤ K) =
      farPairsPlus S K := by
    simp only [farPairsPlus, not_le]
  rw [hnear, hfar] at hs
  exact hs.symm

def fullPlusShortSum (X u : ℝ) : ℝ :=
  (∑ b ∈ Icc 1 (H X), ((fullPairSources hPlus ⌊u⌋₊ ⌊2 * u⌋₊ b).card : ℝ)) / u

/-- The absolute difference between the actual collision count and the
full positive gap sum, with exactly the same boundary size. -/
theorem cplus_sub_full_plus_short_sum {X u : ℝ} (hu : 0 < u) :
    |Cplus u - fullPlusShortSum X u| ≤ farPlus X u + (H X : ℝ) ^ 2 / u := by
  have hpart := plus_pair_partition (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) (H X)
  rw [near_pairs_card] at hpart
  have hb := sum_full_pair_sources_bounds hPlus ⌊u⌋₊ ⌊2 * u⌋₊ (H X)
  have hpartR : ((collisionPairs (Ioc ⌊u⌋₊ ⌊2 * u⌋₊)).card : ℝ) =
      (∑ b ∈ Icc 1 (H X), ((pairSources hPlus (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) b).card : ℝ)) +
        ((farPairsPlus (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) (H X)).card : ℝ) := by
    exact_mod_cast hpart
  have hlo : (∑ b ∈ Icc 1 (H X), ((pairSources hPlus (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) b).card : ℝ)) ≤
      ∑ b ∈ Icc 1 (H X), ((fullPairSources hPlus ⌊u⌋₊ ⌊2 * u⌋₊ b).card : ℝ) := by
    exact_mod_cast hb.1
  have hhi : (∑ b ∈ Icc 1 (H X), ((fullPairSources hPlus ⌊u⌋₊ ⌊2 * u⌋₊ b).card : ℝ)) ≤
      (∑ b ∈ Icc 1 (H X), ((pairSources hPlus (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) b).card : ℝ)) +
        (H X : ℝ) ^ 2 := by exact_mod_cast hb.2
  unfold Cplus intervalCollisionCount fullPlusShortSum farPlus
  rw [hpartR]
  rw [← sub_div, abs_div, abs_of_pos hu, ← add_div]
  apply div_le_div_of_nonneg_right _ hu.le
  have hf0 : (0 : ℝ) ≤ ((farPairsPlus (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) (H X)).card : ℝ) :=
    Nat.cast_nonneg _
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (H X : ℝ)]

#print axioms plus_pair_partition
#print axioms cplus_sub_full_plus_short_sum

end LambertDigits.Collision
