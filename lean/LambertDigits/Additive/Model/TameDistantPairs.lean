import LambertDigits.Additive.Model.TameSourceWidth
import LambertDigits.Collision.DistantPairs

/-!
# Actual far pairs of a tame plus shift

The pairs are unordered and are counted exactly once through p<q.
A large distance forces a large Omega value at the earlier source.
Its value f(p) bounds the later partners. The already established
Omega moment then supplies the entire tail estimate.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

def plusPairsF (f : ℕ → ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun p => p.1 < p.2 ∧ shift f p.1 = shift f p.2

/-- Source statistic; the target height is not additionally truncated. -/
def C_f (f : ℕ → ℕ) (u : ℝ) : ℝ :=
  ((plusPairsF f (Ioc ⌊u⌋₊ ⌊2 * u⌋₊)).card : ℝ) / u

def farPairsF (f : ℕ → ℕ) (S : Finset ℕ) (K : ℕ) : Finset (ℕ × ℕ) :=
  (plusPairsF f S).filter fun p => K < p.2 - p.1

theorem plus_pairs_f_card_eq_sum (f : ℕ → ℕ) (S : Finset ℕ) :
    (plusPairsF f S).card =
      ∑ p ∈ S, (S.filter fun q => p < q ∧ shift f p = shift f q).card := by
  simp only [plusPairsF, card_filter, sum_product]

theorem far_pairs_f_card_eq_sum (f : ℕ → ℕ) (S : Finset ℕ) (K : ℕ) :
    (farPairsF f S K).card =
      ∑ p ∈ S, (S.filter fun q =>
        p < q ∧ shift f p = shift f q ∧ K < q - p).card := by
  simp only [farPairsF, plusPairsF, filter_filter, card_filter, sum_product, and_assoc]

/-- Positivity of the constant is needed only for the quotient threshold. -/
theorem high_value_forces_Omega {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hCpos : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {n K : ℕ} (hn : n ≠ 0) (hK : K < f n) :
    K / C < OmegaIn Set.univ n := by
  have hh := hK.trans_le (additive.le_mul_cardFactors hf hC hn)
  rw [← OmegaIn_univ_eq_cardFactors] at hh
  exact (Nat.div_lt_iff_lt_mul (show 0 < C by omega)).mpr
    (by simpa only [Nat.mul_comm] using hh)

theorem far_pairs_f_card_le {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hCpos : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (S : Finset ℕ) (N K : ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) :
    (farPairsF f S K).card ≤
      (S.filter fun n => K / C < OmegaIn Set.univ n).card * (C * Nat.log 2 N) := by
  rw [far_pairs_f_card_eq_sum]
  calc
    _ ≤ ∑ p ∈ S, if K / C < OmegaIn Set.univ p then C * Nat.log 2 N else 0 := by
      apply sum_le_sum
      intro p hp
      by_cases hbad : K / C < OmegaIn Set.univ p
      · rw [if_pos hbad]
        refine (card_le_card ?_).trans
          (later_plus_partners_card_le hf hC S N p (hS p hp).1 (hS p hp).2)
        intro q hq
        exact mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1,
          (mem_filter.mp hq).2.2.1⟩
      · rw [if_neg hbad]
        apply Nat.le_zero.mpr
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro q hq
        have hh := (mem_filter.mp hq).2
        have hp0 : p ≠ 0 := by have := (hS p hp).1; omega
        exact hbad (high_value_forces_Omega hf hCpos hC hp0
          (hh.2.2.trans_le (plus_collision_sub_le hh.2.1)))
    _ = _ := by
      simp only [card_filter, sum_mul, ite_mul, one_mul, zero_mul]

/-- The existing moment is used unchanged with threshold K/C. -/
theorem far_pairs_f_moment_le {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hCpos : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (S : Finset ℕ) (N K : ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N)
    {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    ((farPairsF f S K).card : ℝ) ≤
      ((C * Nat.log 2 N : ℕ) : ℝ) * z ^ (-((K / C : ℕ) : ℝ)) * (N : ℝ) *
        Real.exp ((z - 1) * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ + momentError z) := by
  have hcard : ((farPairsF f S K).card : ℝ) ≤
      ((S.filter fun n => K / C < OmegaIn Set.univ n).card : ℝ) *
        ((C * Nat.log 2 N : ℕ) : ℝ) := by
    exact_mod_cast far_pairs_f_card_le hf hCpos hC S N K hS
  have htail := mul_le_mul_of_nonneg_right
    (LambertDigits.Collision.omega_exception_card_le S N (K / C) hS hz1 hz2)
    (Nat.cast_nonneg (C * Nat.log 2 N) : (0 : ℝ) ≤ (C * Nat.log 2 N : ℕ))
  exact hcard.trans (by convert htail using 1 <;> ring)

#print axioms high_value_forces_Omega
#check @far_pairs_f_card_le
#print axioms far_pairs_f_card_le
#check @far_pairs_f_moment_le
#print axioms far_pairs_f_moment_le

end LambertDigits.Additive.Model
