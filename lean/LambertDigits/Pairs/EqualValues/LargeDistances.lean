import LambertDigits.Pairs.EqualValues.Decomposition
import LambertDigits.Arithmetic.Model.Moment

/-! # The finite moment step for large gaps

This is the arithmetic Markov step from the relevant section of the written proof.
The bound holds for every real cutoff and every natural-number gap.
Mertens and the subsequent analytic scale comparison are separate.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

def highOmegaSet (x : ℝ) (k : ℕ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun n => k ≤ LambertDigits.Arithmetic.Model.omega n

theorem omega_le_OmegaIn_univ (n : ℕ) :
    LambertDigits.Arithmetic.Model.omega n ≤ LambertDigits.Arithmetic.Model.OmegaIn Set.univ n := by
  rw [LambertDigits.Arithmetic.Model.array_omega_eq_card]
  by_cases hn : n = 0
  · simp [hn, LambertDigits.Arithmetic.Model.OmegaIn]
  unfold LambertDigits.Arithmetic.Model.OmegaIn
  simp only [Set.mem_univ, filter_true]
  calc
    n.primeFactors.card = ∑ _p ∈ n.primeFactors, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ n.primeFactors, n.factorization p := by
      apply sum_le_sum
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hp)

theorem gapPlus_le_highOmega (x : ℝ) (k : ℕ) :
    gapPlus x k ≤ (highOmegaSet x k).card := by
  apply card_le_card
  intro n hn
  obtain ⟨hn, hnk, heq⟩ := mem_filter.mp hn
  apply mem_filter.mpr
  refine ⟨hn, ?_⟩
  have h := (hPlus_gap_iff n k).mp heq
  omega

theorem gapMinus_le_highOmega (x : ℝ) (k : ℕ) :
    gapMinus x k ≤ (highOmegaSet x k).card := by
  apply card_le_card_of_injOn (fun n : ℕ => n + k)
  · intro n hn
    obtain ⟨hn, hnk, heq⟩ := mem_filter.mp hn
    have h := (hMinus_gap_iff n k).mp heq
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨?_, hnk⟩, ?_⟩
    · exact (mem_Icc.mp hn).1.trans (Nat.le_add_right n k)
    · change k ≤ LambertDigits.Arithmetic.Model.omega (n + k)
      omega
  · intro n hn m hm hnm
    exact Nat.add_right_cancel hnm

theorem highOmega_mul_pow_le_moment (x : ℝ) (k : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    ((highOmegaSet x k).card : ℝ) * z ^ k ≤
      ∑ n ∈ Icc 1 ⌊x⌋₊, z ^ LambertDigits.Arithmetic.Model.OmegaIn Set.univ n := by
  have hz0 : 0 ≤ z := le_trans zero_le_one hz
  calc
    ((highOmegaSet x k).card : ℝ) * z ^ k =
        ∑ _n ∈ highOmegaSet x k, z ^ k := by simp
    _ ≤ ∑ n ∈ highOmegaSet x k, z ^ LambertDigits.Arithmetic.Model.OmegaIn Set.univ n := by
      apply sum_le_sum
      intro n hn
      exact pow_le_pow_right₀ hz ((mem_filter.mp hn).2.trans (omega_le_OmegaIn_univ n))
    _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, z ^ LambertDigits.Arithmetic.Model.OmegaIn Set.univ n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n hn hnot => pow_nonneg hz0 _)

theorem gapPlus_mul_pow_le_moment (x : ℝ) (k : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    (gapPlus x k : ℝ) * z ^ k ≤
      ∑ n ∈ Icc 1 ⌊x⌋₊, z ^ LambertDigits.Arithmetic.Model.OmegaIn Set.univ n := by
  have hc : (gapPlus x k : ℝ) ≤ (highOmegaSet x k).card := by
    exact_mod_cast gapPlus_le_highOmega x k
  exact (mul_le_mul_of_nonneg_right hc (pow_nonneg (le_trans zero_le_one hz) k)).trans
    (highOmega_mul_pow_le_moment x k hz)

theorem gapMinus_mul_pow_le_moment (x : ℝ) (k : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    (gapMinus x k : ℝ) * z ^ k ≤
      ∑ n ∈ Icc 1 ⌊x⌋₊, z ^ LambertDigits.Arithmetic.Model.OmegaIn Set.univ n := by
  have hc : (gapMinus x k : ℝ) ≤ (highOmegaSet x k).card := by
    exact_mod_cast gapMinus_le_highOmega x k
  exact (mul_le_mul_of_nonneg_right hc (pow_nonneg (le_trans zero_le_one hz) k)).trans
    (highOmega_mul_pow_le_moment x k hz)

theorem gapPlus_moment_bound (x : ℝ) (k : ℕ) {z : ℝ}
    (hz1 : 1 ≤ z) (hz2 : z < 2) :
    (gapPlus x k : ℝ) ≤
      (⌊x⌋₊ : ℝ) * Real.exp ((z - 1) *
        ∑ p ∈ (⌊x⌋₊).primesLE, (p : ℝ)⁻¹ + LambertDigits.Arithmetic.Model.momentError z) / z ^ k := by
  apply (le_div_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one hz1) k)).mpr
  have hm := LambertDigits.Arithmetic.Model.moment_prefix_nat_le Set.univ hz1 hz2 ⌊x⌋₊
  simp only [Set.mem_univ, filter_true] at hm
  exact (gapPlus_mul_pow_le_moment x k hz1).trans hm

theorem gapMinus_moment_bound (x : ℝ) (k : ℕ) {z : ℝ}
    (hz1 : 1 ≤ z) (hz2 : z < 2) :
    (gapMinus x k : ℝ) ≤
      (⌊x⌋₊ : ℝ) * Real.exp ((z - 1) *
        ∑ p ∈ (⌊x⌋₊).primesLE, (p : ℝ)⁻¹ + LambertDigits.Arithmetic.Model.momentError z) / z ^ k := by
  apply (le_div_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one hz1) k)).mpr
  have hm := LambertDigits.Arithmetic.Model.moment_prefix_nat_le Set.univ hz1 hz2 ⌊x⌋₊
  simp only [Set.mem_univ, filter_true] at hm
  exact (gapMinus_mul_pow_le_moment x k hz1).trans hm

#check @LambertDigits.Pairs.EqualValues.gapPlus_moment_bound
#check @LambertDigits.Pairs.EqualValues.gapMinus_moment_bound
#print axioms gapPlus_moment_bound
#print axioms gapMinus_moment_bound

end LambertDigits.Pairs.EqualValues
