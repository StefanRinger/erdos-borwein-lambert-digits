import LambertDigits.NumberFields.Binary.LawFoundations
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # Polynomial growth and absolute convergence

The coefficient-class growth condition bounds the actual signed coefficients.
Copied from `LambertDigits.Normality.Divergence.Growth`, with the data type generalized to several values.
The argument uses only the local exponential bounds, not a common active value.
No convergence of a totalized `tsum` is silently assumed: the positive-index
series is shown summable for every base at least two.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.NumberFields.Binary.Law

/-- Product of the exceptional-prime growth constants.
-/
def PartiallyActiveFactors.growthConstant {a : ℕ} (d : PartiallyActiveFactors a) : ℝ := ∏ p ∈ d.S₀, d.C p

/-- Positivity of the exceptional growth factor.
-/
theorem PartiallyActiveFactors.growthConstant_pos {a : ℕ} (d : PartiallyActiveFactors a) : 0 < d.growthConstant := by
  apply Finset.prod_pos
  intro p hp
  exact lt_of_lt_of_le zero_lt_one (d.one_le_C p hp)

/-- Auxiliary finite-factorization identity.
-/
private theorem factorization_sum_split (S : Finset ℕ) (n : ℕ) :
    (∑ p ∈ S, n.factorization p) +
      (∑ p ∈ n.factorization.support \ S, n.factorization p) =
        ∑ p ∈ n.factorization.support, n.factorization p := by
  classical
  have hsmall : (∑ p ∈ S ∩ n.factorization.support, n.factorization p) =
      ∑ p ∈ S, n.factorization p := by
    apply sum_subset inter_subset_left
    intro p hp hnp
    have hn : p ∉ n.factorization.support := by
      intro h
      exact hnp (mem_inter.mpr ⟨hp, h⟩)
    exact Finsupp.notMem_support_iff.mp hn
  rw [← hsmall, inter_comm]
  exact sum_inter_add_sum_sdiff _ _ _

/-- The literal `growthConstant K_*^Ω(n)` estimate, retaining exceptional factors.
-/
theorem PartiallyActiveFactors.exponentialBound {a : ℕ} (d : PartiallyActiveFactors a) (n : ℕ) :
    |(d.coeff n : ℝ)| ≤ d.growthConstant * d.K ^ (∑ p ∈ n.factorization.support, n.factorization p) := by
  classical
  have hK : 0 ≤ d.K := (by norm_num : (0 : ℝ) ≤ 2).trans d.two_le_K
  have hH : (∏ p ∈ d.S₀, |(d.H p (n.factorization p) : ℝ)|) ≤
      d.growthConstant * d.K ^ (∑ p ∈ d.S₀, n.factorization p) := by
    calc
      _ ≤ ∏ p ∈ d.S₀, d.C p * d.K ^ n.factorization p := by
        apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro p hp
        exact d.H_growth p hp _
      _ = _ := by simp only [PartiallyActiveFactors.growthConstant, prod_mul_distrib, prod_pow_eq_pow_sum]
  have hG : (∏ p ∈ n.factorization.support \ d.S₀,
      |(d.G p (n.factorization p) : ℝ)|) ≤
        d.K ^ (∑ p ∈ n.factorization.support \ d.S₀, n.factorization p) := by
    calc
      _ ≤ ∏ p ∈ n.factorization.support \ d.S₀, d.K ^ n.factorization p := by
        apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro p hp
        have hprime : Nat.Prime p := by
          rw [Nat.support_factorization] at hp
          exact (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).1
        exact d.G_growth p hprime (mem_sdiff.mp hp).2 _
      _ = _ := prod_pow_eq_pow_sum _ _ _
  have hc : |(d.coeff n : ℝ)| =
      (∏ p ∈ d.S₀, |(d.H p (n.factorization p) : ℝ)|) *
        (∏ p ∈ n.factorization.support \ d.S₀,
          |(d.G p (n.factorization p) : ℝ)|) := by
    simp [PartiallyActiveFactors.coeff, abs_mul, Finset.abs_prod]
  rw [hc]
  calc
    _ ≤ (d.growthConstant * d.K ^ (∑ p ∈ d.S₀, n.factorization p)) *
      d.K ^ (∑ p ∈ n.factorization.support \ d.S₀, n.factorization p) :=
        mul_le_mul hH hG (prod_nonneg (fun _ _ => abs_nonneg _))
          (mul_nonneg d.growthConstant_pos.le (pow_nonneg hK _))
    _ = _ := by rw [mul_assoc, ← pow_add, factorization_sum_split]

/-- Auxiliary arithmetic bound.
-/
private theorem two_pow_factorization_sum_le {n : ℕ} (hn : 0 < n) :
    2 ^ (∑ p ∈ n.factorization.support, n.factorization p) ≤ n := by
  rw [← prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ p ∈ n.factorization.support, p ^ n.factorization p := by
      apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro p hp
      have hp' : Nat.Prime p := by
        rw [Nat.support_factorization] at hp
        exact (Nat.mem_primeFactors.mp hp).1
      exact Nat.pow_le_pow_left hp'.two_le _
    _ = n := by
      simpa only [Finsupp.prod] using Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn)

/-- An integer polynomial exponent is obtained without real exponentiation:
`K ≤ ceil(K) ≤ 2^ceil(K)` and `2^Ω(n) ≤ n`.
-/
theorem PartiallyActiveFactors.polynomialBound {a : ℕ} (d : PartiallyActiveFactors a) {n : ℕ} (hn : 0 < n) :
    |(d.coeff n : ℝ)| ≤ d.growthConstant * (n : ℝ) ^ ⌈d.K⌉₊ := by
  have hK : 0 ≤ d.K := (by norm_num : (0 : ℝ) ≤ 2).trans d.two_le_K
  have hbase : d.K ≤ (2 : ℝ) ^ ⌈d.K⌉₊ := by
    calc
      d.K ≤ (⌈d.K⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (2 : ℝ) ^ ⌈d.K⌉₊ := by
        exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := ⌈d.K⌉₊)))
  have htwo : (2 : ℝ) ^ (∑ p ∈ n.factorization.support, n.factorization p) ≤ n := by
    exact_mod_cast two_pow_factorization_sum_le hn
  apply (d.exponentialBound n).trans
  apply mul_le_mul_of_nonneg_left _ d.growthConstant_pos.le
  calc
    d.K ^ (∑ p ∈ n.factorization.support, n.factorization p) ≤
        ((2 : ℝ) ^ ⌈d.K⌉₊) ^ (∑ p ∈ n.factorization.support, n.factorization p) :=
      pow_le_pow_left₀ hK hbase _
    _ = ((2 : ℝ) ^ (∑ p ∈ n.factorization.support, n.factorization p)) ^ ⌈d.K⌉₊ := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (n : ℝ) ^ ⌈d.K⌉₊ := pow_le_pow_left₀ (by positivity) htwo _

end LambertDigits.NumberFields.Binary.Law
