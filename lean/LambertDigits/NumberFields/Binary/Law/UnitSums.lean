import LambertDigits.NumberFields.Binary.Law.UnitProfile

/-! # The actual linear prefix bound for |U(n)| from Lemma
-/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
open LambertDigits.Digits.Foundation.Resonant
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem unitMark_le_profile (n : ℕ) (hn : n ≠ 0) :
    |(d.unitMark n : ℝ)| ≤
      d.unitExceptionalBound ^ d.factors.S₀.card * profileAF d.unitProfile n := by
  let S := d.factors.S₀ ∪ n.primeFactors
  have hprime (p : ℕ) (hp : p ∈ S) : Nat.Prime p := by
    rcases mem_union.mp hp with hS | hn
    · exact d.factors.S₀_prime p hS
    · exact Nat.prime_of_mem_primeFactors hn
  have hlocal (p : ℕ) (hp : p ∈ S) :
      |(d.u p (n.factorization p) : ℝ)| ≤
        (if p ∈ d.factors.S₀ then d.unitExceptionalBound else 1) *
          d.unitProfile (n.factorization p) := by
    by_cases hS : p ∈ d.factors.S₀
    · simpa only [if_pos hS] using d.exceptional_unit_le_profile p (hprime p hp) _
    · simpa only [if_neg hS, one_mul] using d.ordinary_unit_le_profile p (hprime p hp) hS _
  have hex : (∏ p ∈ S,
      if p ∈ d.factors.S₀ then d.unitExceptionalBound else (1 : ℝ)) =
        d.unitExceptionalBound ^ d.factors.S₀.card := by
    calc
      _ = ∏ p ∈ d.factors.S₀,
          if p ∈ d.factors.S₀ then d.unitExceptionalBound else (1 : ℝ) :=
        (prod_subset (s₁ := d.factors.S₀) (s₂ := S) subset_union_left
          (fun p hp hnot => if_neg hnot)).symm
      _ = _ := by simp
  have hprofile : (∏ p ∈ S, d.unitProfile (n.factorization p)) = profileAF d.unitProfile n := by
    rw [profileAF_apply_ne_zero _ hn]
    change _ = ∏ p ∈ n.factorization.support, d.unitProfile (n.factorization p)
    rw [Nat.support_factorization]
    apply (prod_subset (s₁ := n.primeFactors) (s₂ := S) subset_union_right _).symm
    intro p hp hnot
    have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (by simpa only [Nat.support_factorization] using hnot)
    rw [hz, d.unitProfile_zero]
  rw [d.unitMark_eq_prod_union]
  push_cast
  rw [abs_prod]
  calc
    _ ≤ ∏ p ∈ S, ((if p ∈ d.factors.S₀ then d.unitExceptionalBound else 1) *
        d.unitProfile (n.factorization p)) :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) hlocal
    _ = _ := by rw [prod_mul_distrib, hex, hprofile]

/-- All positive prefixes, including those shorter than the exceptional
prime moduli. No correlation import or density hypothesis is used. -/
theorem exists_unitMark_linear_prefix :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ,
      (∑ n ∈ Ioc 0 N, |(d.unitMark n : ℝ)|) ≤ A * N := by
  obtain ⟨K, hK, hgeom⟩ := d.exists_unitProfile_geometric_bound
  let M := d.unitExceptionalBound ^ d.factors.S₀.card
  have hM : 0 < M := pow_pos (lt_of_lt_of_le zero_lt_one d.one_le_unitExceptionalBound) _
  refine ⟨M * Real.exp (9 * K), mul_pos hM (Real.exp_pos _), ?_⟩
  intro N
  have hpref := profileAF_prefix_le_exp_no_log d.unitProfile d.unitProfile_zero
    d.unitProfile_nonneg d.unitProfile_one.le (C := K) (r := 3 / 2) hK
    (by norm_num) (by norm_num) hgeom N
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, M * profileAF d.unitProfile n := by
      apply sum_le_sum
      intro n hn
      exact d.unitMark_le_profile n (Nat.ne_of_gt (mem_Ioc.mp hn).1)
    _ = M * realPrefixSum (profileAF d.unitProfile) N := by
      rw [realPrefixSum, mul_sum]
    _ ≤ M * ((N : ℝ) * Real.exp (9 * K)) := mul_le_mul_of_nonneg_left hpref hM.le
    _ = _ := by ring

#print axioms unitMark_le_profile
#print axioms exists_unitMark_linear_prefix
end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
