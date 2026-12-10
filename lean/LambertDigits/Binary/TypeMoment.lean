import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightMoment

/-! # The actual arithmetic type moment of Section

`dStar S₀ n` is the paper's height majorant, including the full valuation at
each exceptional prime.  Its positive-prefix second moment is uniform in the
prefix length.  The proof uses the already established exponential moment of
the repeated prime valuations; it has no probabilistic or distributional
input.
-/

noncomputable section

open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary

/-- The arithmetic majorant `D_*` from the truncation argument. -/
def dStar (S₀ : Finset ℕ) (n : ℕ) : ℕ :=
  1 + (∑ p ∈ S₀, n.factorization p) +
    ∑ p ∈ n.primeFactors \ S₀,
      if 2 ≤ n.factorization p then n.factorization p else 0

theorem one_le_dStar (S₀ : Finset ℕ) (n : ℕ) : 1 ≤ dStar S₀ n := by
  unfold dStar
  omega

/-- Exceptional valuations of size one cost only the fixed number of
exceptional primes; every other valuation is in the repeated-prime weight. -/
theorem dStar_le_card_add_repeated (S₀ : Finset ℕ) (n : ℕ) :
    dStar S₀ n ≤ 1 + S₀.card +
      LambertDigits.Digits.Foundation.Resonant.repeatedValuationWeight n := by
  let v : ℕ → ℕ := fun p =>
    if 2 ≤ n.factorization p then n.factorization p else 0
  have hvzero {p : ℕ} (hp : p ∉ n.primeFactors) : v p = 0 := by
    have hp' : p ∉ n.factorization.support := by
      simpa only [Nat.support_factorization] using hp
    have hz := Finsupp.notMem_support_iff.mp hp'
    simp [v, hz]
  have hsmall : (∑ p ∈ S₀ ∩ n.primeFactors, v p) = ∑ p ∈ S₀, v p := by
    apply sum_subset inter_subset_left
    intro p hp hnp
    apply hvzero
    intro hpf
    exact hnp (mem_inter.mpr ⟨hp, hpf⟩)
  have hsplit : (∑ p ∈ S₀, v p) + (∑ p ∈ n.primeFactors \ S₀, v p) =
      LambertDigits.Digits.Foundation.Resonant.repeatedValuationWeight n := by
    rw [← hsmall, inter_comm]
    exact sum_inter_add_sum_sdiff _ _ _
  have hsingle (p : ℕ) : n.factorization p ≤ 1 + v p := by
    dsimp [v]
    split_ifs <;> omega
  have hsum : (∑ p ∈ S₀, n.factorization p) ≤ S₀.card + ∑ p ∈ S₀, v p := by
    calc
      _ ≤ ∑ p ∈ S₀, (1 + v p) := sum_le_sum (fun p hp => hsingle p)
      _ = _ := by simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  change 1 + (∑ p ∈ S₀, n.factorization p) +
    (∑ p ∈ n.primeFactors \ S₀, v p) ≤ _
  omega

/-- The same majorant as the height of the retained finite valuation record. -/
theorem dStar_eq_filtered_sum (S₀ : Finset ℕ) (n : ℕ) :
    dStar S₀ n = 1 +
      (n.factorization.filter (fun p => p ∈ S₀ ∨ 2 ≤ n.factorization p)).sum
        (fun _ v => v) := by
  let f : ℕ → ℕ := fun p =>
    if p ∈ S₀ ∨ 2 ≤ n.factorization p then n.factorization p else 0
  have hsmall : (∑ p ∈ n.primeFactors ∩ S₀, f p) =
      ∑ p ∈ S₀, n.factorization p := by
    calc
      _ = ∑ p ∈ n.primeFactors ∩ S₀, n.factorization p := by
        apply sum_congr rfl
        intro p hp
        simp [f, (mem_inter.mp hp).2]
      _ = _ := by
        apply sum_subset inter_subset_right
        intro p hp hnot
        have hpf : p ∉ n.primeFactors := fun h => hnot (mem_inter.mpr ⟨h, hp⟩)
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hpf
  have hlarge : (∑ p ∈ n.primeFactors \ S₀, f p) =
      ∑ p ∈ n.primeFactors \ S₀,
        if 2 ≤ n.factorization p then n.factorization p else 0 := by
    apply sum_congr rfl
    intro p hp
    simp [f, (mem_sdiff.mp hp).2]
  have hsplit := sum_inter_add_sum_sdiff n.primeFactors S₀ f
  rw [hsmall, hlarge] at hsplit
  rw [dStar, add_assoc, hsplit]
  congr 1
  rw [Finsupp.sum_filter_index, Finsupp.support_filter, Nat.support_factorization,
    sum_filter]

/-- The positive exponential-moment scale used below. -/
def dStarMomentScale : ℝ := Real.log (3 / 2 : ℝ)

theorem dStarMomentScale_pos : 0 < dStarMomentScale := by
  exact Real.log_pos (by norm_num)

theorem exp_dStarMomentScale : Real.exp dStarMomentScale = 3 / 2 := by
  exact Real.exp_log (by norm_num)

/-- A completely explicit constant depending only on the exceptional primes. -/
def dStarMomentConstant (S₀ : Finset ℕ) : ℝ :=
  (2 / dStarMomentScale ^ 2) *
    Real.exp (dStarMomentScale * (1 + (S₀.card : ℝ)) + 9)

theorem dStarMomentConstant_pos (S₀ : Finset ℕ) : 0 < dStarMomentConstant S₀ := by
  unfold dStarMomentConstant
  exact mul_pos (div_pos (by norm_num) (sq_pos_of_pos dStarMomentScale_pos))
    (Real.exp_pos _)

/-- The inherited exponential moment applies to the literal `D_*`, at every
positive prefix, including prefixes shorter than any local modulus. -/
theorem exp_dStar_prefix_le (S₀ : Finset ℕ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, Real.exp (dStarMomentScale * (dStar S₀ n : ℝ))) ≤
      (N : ℝ) * Real.exp (dStarMomentScale * (1 + (S₀.card : ℝ)) + 9) := by
  let A : ℝ := Real.exp (dStarMomentScale * (1 + (S₀.card : ℝ)))
  have hmajor (n : ℕ) (hn : n ∈ Ioc 0 N) :
      Real.exp (dStarMomentScale * (dStar S₀ n : ℝ)) ≤
        A * LambertDigits.Digits.Foundation.Resonant.profileAF
          (LambertDigits.Digits.Foundation.Resonant.exponentialRepeatedProfile dStarMomentScale) n := by
    rw [LambertDigits.Digits.Foundation.Resonant.exponentialRepeatedProfile_apply
      (show n ≠ 0 by have := (mem_Ioc.mp hn).1; omega)]
    dsimp [A]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := dStar_le_card_add_repeated S₀ n
    have hr : (dStar S₀ n : ℝ) ≤ 1 + (S₀.card : ℝ) +
        LambertDigits.Digits.Foundation.Resonant.repeatedValuationWeight n := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_left hr dStarMomentScale_pos.le
    nlinarith
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, A * LambertDigits.Digits.Foundation.Resonant.profileAF
        (LambertDigits.Digits.Foundation.Resonant.exponentialRepeatedProfile dStarMomentScale) n :=
      sum_le_sum hmajor
    _ = A * LambertDigits.Digits.Foundation.Resonant.realPrefixSum
        (LambertDigits.Digits.Foundation.Resonant.profileAF
          (LambertDigits.Digits.Foundation.Resonant.exponentialRepeatedProfile dStarMomentScale)) N := by
      unfold LambertDigits.Digits.Foundation.Resonant.realPrefixSum
      rw [mul_sum]
    _ ≤ A * ((N : ℝ) * Real.exp 9) := by
      apply mul_le_mul_of_nonneg_left
      · exact LambertDigits.Digits.Foundation.Resonant.exponentialRepeatedProfile_prefix_le
          (le_of_eq exp_dStarMomentScale) N
      · exact (Real.exp_pos _).le
    _ = _ := by
      dsimp [A]
      rw [Real.exp_add]
      ring

/-- The paper's uniform quadratic prefix moment for the actual arithmetic
type.  No limiting density, independence, or correlation import is used. -/
theorem dStar_sq_prefix_le (S₀ : Finset ℕ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (dStar S₀ n : ℝ) ^ 2) ≤
      dStarMomentConstant S₀ * (N : ℝ) := by
  have hscale : 0 < dStarMomentScale ^ 2 := sq_pos_of_pos dStarMomentScale_pos
  have hpoint (n : ℕ) : (dStar S₀ n : ℝ) ^ 2 ≤
      (2 / dStarMomentScale ^ 2) * Real.exp (dStarMomentScale * (dStar S₀ n : ℝ)) := by
    have hx : 0 ≤ dStarMomentScale * (dStar S₀ n : ℝ) :=
      mul_nonneg dStarMomentScale_pos.le (Nat.cast_nonneg _)
    have hexp := Real.pow_div_factorial_le_exp _ hx 2
    norm_num at hexp
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hscale).mpr
    nlinarith
  calc
    _ ≤ ∑ n ∈ Ioc 0 N,
        (2 / dStarMomentScale ^ 2) *
          Real.exp (dStarMomentScale * (dStar S₀ n : ℝ)) :=
      sum_le_sum (fun n hn => hpoint n)
    _ = (2 / dStarMomentScale ^ 2) *
        (∑ n ∈ Ioc 0 N, Real.exp (dStarMomentScale * (dStar S₀ n : ℝ))) :=
      (mul_sum _ _ _).symm
    _ ≤ (2 / dStarMomentScale ^ 2) *
        ((N : ℝ) * Real.exp (dStarMomentScale * (1 + (S₀.card : ℝ)) + 9)) :=
      mul_le_mul_of_nonneg_left (exp_dStar_prefix_le S₀ N) (by positivity)
    _ = _ := by unfold dStarMomentConstant; ring

theorem dStar_sq_prefix_mean_le (S₀ : Finset ℕ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (dStar S₀ n : ℝ) ^ 2) / N ≤ dStarMomentConstant S₀ := by
  by_cases hN : N = 0
  · simp [hN, (dStarMomentConstant_pos S₀).le]
  · have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    exact (div_le_iff₀ hNr).mpr (dStar_sq_prefix_le S₀ N)

#print axioms dStar_sq_prefix_le
#print axioms dStar_sq_prefix_mean_le

end LambertDigits.Binary
