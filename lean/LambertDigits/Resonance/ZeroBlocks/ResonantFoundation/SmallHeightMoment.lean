import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ZetaProfile
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightGrowth

/-!
# An actual exponential moment for capped small-factor heights

The periodic residue sum is shifted to the positive integers 1,...,Q. There
the capped repeated valuations are bounded by the literal factorization.
The previously proved finite Euler estimate then gives the uniform MGF.
No independent-CRT or final maximal-height hypothesis is assumed.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset
open scoped Classical

noncomputable section

def repeatedValuationWeight (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, if 2 ≤ n.factorization p then n.factorization p else 0

theorem cappedValuation_le_factorization {p e n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    cappedValuation p e n ≤ n.factorization p := by
  rw [cappedValuation_eq_min hp hn]
  exact min_le_left _ _

theorem cappedSmallRepeatedWeight_le_actual (T : ℕ) (e : ℕ → ℕ)
    {n : ℕ} (hn : n ≠ 0) : cappedSmallRepeatedWeight T e n ≤ repeatedValuationWeight n := by
  have hval {p : ℕ} (hp : p ∈ cappedSmallRepeated T e n) :
      2 ≤ n.factorization p := by
    have hh := mem_filter.mp hp
    exact hh.2.trans (cappedValuation_le_factorization (mem_smallPrimeWindow.mp hh.1).1 hn)
  have hsub : cappedSmallRepeated T e n ⊆ n.primeFactors := by
    intro p hp
    have hh := mem_filter.mp hp
    have hpp := (mem_smallPrimeWindow.mp hh.1).1
    exact (Nat.mem_primeFactors_of_ne_zero hn).mpr
      ⟨hpp, (hpp.dvd_iff_one_le_factorization hn).mpr (by have := hval hp; omega)⟩
  rw [cappedSmallRepeatedWeight_eq_sum]
  calc
    _ ≤ ∑ p ∈ cappedSmallRepeated T e n,
        if 2 ≤ n.factorization p then n.factorization p else 0 := by
      apply sum_le_sum
      intro p hp
      rw [if_pos (hval hp)]
      exact cappedValuation_le_factorization (mem_smallPrimeWindow.mp (mem_filter.mp hp).1).1 hn
    _ ≤ ∑ p ∈ n.primeFactors, if 2 ≤ n.factorization p then n.factorization p else 0 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p hp hnot => Nat.zero_le _)

theorem exponentialRepeatedProfile_apply {n : ℕ} (hn : n ≠ 0) (α : ℝ) :
    profileAF (exponentialRepeatedProfile α) n = Real.exp (α * repeatedValuationWeight n) := by
  rw [profileAF_apply_ne_zero _ hn]
  simp only [Finsupp.prod, Nat.support_factorization, exponentialRepeatedProfile_eq_exp]
  rw [← Real.exp_sum]
  congr 1
  simp only [repeatedValuationWeight, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, mul_sum]

theorem exp_cappedSmallHeight_le_profile (G : ℕ → ℕ) (c K T : ℕ)
    (e : ℕ → ℕ) (hc : 1 ≤ c) (hG : ∀ v, 2 ≤ v → G v ≤ c ^ (K * v))
    {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : n ≠ 0) :
    Real.exp (s * cappedSmallHeight G c T e n) ≤
      profileAF (exponentialRepeatedProfile (s * K)) n := by
  rw [exponentialRepeatedProfile_apply hn]
  apply Real.exp_le_exp.mpr
  have hh : cappedSmallHeight G c T e n ≤ K * repeatedValuationWeight n :=
    (cappedSmallHeight_le_repeatedWeight G c K T e hc hG n).trans
      (Nat.mul_le_mul_left K (cappedSmallRepeatedWeight_le_actual T e hn))
  have hhr : (cappedSmallHeight G c T e n : ℝ) ≤ (K : ℝ) * repeatedValuationWeight n := by
    exact_mod_cast hh
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hhr hs

theorem sum_Ioc_zero_eq_range_add_one {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) (Q : ℕ) :
    (∑ n ∈ Ioc 0 Q, f n) = ∑ a ∈ range Q, f (a + 1) := by
  have hset : Ioc 0 Q = Ico 1 (Q + 1) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hset, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_right]
  apply sum_congr rfl
  intro a ha
  congr 1
  omega

theorem mean_exp_cappedSmallHeight_le (G : ℕ → ℕ) (c K : ℕ)
    (hc : 1 ≤ c) (hG : ∀ v, 2 ≤ v → G v ≤ c ^ (K * v))
    {s : ℝ} (hs : 0 ≤ s) (hsmall : Real.exp (s * K) ≤ 3 / 2)
    {T Q : ℕ} {e : ℕ → ℕ} (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q) (j : ℕ) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, Real.exp (s * cappedSmallHeight G c T e (a + j))) ≤
      Real.exp 9 := by
  let f : ℕ → ℝ := fun n => Real.exp (s * cappedSmallHeight G c T e n)
  have hperiod (n : ℕ) : f (n + Q) = f n := by
    dsimp [f]
    rw [cappedSmallHeight_periodic G c hQ n]
  have hshift := sum_periodic_block Q f hperiod j
  have hpositive := sum_periodic_block Q f hperiod 1
  have heq : (∑ a ∈ range Q, f (a + j)) = ∑ n ∈ Ioc 0 Q, f n := by
    rw [hshift, sum_Ioc_zero_eq_range_add_one, hpositive]
  change (1 / (Q : ℝ)) * (∑ a ∈ range Q, f (a + j)) ≤ _
  rw [heq]
  have hsum : (∑ n ∈ Ioc 0 Q, f n) ≤
      realPrefixSum (profileAF (exponentialRepeatedProfile (s * K))) Q := by
    exact sum_le_sum (fun n hn => exp_cappedSmallHeight_le_profile G c K T e hc hG hs
      (by have := (mem_Ioc.mp hn).1; omega))
  have hh := hsum.trans (exponentialRepeatedProfile_prefix_le hsmall Q)
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQpos.ne'
  have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1 / (Q : ℝ) by positivity)
  simpa only [← mul_assoc, one_div_mul_cancel hQr, one_mul] using hm

theorem exists_small_height_scale (K : ℕ) :
    ∃ s : ℝ, 0 < s ∧ Real.exp (s * K) ≤ 3 / 2 := by
  let s := Real.log (3 / 2 : ℝ) / ((K : ℝ) + 1)
  have hL : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hden : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hs : 0 < s := div_pos hL hden
  refine ⟨s, hs, ?_⟩
  have hEq : s * ((K : ℝ) + 1) = Real.log (3 / 2 : ℝ) := by dsimp [s]; field_simp
  have hmul : s * K ≤ Real.log (3 / 2 : ℝ) := by nlinarith
  exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log (by norm_num))

end
end LambertDigits.Digits.Foundation.Resonant
