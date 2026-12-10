import LambertDigits.Thin.Counting
import LambertDigits.Thin.Foundations

/-! # The two progression averages (9.7)

The sample is the finite set of integers `nonMultipleSample p T`.
The divisor sums use `LambertDigits.Pisot.Geometry.fullDivisorSum` unchanged; `t.toNat` is only
the proved adapter for the positive integer sample values. The error
term is the actual finite coefficient prefix sum.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

/-- The natural progression value agrees with its integer expression on t≥0. -/
theorem progression_value_cast (n M : ℕ) {t : ℤ} (ht : 0 ≤ t) :
    ((n + t.toNat * M : ℕ) : ℤ) = (n : ℤ) + t * M := by
  push_cast
  rw [Int.toNat_of_nonneg ht]

/-- Finite weighted summation of the one-divisor bound, with any half-size sample. -/
theorem weighted_divisibility_proportions_le {n T : ℕ}
    (hn : 0 < n) (hT : 0 < T) (M : ℕ)
    (s : Finset ℤ) (hs : s ⊆ Icc (1 : ℤ) (T : ℤ))
    (hsize : (T : ℝ) / 2 ≤ s.card) (A : Finset ℕ) (w : ℕ → ℝ)
    (hA : ∀ a ∈ A, 0 < a) (hw : ∀ a ∈ A, 0 ≤ w a) :
    (∑ a ∈ A, w a *
      ((s.filter fun t => (a : ℤ) ∣ (n : ℤ) + t * M).card : ℝ) / s.card) ≤
      2 * (n : ℝ) * (∑ a ∈ A, w a / a) +
        (2 / (T : ℝ)) * ∑ a ∈ A, w a := by
  calc
    _ ≤ ∑ a ∈ A, (2 * (n : ℝ) * (w a / a) + (2 / (T : ℝ)) * w a) := by
      apply sum_le_sum
      intro a ha
      have hprob := half_sample_divisibility_proportion_le (hA a ha) hn hT M s hs hsize
      have hgn : (Nat.gcd a n : ℝ) ≤ n := by
        exact_mod_cast Nat.gcd_le_right a hn
      have hend : (if a ≤ n + T * M then (2 : ℝ) / T else 0) ≤ 2 / T := by
        split_ifs
        · exact le_rfl
        · positivity
      have hmain : 2 * (Nat.gcd a n : ℝ) / a ≤ 2 * (n : ℝ) / a :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgn (by norm_num))
          (Nat.cast_nonneg a)
      calc
        _ = w a * (((s.filter fun t => (a : ℤ) ∣ (n : ℤ) + t * M).card : ℝ) /
            s.card) := by ring
        _ ≤ w a * (2 * (n : ℝ) / a + 2 / T) :=
          mul_le_mul_of_nonneg_left (hprob.trans (add_le_add hmain hend)) (hw a ha)
        _ = _ := by ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]

/-- Full positive divisor sums have the exact finite prefix expression. -/
theorem fullDivisorSum_eq_prefix (c : ℕ → ℤ) {m X : ℕ}
    (hm : 0 < m) (hmX : m ≤ X) :
    LambertDigits.Pisot.Geometry.fullDivisorSum c m = ∑ a ∈ Icc 1 X, if a ∣ m then c a else 0 := by
  have he : m.divisors = (Icc 1 X).filter fun a => a ∣ m := by
    ext a
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨had, hm0⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos had hm, (Nat.le_of_dvd hm had).trans hmX⟩, had⟩
    · rintro ⟨_, had⟩
      exact ⟨had, hm.ne'⟩
  simp only [LambertDigits.Pisot.Geometry.fullDivisorSum, he, sum_filter]

/-- Taking absolute values preserves the full coefficient at divisor one. -/
theorem abs_fullDivisorSum_le_prefix (c : ℕ → ℤ) {m X : ℕ}
    (hm : 0 < m) (hmX : m ≤ X) :
    |(LambertDigits.Pisot.Geometry.fullDivisorSum c m : ℝ)| ≤
      ∑ a ∈ Icc 1 X, if a ∣ m then |(c a : ℝ)| else 0 := by
  rw [fullDivisorSum_eq_prefix c hm hmX, Int.cast_sum]
  calc
    _ ≤ ∑ a ∈ Icc 1 X, |((if a ∣ m then c a else 0 : ℤ) : ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      split_ifs <;> simp

/-- Equation (9.7), first inequality, as the literal finite uniform mean. -/
theorem thin_progression_abs_mean_le {c : ℕ → ℤ} (hc : IsThin c)
    {n T p : ℕ} (hn : 0 < n) (hT : 0 < T) (hp : 2 ≤ p) (M : ℕ) :
    (∑ t ∈ nonMultipleSample p T,
      |(LambertDigits.Pisot.Geometry.fullDivisorSum c (n + t.toNat * M) : ℝ)|) /
        (nonMultipleSample p T).card ≤
      2 * (n : ℝ) * reciprocalCoeffMass c +
        (2 / (T : ℝ)) * coefficientPrefix c (n + T * M) := by
  let s := nonMultipleSample p T
  let X := n + T * M
  have hs : s ⊆ Icc (1 : ℤ) (T : ℤ) := filter_subset _ _
  have hpoint (t : ℤ) (ht : t ∈ s) :
      |(LambertDigits.Pisot.Geometry.fullDivisorSum c (n + t.toNat * M) : ℝ)| ≤
        ∑ a ∈ Icc 1 X, if (a : ℤ) ∣ (n : ℤ) + t * M then |(c a : ℝ)| else 0 := by
    have htI := mem_Icc.mp (hs ht)
    have ht0 : 0 ≤ t := by omega
    have htT : t.toNat ≤ T := by omega
    have hmx : n + t.toNat * M ≤ X :=
      Nat.add_le_add_left (Nat.mul_le_mul_right M htT) n
    have h := abs_fullDivisorSum_le_prefix c (by omega : 0 < n + t.toNat * M) hmx
    have hdiv (a : ℕ) : a ∣ n + t.toNat * M ↔ (a : ℤ) ∣ (n : ℤ) + t * M := by
      rw [← progression_value_cast n M ht0, Int.natCast_dvd_natCast]
    simpa only [hdiv] using h
  have hm := weighted_divisibility_proportions_le hn hT M s hs
    (nonMultipleSample_card_ge_half hp T) (Icc 1 X) (fun a => |(c a : ℝ)|)
    (fun a ha => (mem_Icc.mp ha).1) (fun a _ => abs_nonneg _)
  have hmass : (∑ a ∈ Icc 1 X, |(c a : ℝ)| / a) ≤ reciprocalCoeffMass c :=
    hc.sum_le_tsum _ (fun _ _ => by positivity)
  change (∑ t ∈ s, |(LambertDigits.Pisot.Geometry.fullDivisorSum c (n + t.toNat * M) : ℝ)|) / s.card ≤ _
  calc
    _ ≤ (∑ t ∈ s, ∑ a ∈ Icc 1 X,
        if (a : ℤ) ∣ (n : ℤ) + t * M then |(c a : ℝ)| else 0) / s.card :=
      div_le_div_of_nonneg_right (sum_le_sum hpoint) (Nat.cast_nonneg _)
    _ = ∑ a ∈ Icc 1 X, |(c a : ℝ)| *
        ((s.filter fun t => (a : ℤ) ∣ (n : ℤ) + t * M).card : ℝ) / s.card := by
      rw [sum_divisibility_eq_sum_counts, sum_div]
    _ ≤ 2 * (n : ℝ) * (∑ a ∈ Icc 1 X, |(c a : ℝ)| / a) +
        (2 / (T : ℝ)) * coefficientPrefix c X := hm
    _ ≤ 2 * (n : ℝ) * reciprocalCoeffMass c +
        (2 / (T : ℝ)) * coefficientPrefix c X :=
      add_le_add (mul_le_mul_of_nonneg_left hmass (by positivity)) le_rfl

/-- Nonzero integer coefficients have magnitude at least one. -/
theorem one_le_abs_int_coefficient {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  have hz0 : (0 : ℤ) < |z| := abs_pos.mpr hz
  have hz1 : (1 : ℤ) ≤ |z| := by omega
  exact_mod_cast hz1

/-- Equation (9.7), second inequality, on its exact finite support interval. -/
theorem thin_progression_tail_hits_finset_le {c : ℕ → ℤ} (hc : IsThin c)
    {n T p : ℕ} (hn : 0 < n) (hT : 0 < T) (hp : 2 ≤ p) (M H : ℕ) :
    (∑ a ∈ (Ioc H (n + T * M)).filter (fun a => c a ≠ 0),
      (((nonMultipleSample p T).filter fun t =>
        (a : ℤ) ∣ (n : ℤ) + t * M).card : ℝ) / (nonMultipleSample p T).card) ≤
      2 * (n : ℝ) * thinTailMass c H +
        (2 / (T : ℝ)) * coefficientPrefix c (n + T * M) := by
  let s := nonMultipleSample p T
  let X := n + T * M
  let A := (Ioc H X).filter (fun a => c a ≠ 0)
  have hs : s ⊆ Icc (1 : ℤ) (T : ℤ) := filter_subset _ _
  have hA : ∀ a ∈ A, 0 < a := by
    intro a ha
    have := (mem_Ioc.mp (mem_filter.mp ha).1).1
    omega
  have hAsub : A ⊆ Icc 1 X := by
    intro a ha
    have hax := mem_Ioc.mp (mem_filter.mp ha).1
    exact mem_Icc.mpr ⟨hA a ha, hax.2⟩
  have hmass : (∑ a ∈ A, |(c a : ℝ)| / a) ≤ thinTailMass c H := by
    calc
      _ = ∑ a ∈ A, |(coefficientTail c H a : ℝ)| / a := by
        apply sum_congr rfl
        intro a ha
        have hah := (mem_Ioc.mp (mem_filter.mp ha).1).1
        simp [coefficientTail, hah]
      _ ≤ ∑' a : ℕ, |(coefficientTail c H a : ℝ)| / a :=
        (hc.coefficientTail H).sum_le_tsum _ (fun _ _ => by positivity)
      _ = _ := coefficientTail_mass c H
  have hprefix : (∑ a ∈ A, |(c a : ℝ)|) ≤ coefficientPrefix c X :=
    sum_le_sum_of_subset_of_nonneg hAsub (fun a _ _ => abs_nonneg _)
  have hmean := weighted_divisibility_proportions_le hn hT M s hs
    (nonMultipleSample_card_ge_half hp T) A (fun a => |(c a : ℝ)|) hA
    (fun a _ => abs_nonneg _)
  change (∑ a ∈ A, ((s.filter fun t => (a : ℤ) ∣ (n : ℤ) + t * M).card : ℝ) /
    s.card) ≤ _
  calc
    _ ≤ ∑ a ∈ A, |(c a : ℝ)| *
        ((s.filter fun t => (a : ℤ) ∣ (n : ℤ) + t * M).card : ℝ) / s.card := by
      apply sum_le_sum
      intro a ha
      have hca := one_le_abs_int_coefficient (mem_filter.mp ha).2
      have hcount := mul_le_mul_of_nonneg_right hca
        (Nat.cast_nonneg (s.filter fun t => (a : ℤ) ∣ (n : ℤ) + t * M).card)
      exact div_le_div_of_nonneg_right (by simpa only [one_mul] using hcount)
        (Nat.cast_nonneg s.card)
    _ ≤ 2 * (n : ℝ) * (∑ a ∈ A, |(c a : ℝ)| / a) +
        (2 / (T : ℝ)) * ∑ a ∈ A, |(c a : ℝ)| := hmean
    _ ≤ 2 * (n : ℝ) * thinTailMass c H +
        (2 / (T : ℝ)) * coefficientPrefix c X :=
      add_le_add (mul_le_mul_of_nonneg_left hmass (by positivity))
        (mul_le_mul_of_nonneg_left hprefix (by positivity))

/-- Divisors larger than the positive progression endpoint have zero count. -/
theorem progression_count_zero_of_large {n T a : ℕ} (hn : 0 < n) (M : ℕ)
    (s : Finset ℤ) (hs : s ⊆ Icc (1 : ℤ) (T : ℤ))
    (ha : n + T * M < a) :
    (s.filter fun t => (a : ℤ) ∣ (n : ℤ) + t * M).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hts, htd⟩ := mem_filter.mp ht
  have htI := mem_Icc.mp (hs hts)
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  have hmul0 : (0 : ℤ) ≤ t * M :=
    mul_nonneg (by omega) (Int.natCast_nonneg M)
  have hmulT : t * M ≤ (T : ℤ) * M :=
    mul_le_mul_of_nonneg_right htI.2 (Int.natCast_nonneg M)
  have hbound : (n : ℤ) + (T : ℤ) * M < a := by exact_mod_cast ha
  exact not_dvd_of_positive_lt (by omega : (0 : ℤ) < (n : ℤ) + t * M)
    (by omega : (n : ℤ) + t * M < a) htd

/-- The infinite-looking event sum in the paper is exactly its finite endpoint truncation. -/
theorem progression_tail_hits_tsum_eq_finset (c : ℕ → ℤ) {n T : ℕ}
    (hn : 0 < n) (p M H : ℕ) :
    (∑' a : ℕ, if H < a ∧ c a ≠ 0 then
      (((nonMultipleSample p T).filter fun t =>
        (a : ℤ) ∣ (n : ℤ) + t * M).card : ℝ) / (nonMultipleSample p T).card else 0) =
    ∑ a ∈ (Ioc H (n + T * M)).filter (fun a => c a ≠ 0),
      (((nonMultipleSample p T).filter fun t =>
        (a : ℤ) ∣ (n : ℤ) + t * M).card : ℝ) / (nonMultipleSample p T).card := by
  rw [tsum_eq_sum (s := (Ioc H (n + T * M)).filter (fun a => c a ≠ 0))]
  · apply sum_congr rfl
    intro a ha
    obtain ⟨haI, hac⟩ := mem_filter.mp ha
    rw [if_pos ⟨(mem_Ioc.mp haI).1, hac⟩]
  · intro a ha
    by_cases h : H < a ∧ c a ≠ 0
    · rw [if_pos h]
      have hax : n + T * M < a := by
        by_contra hh
        exact ha (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.1, by omega⟩, h.2⟩)
      rw [progression_count_zero_of_large hn M (nonMultipleSample p T)
        (filter_subset _ _) hax, Nat.cast_zero, zero_div]
    · rw [if_neg h]

/-- Equation (9.7), second inequality, with the literal infinite-index notation. -/
theorem thin_progression_tail_hits_le {c : ℕ → ℤ} (hc : IsThin c)
    {n T p : ℕ} (hn : 0 < n) (hT : 0 < T) (hp : 2 ≤ p) (M H : ℕ) :
    (∑' a : ℕ, if H < a ∧ c a ≠ 0 then
      (((nonMultipleSample p T).filter fun t =>
        (a : ℤ) ∣ (n : ℤ) + t * M).card : ℝ) / (nonMultipleSample p T).card else 0) ≤
      2 * (n : ℝ) * thinTailMass c H +
        (2 / (T : ℝ)) * coefficientPrefix c (n + T * M) := by
  rw [progression_tail_hits_tsum_eq_finset c hn p M H]
  exact thin_progression_tail_hits_finset_le hc hn hT hp M H

end LambertDigits.Thin

#print axioms LambertDigits.Thin.thin_progression_abs_mean_le
#print axioms LambertDigits.Thin.thin_progression_tail_hits_finset_le
#print axioms LambertDigits.Thin.thin_progression_tail_hits_le
