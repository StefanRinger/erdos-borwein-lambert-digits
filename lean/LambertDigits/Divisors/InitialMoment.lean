import LambertDigits.Divisors.UniformMoment

/-! # The finite initial part of a tail moment

A finite supremum at one sufficiently large cutoff already makes every
earlier supremum finite. Thus explicitly recording finite real suprema
does not strengthen the limiting moment condition in the paper.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-large-moment`: the full divisor sum is bounded
by a fixed finite head and the tail at any chosen cutoff.
-/
theorem positiveDivisorTail_le_finite_head (c : ℕ → ℤ) (R K n : ℕ) :
    positiveDivisorTail c R n ≤
      (∑ a ∈ Icc 1 K, |(c a : ℝ)|) + positiveDivisorTail c K n := by
  have hlo : (∑ a ∈ n.divisors, if a ≤ K then |(c a : ℝ)| else 0) ≤
      ∑ a ∈ Icc 1 K, |(c a : ℝ)| := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro a ha
      obtain ⟨ha, hak⟩ := mem_filter.mp ha
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha, hak⟩
    · intros
      positivity
  calc
    positiveDivisorTail c R n ≤ positiveDivisorTail c 0 n :=
      positiveDivisorTail_antitone c (Nat.zero_le R) n
    _ = (∑ a ∈ n.divisors, if a ≤ K then |(c a : ℝ)| else 0) +
        positiveDivisorTail c K n := by
      rw [positiveDivisorTail_zero_cutoff]
      unfold positiveDivisorTail
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro a ha
      by_cases h : a ≤ K <;> simp [h, Nat.not_lt_of_ge, Nat.lt_of_not_ge]
    _ ≤ _ := by linarith

/-- `eq:pisot-large-moment`: finiteness of one real-prefix
tail supremum implies finiteness at every cutoff.
-/
theorem realMomentMeans_bddAbove_of_one {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) {K : ℕ}
    (hK : BddAbove (realMomentMeans c α K)) (R : ℕ) :
    BddAbove (realMomentMeans c α R) := by
  obtain ⟨B, hB⟩ := hK
  let H : ℝ := ∑ a ∈ Icc 1 K, |(c a : ℝ)|
  have hH : 0 ≤ H := sum_nonneg fun a ha => abs_nonneg _
  refine ⟨H ^ α + B, ?_⟩
  rintro x ⟨X, rfl⟩
  have hX : 0 < X.val := lt_of_lt_of_le zero_lt_one X.property
  have htail := hB (show
      (∑ n ∈ Icc 1 ⌊X.val⌋₊, positiveDivisorTail c K n ^ α) / X.val ∈
        realMomentMeans c α K from ⟨X, rfl⟩)
  have hsum : (∑ n ∈ Icc 1 ⌊X.val⌋₊, positiveDivisorTail c R n ^ α) ≤
      H ^ α * X.val +
        ∑ n ∈ Icc 1 ⌊X.val⌋₊, positiveDivisorTail c K n ^ α := by
    calc
      _ ≤ ∑ n ∈ Icc 1 ⌊X.val⌋₊,
          (H ^ α + positiveDivisorTail c K n ^ α) := by
        apply sum_le_sum
        intro n hn
        exact (Real.rpow_le_rpow (positiveDivisorTail_nonneg c R n)
          (positiveDivisorTail_le_finite_head c R K n) hα).trans
          (Real.rpow_add_le_add_rpow hH (positiveDivisorTail_nonneg c K n) hα hα1)
      _ = (⌊X.val⌋₊ : ℝ) * H ^ α +
          ∑ n ∈ Icc 1 ⌊X.val⌋₊, positiveDivisorTail c K n ^ α := by
        simp [sum_add_distrib]
      _ ≤ _ := by
        have hf := mul_le_mul_of_nonneg_right (Nat.floor_le hX.le)
          (Real.rpow_nonneg hH α)
        nlinarith
  apply (div_le_iff₀ hX).mpr
  have htail' := (div_le_iff₀ hX).mp htail
  nlinarith

/-- `eq:pisot-large-moment`: eventual finite suprema and
their decay are equivalent to the fully explicit real-supremum condition.
-/
theorem hasUniformTailMoment_iff_eventually_bdd {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    HasUniformTailMoment c α ↔
      (∀ᶠ R : ℕ in atTop, BddAbove (realMomentMeans c α R)) ∧
        Tendsto (uniformTailMoment c α) atTop (𝓝 0) := by
  constructor
  · exact fun h => ⟨Eventually.of_forall h.1, h.2⟩
  · rintro ⟨hb, ht⟩
    obtain ⟨K, hK⟩ := hb.exists
    exact ⟨fun R => realMomentMeans_bddAbove_of_one hα hα1 hK R, ht⟩

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.positiveDivisorTail_le_finite_head
#print axioms LambertDigits.Divisors.realMomentMeans_bddAbove_of_one
#print axioms LambertDigits.Divisors.hasUniformTailMoment_iff_eventually_bdd
