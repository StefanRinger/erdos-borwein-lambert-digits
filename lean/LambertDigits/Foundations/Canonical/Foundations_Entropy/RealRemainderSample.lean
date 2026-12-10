import LambertDigits.Foundations.Entropy.FrameworkData
import LambertDigits.Foundations.Canonical.Foundations_Entropy.RemainderMean

/-!
# The real AP sample and its rounding boundary of at most one point

The natural dyadic sample with parameter floor(N) is explicitly kept
distinct from the real sample. The only possible extra position is
2*floor(N)+1. For a nonnegative function bounded by C on the actual
sample, its cost in the uniform mean is at most C divided by the
cardinality of the real sample.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Foundations.Entropy.Remainder

theorem floor_double_bounds {N : ℝ} (hN : 0 ≤ N) :
    2 * ⌊N⌋₊ ≤ ⌊2 * N⌋₊ ∧ ⌊2 * N⌋₊ ≤ 2 * ⌊N⌋₊ + 1 := by
  have hfloor := Nat.floor_le hN
  have hfloor2 := Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * N)
  have hstrict := Nat.lt_floor_add_one N
  constructor
  · apply Nat.le_floor
    push_cast
    linarith
  · have hreal : (⌊2 * N⌋₊ : ℝ) < ((2 * ⌊N⌋₊ + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hnat : ⌊2 * N⌋₊ < 2 * ⌊N⌋₊ + 2 := by exact_mod_cast hreal
    omega

/-- Every member of the natural dyadic AP is in the actual real-scale AP. -/
theorem ap_class_floor_subset {N : ℝ} (hN : 0 ≤ N) (Q : ℕ) (s : Fin Q) :
    apClass ⌊N⌋₊ Q s.val ⊆ residueClassesSample N Q s := by
  intro n hn
  obtain ⟨hnI, hnmod⟩ := mem_filter.mp hn
  obtain ⟨hnlo, hnhi⟩ := mem_Ioc.mp hnI
  apply mem_filter.mpr
  refine ⟨mem_Ioc.mpr ⟨hnlo, hnhi.trans (floor_double_bounds hN).1⟩, ?_⟩
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt s.isLt] using hnmod

/-- The actual discrepancy is supported on the single possible upper endpoint. -/
theorem real_remainder_sample_sdiff_subset {N : ℝ} (hN : 0 ≤ N)
    (Q : ℕ) (s : Fin Q) :
    residueClassesSample N Q s \ apClass ⌊N⌋₊ Q s.val ⊆ {2 * ⌊N⌋₊ + 1} := by
  intro n hn
  obtain ⟨hnR, hnA⟩ := mem_sdiff.mp hn
  obtain ⟨hnI, hnmod⟩ := mem_filter.mp hnR
  obtain ⟨hnlo, hnhi⟩ := mem_Ioc.mp hnI
  have hnot : ¬ n ≤ 2 * ⌊N⌋₊ := by
    intro hle
    apply hnA
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨hnlo, hle⟩, ?_⟩
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt s.isLt] using hnmod
  have hu := (floor_double_bounds hN).2
  have he : n = 2 * ⌊N⌋₊ + 1 := by omega
  exact mem_singleton.mpr he

theorem real_remainder_sample_sdiff_card_le_one {N : ℝ} (hN : 0 ≤ N)
    (Q : ℕ) (s : Fin Q) :
    (residueClassesSample N Q s \ apClass ⌊N⌋₊ Q s.val).card ≤ 1 := by
  simpa only [card_singleton] using
    card_le_card (real_remainder_sample_sdiff_subset hN Q s)

/-- The real sample is nonempty whenever the corresponding natural progression is. -/
theorem real_remainder_sample_nonempty {N : ℝ} (hN : 0 ≤ N)
    {Q : ℕ} (hQ : 0 < Q) (s : Fin Q) (hsize : 2 * Q ≤ ⌊N⌋₊) :
    (residueClassesSample N Q s).Nonempty :=
  (apClass_nonempty (a := s.val) hQ hsize).mono (ap_class_floor_subset hN Q s)

/-- A purely finite one-point mean comparison, also valid for empty sets
under the total-field convention for division by zero. -/
theorem finite_mean_one_point_le (A B : Finset ℕ) (f : ℕ → ℝ) {C : ℝ}
    (hAB : A ⊆ B) (hgap : (B \ A).card ≤ 1) (hC : 0 ≤ C)
    (hf0 : ∀ n ∈ B, 0 ≤ f n) (hfC : ∀ n ∈ B, f n ≤ C) :
    (∑ n ∈ B, f n) / (B.card : ℝ) ≤
      (∑ n ∈ A, f n) / (A.card : ℝ) + C / (B.card : ℝ) := by
  by_cases hB : B = ∅
  · have hA : A = ∅ := subset_empty.mp (hB ▸ hAB)
    simpa only [hA, hB, sum_empty, card_empty, Nat.cast_zero, div_zero, zero_add]
      using (le_refl (0 : ℝ))
  have hBpos : (0 : ℝ) < B.card := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hB)
  have hdiff : (∑ n ∈ B \ A, f n) ≤ C := by
    have hc : ((B \ A).card : ℝ) ≤ 1 := by exact_mod_cast hgap
    calc
      _ ≤ ∑ _n ∈ B \ A, C := sum_le_sum (fun n hn => hfC n (mem_sdiff.mp hn).1)
      _ = ((B \ A).card : ℝ) * C := by simp
      _ ≤ C := by nlinarith
  have hsum : (∑ n ∈ B, f n) ≤ (∑ n ∈ A, f n) + C := by
    have he := Finset.sum_sdiff (f := f) hAB
    linarith
  have hmean : (∑ n ∈ A, f n) / (B.card : ℝ) ≤
      (∑ n ∈ A, f n) / (A.card : ℝ) := by
    by_cases hA : A = ∅
    · simpa only [hA, sum_empty, card_empty, Nat.cast_zero, zero_div]
        using (le_refl (0 : ℝ))
    have hApos : (0 : ℝ) < A.card := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hA)
    have hcards : (A.card : ℝ) ≤ B.card := by exact_mod_cast card_le_card hAB
    exact div_le_div_of_nonneg_left
      (sum_nonneg (fun n hn => hf0 n (hAB hn))) hApos hcards
  calc
    _ ≤ ((∑ n ∈ A, f n) + C) / (B.card : ℝ) :=
      div_le_div_of_nonneg_right hsum hBpos.le
    _ = (∑ n ∈ A, f n) / (B.card : ℝ) + C / (B.card : ℝ) := add_div _ _ _
    _ ≤ _ := by linarith

def realAPMean (N : ℝ) (Q : ℕ) (s : Fin Q) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ residueClassesSample N Q s, f n) / (residueClassesSample N Q s).card

/-- Quantitative transfer of the actual natural-scale mean to the real source. -/
theorem real_ap_mean_le_nat_mean {N : ℝ} (hN : 0 ≤ N)
    (Q : ℕ) (s : Fin Q) (f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf0 : ∀ n ∈ residueClassesSample N Q s, 0 ≤ f n)
    (hfC : ∀ n ∈ residueClassesSample N Q s, f n ≤ C) :
    realAPMean N Q s f ≤ apMean ⌊N⌋₊ Q s.val f +
      C / (residueClassesSample N Q s).card := by
  exact finite_mean_one_point_le _ _ f
    (ap_class_floor_subset hN Q s) (real_remainder_sample_sdiff_card_le_one hN Q s)
    hC hf0 hfC

#print axioms floor_double_bounds
#print axioms ap_class_floor_subset
#print axioms real_remainder_sample_sdiff_subset
#print axioms real_remainder_sample_sdiff_card_le_one
#print axioms real_remainder_sample_nonempty
#print axioms finite_mean_one_point_le
#print axioms real_ap_mean_le_nat_mean

end LambertDigits.Foundations.Entropy.Remainder
