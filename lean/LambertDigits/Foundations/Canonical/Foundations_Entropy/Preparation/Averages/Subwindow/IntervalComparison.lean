import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.ProgressionMixture

/-! # Boundary estimates for finite interval laws

The averaging argument in Theorem changes only finitely many interval
endpoints. The estimates below are uniform in the observable and require no
regularity of the digit sequence.
-/

open Finset

namespace LambertDigits.Averages

/-- A bounded finite sum changes by at most the number of changed sample points. -/
theorem abs_sum_sub_sum_le_sdiff {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (F : ι → ℝ) (hF : ∀ i, |F i| ≤ 1) :
    |∑ i ∈ s, F i - ∑ i ∈ t, F i| ≤ (s \ t).card + ((t \ s).card : ℝ) := by
  rw [← sum_sdiff_sub_sum_sdiff]
  calc _ ≤ |∑ i ∈ s \ t, F i| + |∑ i ∈ t \ s, F i| := abs_sub _ _
    _ ≤ (∑ i ∈ s \ t, |F i|) + ∑ i ∈ t \ s, |F i| :=
      add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)
    _ ≤ (∑ _i ∈ s \ t, (1 : ℝ)) + ∑ _i ∈ t \ s, (1 : ℝ) :=
      add_le_add (sum_le_sum fun i _ => hF i) (sum_le_sum fun i _ => hF i)
    _ = _ := by simp

/-- Moving both interval endpoints right changes a bounded sum only on the two
boundary strips. Overlap is not required.
-/
theorem abs_sum_Ico_sub_sum_Ico_le (a b c d : ℤ) (hca : c ≤ a) (hdb : d ≤ b)
    (F : ℤ → ℝ) (hF : ∀ i, |F i| ≤ 1) :
    |∑ i ∈ Ico a b, F i - ∑ i ∈ Ico c d, F i| ≤
      ((b : ℝ) - d) + ((a : ℝ) - c) := by
  have h₁ : Ico a b \ Ico c d ⊆ Ico d b := by
    intro i hi
    simp only [mem_sdiff, mem_Ico, not_and] at hi
    exact mem_Ico.mpr ⟨by omega, hi.1.2⟩
  have h₂ : Ico c d \ Ico a b ⊆ Ico c a := by
    intro i hi
    simp only [mem_sdiff, mem_Ico, not_and] at hi
    exact mem_Ico.mpr ⟨hi.1.1, by omega⟩
  calc _ ≤ ((Ico a b \ Ico c d).card : ℝ) + (Ico c d \ Ico a b).card :=
      abs_sum_sub_sum_le_sdiff _ _ F hF
    _ ≤ ((Ico d b).card : ℝ) + (Ico c a).card := by
      exact_mod_cast add_le_add (card_le_card h₁) (card_le_card h₂)
    _ = _ := by rw [card_Ico_real d b hdb, card_Ico_real c a hca]

/-- Normalization of two nearby bounded counting sums costs at most twice their
absolute boundary error divided by the first sample size. -/
theorem abs_normalized_sub_le {A B a b E : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hB0 : 0 ≤ B) (hB1 : B ≤ b) (hAB : |A - B| ≤ E) (hab : |a - b| ≤ E) :
    |A / a - B / b| ≤ 2 * E / a := by
  have hratio0 : 0 ≤ B / b := div_nonneg hB0 hb.le
  have hratio1 : B / b ≤ 1 := (div_le_one hb).mpr hB1
  have hE : 0 ≤ E := (abs_nonneg _).trans hAB
  have heq : A / a - B / b = ((A - B) + (B / b) * (b - a)) / a := by
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos ha]
  apply div_le_div_of_nonneg_right _ ha.le
  calc |(A - B) + (B / b) * (b - a)| ≤ |A - B| + |(B / b) * (b - a)| :=
      abs_add_le _ _
    _ = |A - B| + (B / b) * |a - b| := by
      rw [abs_mul, abs_of_nonneg hratio0, abs_sub_comm b a]
    _ ≤ E + 1 * E := add_le_add hAB (mul_le_mul hratio1 hab (abs_nonneg _) (by norm_num))
    _ = 2 * E := by ring

/-- Laws of a common observable on two intervals are close in every coordinate
when the endpoint changes are small.
-/
theorem abs_intervalSample_law_sub_le {α : Type*} [DecidableEq α]
    (a b c d : ℤ) (hab : a < b) (hcd : c < d) (hca : c ≤ a) (hdb : d ≤ b)
    (X : ℤ → α) (v : α) :
    |(intervalSample a b hab).law X v - (intervalSample c d hcd).law X v| ≤
      2 * (((b : ℝ) - d) + ((a : ℝ) - c)) / ((b : ℝ) - a) := by
  have ha : (0 : ℝ) < (b : ℝ) - a := by exact_mod_cast sub_pos.mpr hab
  have hb : (0 : ℝ) < (d : ℝ) - c := by exact_mod_cast sub_pos.mpr hcd
  let F : ℤ → ℝ := fun i => if X i = v then 1 else 0
  have hF (i : ℤ) : |F i| ≤ 1 := by dsimp only [F]; split_ifs <;> norm_num
  have hsum := abs_sum_Ico_sub_sum_Ico_le a b c d hca hdb F hF
  have hcard := abs_sum_Ico_sub_sum_Ico_le a b c d hca hdb (fun _ => 1)
    (by intro i; norm_num)
  simp only [sum_const, nsmul_eq_mul, mul_one, card_Ico_real a b hab.le,
    card_Ico_real c d hcd.le] at hcard
  have hB0 : 0 ≤ ∑ i ∈ Ico c d, F i := by
    exact sum_nonneg fun i _ => by dsimp only [F]; split_ifs <;> norm_num
  have hB1 : (∑ i ∈ Ico c d, F i) ≤ (d : ℝ) - c := by
    calc _ ≤ ∑ _i ∈ Ico c d, (1 : ℝ) := sum_le_sum fun i _ => (le_abs_self _).trans (hF i)
      _ = _ := by simp only [sum_const, nsmul_eq_mul, mul_one, card_Ico_real c d hcd.le]
  rw [intervalSample, intervalSample, Sample.uniformOn_law_eq_sum,
    Sample.uniformOn_law_eq_sum, card_Ico_real a b hab.le, card_Ico_real c d hcd.le]
  exact abs_normalized_sub_le ha hb hB0 hB1 hsum hcard

end LambertDigits.Averages
