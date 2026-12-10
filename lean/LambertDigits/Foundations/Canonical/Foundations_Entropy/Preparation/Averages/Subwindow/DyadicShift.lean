import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.DyadicComparison

/-!
# Shift stability of dyadic finite laws

The corner offsets and the word-entropy lemma use only fixed integer shifts.
Their effect is a boundary error, uniformly for arbitrary finite observables.
-/

open Finset

namespace LambertDigits.Averages

/-- Translating an integer interval translates its finite sum exactly. -/
theorem sum_Ico_add_int (a b h : ℤ) (F : ℤ → ℝ) :
    (∑ n ∈ Ico a b, F (n + h)) = ∑ n ∈ Ico (a + h) (b + h), F n := by
  apply sum_bij (fun n _ => n + h)
  · intro n hn
    obtain ⟨hn1, hn2⟩ := mem_Ico.mp hn
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro n _ m _ hnm
    omega
  · intro n hn
    obtain ⟨hn1, hn2⟩ := mem_Ico.mp hn
    exact ⟨n - h, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intros
    rfl

/-- A shifted observable has exactly the law of the original observable on the
translated integer interval. -/
theorem intervalSample_law_add {α : Type*} [DecidableEq α]
    (a b h : ℤ) (hab : a < b) (X : ℤ → α) (v : α) :
    (intervalSample a b hab).law (fun n => X (n + h)) v =
      (intervalSample (a + h) (b + h) (by omega)).law X v := by
  rw [intervalSample, intervalSample, Sample.uniformOn_law_eq_sum,
    Sample.uniformOn_law_eq_sum, sum_Ico_add_int a b h (fun n => if X n = v then 1 else 0),
    card_Ico_real a b hab.le, card_Ico_real (a + h) (b + h) (by omega)]
  push_cast
  congr 1
  ring

/-- Every atom of a dyadic law changes by at most `8h/N` under a nonnegative
integer shift `h` (Theorem and Proposition).
-/
theorem abs_dyadic_law_shift_sub_le {α : Type*} [DecidableEq α]
    {N : ℝ} (hN : 2 ≤ N) (h : ℕ) (X : ℤ → α) (v : α) :
    |(progressionSample N 1 0 (by decide) (by simpa using hN)).law
        (fun n => X (n + h)) v -
      (progressionSample N 1 0 (by decide) (by simpa using hN)).law X v| ≤
        8 * (h : ℝ) / N := by
  have hNpos : 0 < N := by linarith
  rw [progressionSample_one_law_eq hN, progressionSample_one_law_eq hN,
    intervalSample_law_add]
  have hab := dyadicIntEndpoints_lt hN
  have hbound := abs_intervalSample_law_sub_le (⌊N⌋ + 1 + h) (⌊2 * N⌋ + 1 + h)
    (⌊N⌋ + 1) (⌊2 * N⌋ + 1) (by omega) hab (by omega) (by omega) X v
  have heq : 2 * ((((⌊2 * N⌋ + 1 + h : ℤ) : ℝ) - (⌊2 * N⌋ + 1 : ℤ)) +
      (((⌊N⌋ + 1 + h : ℤ) : ℝ) - (⌊N⌋ + 1 : ℤ))) /
      (((⌊2 * N⌋ + 1 + h : ℤ) : ℝ) - (⌊N⌋ + 1 + h : ℤ)) =
      4 * (h : ℝ) / (((⌊2 * N⌋ + 1 : ℤ) : ℝ) - (⌊N⌋ + 1 : ℤ)) := by
    push_cast
    ring
  rw [heq] at hbound
  calc _ ≤ _ := hbound
    _ ≤ (4 * (h : ℝ)) / (N / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (dyadicInt_length_lower hN)
    _ = _ := by ring

/-- The full corner map `ceil(n/d)+h` is close to the ordinary law at scale
`N/d`, with an explicit observable-independent boundary error.
-/
theorem abs_dyadic_law_ceil_shift_sub_le {α : Type*} [DecidableEq α]
    {N : ℝ} {d : ℕ} (hd : 0 < d) (hN : 2 ≤ N) (hNd : 2 ≤ N / d)
    (h : ℕ) (X : ℤ → α) (v : α) :
    |(progressionSample N 1 0 (by decide) (by simpa using hN)).law
        (fun n => X (⌈(n : ℝ) / d⌉ + h)) v -
      (progressionSample (N / d) 1 0 (by decide) (by simpa using hNd)).law X v| ≤
        8 * (d : ℝ) * (1 + h) / N := by
  have h₁ := abs_dyadic_law_ceil_sub_le hd hN hNd (fun n => X (n + h)) v
  have h₂ := abs_dyadic_law_shift_sub_le hNd h X v
  calc _ ≤ |(progressionSample N 1 0 (by decide) (by simpa using hN)).law
        (fun n => X (⌈(n : ℝ) / d⌉ + h)) v -
      (progressionSample (N / d) 1 0 (by decide) (by simpa using hNd)).law
        (fun n => X (n + h)) v| +
      |(progressionSample (N / d) 1 0 (by decide) (by simpa using hNd)).law
        (fun n => X (n + h)) v -
      (progressionSample (N / d) 1 0 (by decide) (by simpa using hNd)).law X v| :=
        abs_sub_le _ _ _
    _ ≤ 8 * (d : ℝ) / N + 8 * (h : ℝ) / (N / d) := add_le_add h₁ h₂
    _ = _ := by rw [div_div_eq_mul_div]; ring

end LambertDigits.Averages
