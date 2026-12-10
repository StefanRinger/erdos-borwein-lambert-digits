import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallProfileMean

/-!
# Elementary finite reciprocal sums for the small-factor heights

All estimates are finite. The square sum keeps n=2 exactly and telescopes
the remaining terms; the shifted-square denominator telescopes exactly.
No zeta-function value or numerical approximation is used.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem inv_sq_step_le {x : ℝ} (hx : 1 < x) :
    1 / x ^ 2 ≤ 1 / (x - 1) - 1 / x := by
  have hx0 : 0 < x := by linarith
  have hxm : 0 < x - 1 := by linarith
  calc
    _ ≤ 1 / ((x - 1) * x) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
    _ = _ := by field_simp; ring

theorem sum_range_shift_inv_sq_succ_le (N : ℕ) :
    (∑ k ∈ range (N + 1), 1 / ((k : ℝ) + 2) ^ 2) ≤
      (3 / 4 : ℝ) - 1 / ((N : ℝ) + 2) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      rw [sum_range_succ]
      have hs := inv_sq_step_le (x := (N : ℝ) + 3) (by have hn := Nat.cast_nonneg (α := ℝ) N; linarith)
      have he : (((N + 1 : ℕ) : ℝ) + 2) = (N : ℝ) + 3 := by push_cast; ring
      rw [he]
      have he' : (N : ℝ) + 3 - 1 = (N : ℝ) + 2 := by ring
      rw [he'] at hs
      linarith

theorem sum_range_shift_inv_sq_le (N : ℕ) :
    (∑ k ∈ range N, 1 / ((k : ℝ) + 2) ^ 2) ≤ (3 / 4 : ℝ) := by
  cases N with
  | zero => norm_num
  | succ N =>
      have h := sum_range_shift_inv_sq_succ_le N
      have hz : 0 ≤ 1 / ((N : ℝ) + 2) := by positivity
      linarith

theorem inv_sq_sub_one_eq {x : ℝ} (hx : 1 < x) :
    1 / (x ^ 2 - 1) = (1 / 2 : ℝ) * (1 / (x - 1) - 1 / (x + 1)) := by
  have hxm : x - 1 ≠ 0 := by linarith
  have hxp : x + 1 ≠ 0 := by linarith
  have hxx : x ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

theorem sum_range_shift_inv_sq_sub_one (N : ℕ) :
    (∑ k ∈ range N, 1 / (((k : ℝ) + 2) ^ 2 - 1)) =
      (3 / 4 : ℝ) - (1 / 2) * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 2)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      rw [sum_range_succ, ih, inv_sq_sub_one_eq (by have hn := Nat.cast_nonneg (α := ℝ) N; linarith : 1 < (N : ℝ) + 2)]
      have h1 : (((N + 1 : ℕ) : ℝ) + 1) = (N : ℝ) + 2 := by push_cast; ring
      have h2 : (((N + 1 : ℕ) : ℝ) + 2) = (N : ℝ) + 3 := by push_cast; ring
      have hm : (N : ℝ) + 2 - 1 = (N : ℝ) + 1 := by ring
      have hp : (N : ℝ) + 2 + 1 = (N : ℝ) + 3 := by ring
      rw [h1, h2, hm, hp]
      ring

theorem sum_range_shift_inv_sq_sub_one_le (N : ℕ) :
    (∑ k ∈ range N, 1 / (((k : ℝ) + 2) ^ 2 - 1)) ≤ (3 / 4 : ℝ) := by
  rw [sum_range_shift_inv_sq_sub_one]
  have hz : 0 ≤ (1 / 2 : ℝ) * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 2)) := by positivity
  linarith

theorem sum_shifted_subset_le_range (P : Finset ℕ) (N : ℕ) (f : ℕ → ℝ)
    (hP : ∀ p ∈ P, 2 ≤ p ∧ p ≤ N) (hf : ∀ k, 0 ≤ f k) :
    (∑ p ∈ P, f (p - 2)) ≤ ∑ k ∈ range N, f k := by
  have hinj : ∀ p ∈ P, ∀ q ∈ P, p - 2 = q - 2 → p = q := by
    intro p hp q hq heq
    have hp2 := (hP p hp).1
    have hq2 := (hP q hq).1
    omega
  have hsub : P.image (fun p => p - 2) ⊆ range N := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
    have hp' := hP p hp
    exact mem_range.mpr (by omega)
  rw [← sum_image hinj]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun k hk hnot => hf k)

theorem sum_inv_sq_subset_le_three_quarters (P : Finset ℕ) (N : ℕ)
    (hP : ∀ p ∈ P, 2 ≤ p ∧ p ≤ N) :
    (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ (3 / 4 : ℝ) := by
  have heq : (∑ p ∈ P, 1 / (p : ℝ) ^ 2) =
      ∑ p ∈ P, 1 / (((p - 2 : ℕ) : ℝ) + 2) ^ 2 := by
    apply sum_congr rfl
    intro p hp
    have hc : (((p - 2 : ℕ) : ℝ) + 2) = (p : ℝ) := by
      rw [Nat.cast_sub (hP p hp).1]
      norm_num
    rw [hc]
  rw [heq]
  exact (sum_shifted_subset_le_range P N (fun k => 1 / ((k : ℝ) + 2) ^ 2)
    hP (fun k => by positivity)).trans (sum_range_shift_inv_sq_le N)

theorem sum_inv_sq_sub_one_subset_le_three_quarters (P : Finset ℕ) (N : ℕ)
    (hP : ∀ p ∈ P, 2 ≤ p ∧ p ≤ N) :
    (∑ p ∈ P, 1 / ((p : ℝ) ^ 2 - 1)) ≤ (3 / 4 : ℝ) := by
  have heq : (∑ p ∈ P, 1 / ((p : ℝ) ^ 2 - 1)) =
      ∑ p ∈ P, 1 / ((((p - 2 : ℕ) : ℝ) + 2) ^ 2 - 1) := by
    apply sum_congr rfl
    intro p hp
    have hc : (((p - 2 : ℕ) : ℝ) + 2) = (p : ℝ) := by
      rw [Nat.cast_sub (hP p hp).1]
      norm_num
    rw [hc]
  rw [heq]
  apply (sum_shifted_subset_le_range P N (fun k => 1 / (((k : ℝ) + 2) ^ 2 - 1)) hP ?_).trans
    (sum_range_shift_inv_sq_sub_one_le N)
  intro k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  apply div_nonneg (by norm_num)
  nlinarith

theorem sum_smallPrime_inv_sq_le_three_quarters (T : ℕ) :
    (∑ p ∈ smallPrimeWindow T, 1 / (p : ℝ) ^ 2) ≤ (3 / 4 : ℝ) := by
  exact sum_inv_sq_subset_le_three_quarters _ T fun p hp =>
    ⟨(mem_smallPrimeWindow.mp hp).1.two_le, (mem_smallPrimeWindow.mp hp).2⟩

theorem sum_smallPrime_inv_sq_sub_one_le_three_quarters (T : ℕ) :
    (∑ p ∈ smallPrimeWindow T, 1 / ((p : ℝ) ^ 2 - 1)) ≤ (3 / 4 : ℝ) := by
  exact sum_inv_sq_sub_one_subset_le_three_quarters _ T fun p hp =>
    ⟨(mem_smallPrimeWindow.mp hp).1.two_le, (mem_smallPrimeWindow.mp hp).2⟩

theorem sum_smallPrime_EB4_height_le_three_halves (T : ℕ) :
    (∑ p ∈ smallPrimeWindow T, (1 / (p : ℝ) ^ 2 + 1 / ((p : ℝ) ^ 2 - 1))) ≤ (3 / 2 : ℝ) := by
  rw [sum_add_distrib]
  linarith [sum_smallPrime_inv_sq_le_three_quarters T,
    sum_smallPrime_inv_sq_sub_one_le_three_quarters T]

end LambertDigits.Digits.Foundation.Resonant
