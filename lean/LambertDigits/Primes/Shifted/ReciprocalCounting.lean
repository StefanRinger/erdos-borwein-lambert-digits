import LambertDigits.Primes.Shifted.Definitions
import LambertDigits.Primes.Shifted.MertensBounds
import LambertDigits.Rates.ErdosNumerics

/-! # Reciprocal mass from a logarithmic counting bound

The squaring-shell estimate in `lem:ew` is proved by finite
summation by parts; no unproved asymptotic partial summation is assumed.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- A positive prefix sum. -/
def positivePrefixSum (f : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, f n

theorem positivePrefixSum_succ (f : ℕ → ℝ) (N : ℕ) :
    positivePrefixSum f (N + 1) = positivePrefixSum f N + f (N + 1) := by
  exact sum_Icc_succ_top (by omega : 1 ≤ N + 1) f

/-- Exact finite summation by parts on a tail interval. -/
theorem partial_summation_Ioc (f w : ℕ → ℝ) {Y X : ℕ} (hYX : Y ≤ X) :
    (∑ a ∈ Ioc Y X, f a * w a) =
      positivePrefixSum f X * w X - positivePrefixSum f Y * w Y +
        ∑ n ∈ Ico Y X, positivePrefixSum f n * (w n - w (n + 1)) := by
  induction X, hYX using Nat.le_induction with
  | base => simp
  | succ X hYX ih =>
    rw [sum_Ioc_succ_top hYX, sum_Ico_succ_top hYX, positivePrefixSum_succ, ih]
    ring

/-- The indicator prefix is the exact supported counting function. -/
theorem positivePrefixSum_indicator (S : Set ℕ) (X : ℕ) :
    positivePrefixSum (fun n => if n ∈ S then 1 else 0) X =
      (((Icc 1 X).filter (fun n => n ∈ S)).card : ℝ) := by
  simp [positivePrefixSum]

/-- `lem:ew`: a logarithmic counting bound gives uniformly bounded
reciprocal mass between one cutoff and its square.
-/
theorem reciprocal_mass_squaring_shell (S : Set ℕ) {C : ℝ} (hC : 0 < C)
    (hcount : ∀ X : ℕ, 2 ≤ X →
      (((Icc 1 X).filter (fun n => n ∈ S)).card : ℝ) ≤ C * X / Real.log X)
    {Y : ℕ} (hY : 3 ≤ Y) :
    (∑ a ∈ (Ioc Y (Y ^ 2)).filter (fun a => a ∈ S), (1 : ℝ) / a) ≤ 4 * C := by
  let f : ℕ → ℝ := fun n => if n ∈ S then 1 else 0
  let A := positivePrefixSum f
  have hA0 (n : ℕ) : 0 ≤ A n := by
    dsimp [A, positivePrefixSum, f]
    positivity
  have hAb (n : ℕ) (hn : 2 ≤ n) : A n ≤ C * n / Real.log n := by
    simpa only [A, f, positivePrefixSum_indicator] using hcount n hn
  have hY0 : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlY : 1 ≤ Real.log (Y : ℝ) := by
    have hl3 := LambertDigits.Rates.erdos_log_three_lower
    have hh : Real.log (3 : ℝ) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hY)
    linarith
  have hlY0 : 0 < Real.log (Y : ℝ) := by linarith
  have hYY : Y ≤ Y ^ 2 := by nlinarith
  have hY2 : 2 ≤ Y ^ 2 := by nlinarith
  have hlog2 : Real.log ((Y ^ 2 : ℕ) : ℝ) = 2 * Real.log (Y : ℝ) := by
    simp [Real.log_pow]
  have hfirst : A (Y ^ 2) * (1 / ((Y ^ 2 : ℕ) : ℝ)) ≤ C / Real.log Y := by
    have hh := mul_le_mul_of_nonneg_right (hAb (Y ^ 2) hY2)
      (show 0 ≤ 1 / ((Y ^ 2 : ℕ) : ℝ) by positivity)
    have heq : C * ((Y ^ 2 : ℕ) : ℝ) / Real.log ((Y ^ 2 : ℕ) : ℝ) *
        (1 / ((Y ^ 2 : ℕ) : ℝ)) = C / Real.log ((Y ^ 2 : ℕ) : ℝ) := by field_simp
    rw [heq, hlog2] at hh
    exact hh.trans (div_le_div_of_nonneg_left hC.le hlY0 (by linarith))
  have hterm (n : ℕ) (hn : n ∈ Ico Y (Y ^ 2)) :
      A n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) ≤
        (C / Real.log Y) * (1 / ((n + 1 : ℕ) : ℝ)) := by
    have hnY : Y ≤ n := (mem_Ico.mp hn).1
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnp0 : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hdiff : 0 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
      apply sub_nonneg.mpr
      exact one_div_le_one_div_of_le hn0 (by exact_mod_cast Nat.le_succ n)
    have hl : Real.log (Y : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hY0 (by exact_mod_cast hnY)
    have hh := mul_le_mul_of_nonneg_right (hAb n (by omega)) hdiff
    have heq : C * n / Real.log n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) =
        C / Real.log n * (1 / ((n + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp
      <;> ring
    rw [heq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hC.le hlY0 hl) (by positivity))
  have hrecip : (∑ n ∈ Ico Y (Y ^ 2), 1 / ((n + 1 : ℕ) : ℝ)) ≤
      1 + 2 * Real.log (Y : ℝ) := by
    have hs : (∑ n ∈ Ico Y (Y ^ 2), 1 / ((n + 1 : ℕ) : ℝ)) ≤
        ∑ n ∈ range (Y ^ 2), 1 / ((n + 1 : ℕ) : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn; exact mem_range.mpr (mem_Ico.mp hn).2
      · intro n hn hn'; positivity
    have hh := harmonic_le_one_add_log (Y ^ 2)
    have hid : (harmonic (Y ^ 2) : ℝ) =
        ∑ n ∈ range (Y ^ 2), 1 / ((n + 1 : ℕ) : ℝ) := by
      simp [harmonic, Rat.cast_sum]
    rw [hid, hlog2] at hh
    exact hs.trans hh
  have hab := partial_summation_Ioc f (fun n => (1 : ℝ) / n) hYY
  have hleft : (∑ a ∈ Ioc Y (Y ^ 2), f a * (1 / (a : ℝ))) =
      ∑ a ∈ (Ioc Y (Y ^ 2)).filter (fun a => a ∈ S), (1 : ℝ) / a := by
    simp [f, sum_filter]
  rw [hleft] at hab
  have hs := sum_le_sum hterm
  rw [← mul_sum] at hs
  have hs' := hs.trans (mul_le_mul_of_nonneg_left hrecip (div_nonneg hC.le hlY0.le))
  change _ = A (Y ^ 2) * _ - A Y * _ + _ at hab
  have hdrop : 0 ≤ A Y * (1 / (Y : ℝ)) := mul_nonneg (hA0 Y) (by positivity)
  have hfinal : C / Real.log Y + (C / Real.log Y) * (1 + 2 * Real.log Y) ≤ 4 * C := by
    have heq : C / Real.log Y + (C / Real.log Y) * (1 + 2 * Real.log Y) =
        2 * C + 2 * C / Real.log Y := by field_simp; ring
    rw [heq]
    have hh := div_le_self (by linarith : 0 ≤ 2 * C) hlY
    linarith
  linarith

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.partial_summation_Ioc
#print axioms LambertDigits.Primes.Shifted.reciprocal_mass_squaring_shell
