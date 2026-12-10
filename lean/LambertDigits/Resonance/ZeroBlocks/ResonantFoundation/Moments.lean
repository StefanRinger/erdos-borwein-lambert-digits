import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A short universal Touchard bound

The coefficient estimate follows directly from the Stirling recurrence.
No enumeration of set partitions, asymptotic estimate, or analytic moment
generating function is needed for the polynomial inequality.
-/

open Finset

namespace LambertDigits.Digits.Foundation.Resonant

theorem stirlingSecond_le_choose_pow (n k : ℕ) :
    Nat.stirlingSecond n k ≤ n.choose k * n ^ (n - k) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
      cases k with
      | zero => simp
      | succ k =>
          by_cases hkn : k + 1 ≤ n
          · have hfirst :
                (k + 1) * (n.choose (k + 1) * n ^ (n - (k + 1))) ≤
                  n.choose (k + 1) * (n + 1) ^ (n - k) := by
              calc
                _ ≤ (n + 1) * (n.choose (k + 1) * (n + 1) ^ (n - (k + 1))) :=
                  Nat.mul_le_mul (by omega)
                    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) _))
                _ = _ := by
                  rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ]
                  ring
            have hsecond : n.choose k * n ^ (n - k) ≤
                n.choose k * (n + 1) ^ (n - k) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) _)
            rw [Nat.stirlingSecond_succ_succ, Nat.choose_succ_succ, Nat.succ_sub_succ]
            calc
              _ ≤ (k + 1) * (n.choose (k + 1) * n ^ (n - (k + 1))) +
                  n.choose k * n ^ (n - k) :=
                Nat.add_le_add (Nat.mul_le_mul_left (k + 1) (ih (k + 1))) (ih k)
              _ ≤ n.choose (k + 1) * (n + 1) ^ (n - k) +
                  n.choose k * (n + 1) ^ (n - k) := Nat.add_le_add hfirst hsecond
              _ = _ := by ring
          · rcases lt_or_eq_of_le (show n ≤ k by omega) with hnk | hnk
            · simp [Nat.stirlingSecond_eq_zero_of_lt (Nat.succ_lt_succ hnk),
                Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hnk)]
            · subst k
              simp [Nat.stirlingSecond_self]

noncomputable def touchard (q : ℕ) (μ : ℝ) : ℝ :=
  ∑ m ∈ range (q + 1), (Nat.stirlingSecond q m : ℝ) * μ ^ m

theorem touchard_nonneg (q : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) : 0 ≤ touchard q μ := by
  unfold touchard
  exact sum_nonneg (fun m hm => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hμ _))

theorem touchard_le_pow (q : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    touchard q μ ≤ (μ + q) ^ q := by
  unfold touchard
  calc
    _ ≤ ∑ m ∈ range (q + 1),
        ((q.choose m : ℝ) * (q : ℝ) ^ (q - m)) * μ ^ m := by
      apply sum_le_sum
      intro m hm
      have hs : (Nat.stirlingSecond q m : ℝ) ≤
          (q.choose m : ℝ) * (q : ℝ) ^ (q - m) := by
        exact_mod_cast stirlingSecond_le_choose_pow q m
      exact mul_le_mul_of_nonneg_right hs (pow_nonneg hμ m)
    _ = (μ + q) ^ q := by
      rw [add_pow]
      apply sum_congr rfl
      intro m hm
      ring

theorem mul_descFactorial (z m : ℕ) :
    z * z.descFactorial m = z.descFactorial (m + 1) + m * z.descFactorial m := by
  by_cases hm : m ≤ z
  · rw [Nat.descFactorial_succ, ← Nat.add_mul, Nat.sub_add_cancel hm]
  · have hlt : z < m := Nat.lt_of_not_ge hm
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt,
      Nat.descFactorial_eq_zero_iff_lt.mpr (show z < m + 1 by omega)]
    simp

theorem power_eq_stirling_descFactorial (z q : ℕ) :
    z ^ q = ∑ m ∈ range (q + 1), Nat.stirlingSecond q m * z.descFactorial m := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hshift :
          (∑ m ∈ range (q + 1), (m + 1) * Nat.stirlingSecond q (m + 1) *
            z.descFactorial (m + 1)) =
          ∑ m ∈ range (q + 1), m * Nat.stirlingSecond q m * z.descFactorial m := by
        let g : ℕ → ℕ := fun m => m * Nat.stirlingSecond q m * z.descFactorial m
        change (∑ m ∈ range (q + 1), g (m + 1)) = ∑ m ∈ range (q + 1), g m
        calc
          _ = ∑ m ∈ range (q + 2), g m := by
            rw [sum_range_succ' g (q + 1)]
            simp [g]
          _ = _ := by
            rw [show q + 2 = (q + 1) + 1 by omega, sum_range_succ]
            simp [g, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self q)]
      calc
        z ^ (q + 1) = z * z ^ q := by rw [pow_succ]; ring
        _ = ∑ m ∈ range (q + 1), Nat.stirlingSecond q m * (z * z.descFactorial m) := by
          rw [ih, mul_sum]
          apply sum_congr rfl
          intro m hm
          ring
        _ = (∑ m ∈ range (q + 1), Nat.stirlingSecond q m * z.descFactorial (m + 1)) +
            ∑ m ∈ range (q + 1), m * Nat.stirlingSecond q m * z.descFactorial m := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro m hm
          rw [mul_descFactorial]
          ring
        _ = (∑ m ∈ range (q + 1), Nat.stirlingSecond q m * z.descFactorial (m + 1)) +
            ∑ m ∈ range (q + 1), (m + 1) * Nat.stirlingSecond q (m + 1) *
              z.descFactorial (m + 1) := by rw [hshift]
        _ = ∑ m ∈ range (q + 1), Nat.stirlingSecond (q + 1) (m + 1) *
            z.descFactorial (m + 1) := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro m hm
          rw [Nat.stirlingSecond_succ_succ]
          ring
        _ = ∑ m ∈ range ((q + 1) + 1), Nat.stirlingSecond (q + 1) m *
            z.descFactorial m := by
          rw [sum_range_succ' (fun m => Nat.stirlingSecond (q + 1) m *
            z.descFactorial m) (q + 1)]
          simp

theorem power_eq_stirling_descFactorial_real (z q : ℕ) :
    (z : ℝ) ^ q = ∑ m ∈ range (q + 1),
      (Nat.stirlingSecond q m : ℝ) * (z.descFactorial m : ℝ) := by
  exact_mod_cast power_eq_stirling_descFactorial z q

theorem finite_moment_expansion {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (Z : ι → ℕ) (q : ℕ) :
    (∑ i ∈ s, w i * (Z i : ℝ) ^ q) =
      ∑ m ∈ range (q + 1), (Nat.stirlingSecond q m : ℝ) *
        (∑ i ∈ s, w i * ((Z i).descFactorial m : ℝ)) := by
  simp_rw [power_eq_stirling_descFactorial_real, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro i hi
  ring

theorem finite_moment_le_touchard {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (Z : ι → ℕ) (q : ℕ) (μ : ℝ)
    (hfactorial : ∀ m ∈ range (q + 1),
      (∑ i ∈ s, w i * ((Z i).descFactorial m : ℝ)) ≤ μ ^ m) :
    (∑ i ∈ s, w i * (Z i : ℝ) ^ q) ≤ touchard q μ := by
  rw [finite_moment_expansion]
  unfold touchard
  exact sum_le_sum fun m hm =>
    mul_le_mul_of_nonneg_left (hfactorial m hm) (Nat.cast_nonneg _)

theorem finite_moment_le_pow {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (Z : ι → ℕ) (q : ℕ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hfactorial : ∀ m ∈ range (q + 1),
      (∑ i ∈ s, w i * ((Z i).descFactorial m : ℝ)) ≤ μ ^ m) :
    (∑ i ∈ s, w i * (Z i : ℝ) ^ q) ≤ (μ + q) ^ q :=
  (finite_moment_le_touchard s w Z q μ hfactorial).trans (touchard_le_pow q hμ)

end LambertDigits.Digits.Foundation.Resonant
