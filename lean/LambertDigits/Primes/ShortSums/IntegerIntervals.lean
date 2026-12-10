import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integers in real intervals: exact finite representatives -/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Primes.ShortSums

def integerInterval (a b : ℝ) : Finset ℤ := Finset.Icc (Int.ceil a) (Int.floor b)

theorem mem_integer_interval {a b : ℝ} {d : ℤ} :
    d ∈ integerInterval a b ↔ a ≤ (d : ℝ) ∧ (d : ℝ) ≤ b := by
  simp only [integerInterval, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

theorem card_integer_interval_le {a b : ℝ} (hab : a ≤ b) :
    ((integerInterval a b).card : ℝ) ≤ b - a + 1 := by
  have hdis : Int.ceil a ≤ Int.floor b + 1 :=
    (Int.ceil_mono hab).trans (Int.ceil_le_floor_add_one b)
  have hz := Int.card_Icc_of_le (Int.ceil a) (Int.floor b) hdis
  have hr : ((integerInterval a b).card : ℝ) =
      (Int.floor b : ℝ) + 1 - (Int.ceil a : ℝ) := by exact_mod_cast hz
  rw [hr]
  linarith [Int.floor_le b, Int.le_ceil a]

def integerWindow (K : ℝ) : Finset ℤ := Finset.Icc (-Int.floor K) (Int.floor K)

theorem integer_window_eq (K : ℝ) : integerWindow K = integerInterval (-K) K := by
  simp only [integerWindow, integerInterval, Int.ceil_neg]

theorem mem_integer_window {K : ℝ} {d : ℤ} :
    d ∈ integerWindow K ↔ |(d : ℝ)| ≤ K := by
  rw [integer_window_eq, mem_integer_interval, abs_le]

theorem card_integer_window_le {K : ℝ} (hK : 0 ≤ K) :
    ((integerWindow K).card : ℝ) ≤ 2 * K + 1 := by
  rw [integer_window_eq]
  have h := card_integer_interval_le (a := -K) (b := K) (by linarith)
  linarith

#print axioms card_integer_interval_le
#print axioms card_integer_window_le

end LambertDigits.Primes.ShortSums
