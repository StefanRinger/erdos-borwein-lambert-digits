import LambertDigits.Poisson.Hits.CountMinus
import LambertDigits.Poisson.Hits.OutsideMinus
import LambertDigits.Arithmetic.Model.MinusRecovery

/-! # Averaged strong window costs of all external minus sources -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

def minusOutsideWindowError (Y η : ℝ) (R : ℕ) (theta : Fin R → ℝ)
    (s : Fin (Q Y)) (n : ℕ) : ℝ :=
  (∑ w ∈ windowFamily (words Y η) (x0 Y) (ell Y) R,
    ‖windowVectorTest theta (fun j =>
        ReadField.hits (MinusArray.fullArithList Y η s n) (w j)) -
      windowVectorTest theta (fun j => fullMinusCount Y η n (w j))‖) /
    (windowFamily (words Y η) (x0 Y) (ell Y) R).card

theorem minus_outside_window_error_le (Y η : ℝ) (R : ℕ) (hR : 0 < R)
    (hJ : 0 < J Y η) (hbreit : 2 * R ≤ ell Y - x0 Y)
    (theta : Fin R → ℝ) (s : Fin (Q Y)) (n : ℕ) :
    minusOutsideWindowError Y η R theta s n ≤
      4 * R * (minusOutsideCells Y η n).card / J Y η := by
  have hJr : (0 : ℝ) < J Y η := by exact_mod_cast hJ
  have hd : (1 / 2 : ℝ) * J Y η ≤
      ((windowFamily (words Y η) (x0 Y) (ell Y) R).card : ℝ) :=
    window_family_density (words Y η) (x0 Y) (ell Y) R hR hbreit
  have hV : (0 : ℝ) < (windowFamily (words Y η) (x0 Y) (ell Y) R).card :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * J Y η) hd
  apply (full_minus_window_error_le Y η R hR s n theta).trans
  apply (div_le_div_iff₀ hV hJr).mpr
  have hm := mul_le_mul_of_nonneg_left hd
    (by positivity : (0 : ℝ) ≤ 4 * R * (minusOutsideCells Y η n).card)
  nlinarith

theorem minus_outside_cells_assembly (Y η : ℝ) :
    (∑ s : Fin (Q Y), initialWeight Y s *
      ∑ n ∈ probe Y, sampleWeight Y s n *
        ((minusOutsideCells Y η n).card : ℝ) / J Y η) =
      MinusArray.outsideMean Y η := by
  simp_rw [mul_div_assoc]
  rw [class_mean_eq_assembly]
  simp_rw [card_minus_outside_cells]
  unfold MinusArray.outsideMean minusOutsideCellTest
  simp only [J, M, Nat.cast_mul]
  simp_rw [← mul_div_assoc, ← sum_div, div_div, mul_sum]
  rw [sum_comm]
  congr 1
  ring

def minusOutsideWindowMean (Y η : ℝ) (R : ℕ) (theta : Fin R → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    ∑ n ∈ probe Y, sampleWeight Y s n * minusOutsideWindowError Y η R theta s n

theorem minus_outside_window_mean_nonneg (Y η : ℝ) (R : ℕ) (theta : Fin R → ℝ) :
    0 ≤ minusOutsideWindowMean Y η R theta := by
  apply sum_nonneg
  intro s _
  apply mul_nonneg (initial_weight_nonneg Y s)
  apply sum_nonneg
  intro n _
  apply mul_nonneg (sample_weight_nonneg Y s n)
  exact div_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _)

theorem minus_outside_window_mean_le (Y η : ℝ) (R : ℕ) (hR : 0 < R)
    (hJ : 0 < J Y η) (hbreit : 2 * R ≤ ell Y - x0 Y) (theta : Fin R → ℝ) :
    minusOutsideWindowMean Y η R theta ≤ 4 * R * MinusArray.outsideMean Y η := by
  unfold minusOutsideWindowMean
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ∑ n ∈ probe Y, sampleWeight Y s n *
          (4 * R * (minusOutsideCells Y η n).card / J Y η) := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      exact sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left
        (minus_outside_window_error_le Y η R hR hJ hbreit theta s n)
        (sample_weight_nonneg Y s n))
    _ = 4 * R * (∑ s : Fin (Q Y), initialWeight Y s *
        ∑ n ∈ probe Y, sampleWeight Y s n *
          ((minusOutsideCells Y η n).card : ℝ) / J Y η) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro n _
      ring
    _ = _ := by rw [minus_outside_cells_assembly]

#print axioms minus_outside_window_error_le
#print axioms minus_outside_cells_assembly
#print axioms minus_outside_window_mean_le

end LambertDigits.Poisson.Hits
