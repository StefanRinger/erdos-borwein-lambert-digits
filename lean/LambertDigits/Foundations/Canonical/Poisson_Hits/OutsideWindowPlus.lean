import LambertDigits.Foundations.Canonical.Poisson_Hits.CountPlus
import LambertDigits.Poisson.Hits.OutsidePlus
import LambertDigits.Arithmetic.Model.RecoveryMean

/-! # Averaged strong window costs of all exterior plus sources -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

def plusOutsideWindowError (Y η : ℝ) (R : ℕ) (theta : Fin R → ℝ)
    (s : Fin (Q Y)) (n : ℕ) : ℝ :=
  (∑ w ∈ windowFamily (words Y η) (x0 Y) (ell Y) R,
    ‖windowVectorTest theta (fun j =>
        ReadField.hits (PaperArray.fullArithList Y η s n) (w j)) -
      windowVectorTest theta (fun j => fullPlusCount Y η n (w j))‖) /
    (windowFamily (words Y η) (x0 Y) (ell Y) R).card

theorem plus_outside_window_error_le (Y η : ℝ) (R : ℕ) (hR : 0 < R)
    (hJ : 0 < J Y η) (hbreit : 2 * R ≤ ell Y - x0 Y)
    (theta : Fin R → ℝ) (s : Fin (Q Y)) (n : ℕ) :
    plusOutsideWindowError Y η R theta s n ≤
      4 * R * (plusOutsideCells Y η n).card / J Y η := by
  have hJr : (0 : ℝ) < J Y η := by exact_mod_cast hJ
  have hd : (1 / 2 : ℝ) * J Y η ≤
      ((windowFamily (words Y η) (x0 Y) (ell Y) R).card : ℝ) :=
    window_family_density (words Y η) (x0 Y) (ell Y) R hR hbreit
  have hV : (0 : ℝ) < (windowFamily (words Y η) (x0 Y) (ell Y) R).card :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * J Y η) hd
  apply (full_plus_window_error_le Y η R hR s n theta).trans
  apply (div_le_div_iff₀ hV hJr).mpr
  have hm := mul_le_mul_of_nonneg_left hd
    (by positivity : (0 : ℝ) ≤ 4 * R * (plusOutsideCells Y η n).card)
  nlinarith

theorem plus_outside_cells_assembly (Y η : ℝ) :
    (∑ s : Fin (Q Y), initialWeight Y s *
      ∑ n ∈ probe Y, sampleWeight Y s n *
        ((plusOutsideCells Y η n).card : ℝ) / J Y η) =
      PaperArray.outsideMean Y η := by
  simp_rw [mul_div_assoc]
  rw [class_mean_eq_assembly]
  simp_rw [card_plus_outside_cells]
  unfold PaperArray.outsideMean outsideCellTest
  simp only [J, M, Nat.cast_mul]
  simp_rw [← mul_div_assoc, ← sum_div, div_div, mul_sum]
  rw [sum_comm]
  congr 1
  ring

def plusOutsideWindowMean (Y η : ℝ) (R : ℕ) (theta : Fin R → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    ∑ n ∈ probe Y, sampleWeight Y s n * plusOutsideWindowError Y η R theta s n

theorem plus_outside_window_mean_nonneg (Y η : ℝ) (R : ℕ) (theta : Fin R → ℝ) :
    0 ≤ plusOutsideWindowMean Y η R theta := by
  apply sum_nonneg
  intro s _
  apply mul_nonneg (initial_weight_nonneg Y s)
  apply sum_nonneg
  intro n _
  apply mul_nonneg (sample_weight_nonneg Y s n)
  exact div_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _)

theorem plus_outside_window_mean_le (Y η : ℝ) (R : ℕ) (hR : 0 < R)
    (hJ : 0 < J Y η) (hbreit : 2 * R ≤ ell Y - x0 Y) (theta : Fin R → ℝ) :
    plusOutsideWindowMean Y η R theta ≤ 4 * R * PaperArray.outsideMean Y η := by
  unfold plusOutsideWindowMean
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ∑ n ∈ probe Y, sampleWeight Y s n *
          (4 * R * (plusOutsideCells Y η n).card / J Y η) := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      exact sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left
        (plus_outside_window_error_le Y η R hR hJ hbreit theta s n)
        (sample_weight_nonneg Y s n))
    _ = 4 * R * (∑ s : Fin (Q Y), initialWeight Y s *
        ∑ n ∈ probe Y, sampleWeight Y s n *
          ((plusOutsideCells Y η n).card : ℝ) / J Y η) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro n _
      ring
    _ = _ := by rw [plus_outside_cells_assembly]

#print axioms plus_outside_window_error_le
#print axioms plus_outside_cells_assembly
#print axioms plus_outside_window_mean_le

end LambertDigits.Poisson.Hits
