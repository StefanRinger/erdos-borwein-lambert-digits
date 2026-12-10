import LambertDigits.Foundations.Canonical.Poisson_Hits.CountTau

/-! # Averaged strong window costs of all exterior tau sources -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

def tauOutsideWindowError (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (theta : Fin (R * TauArray.G R) → ℝ)
    (s : Fin (Q Y)) (n : ℕ) : ℝ :=
  (∑ w ∈ markedWindowFamily (words Y η) (x0 Y) (ell Y) R (TauArray.G R),
    ‖windowVectorTest theta (fun j =>
        ReadField.hits (TauArray.fullArithList Y η R hR s n) (w j)) -
      windowVectorTest theta (fun j => fullTauCount Y η R n (w j))‖) /
    (markedWindowFamily (words Y η) (x0 Y) (ell Y) R (TauArray.G R)).card

theorem tau_outside_window_error_le (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (hJ : 0 < J Y η) (hbreit : 2 * R ≤ ell Y - x0 Y)
    (theta : Fin (R * TauArray.G R) → ℝ) (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) :
    tauOutsideWindowError Y η R hR theta s n ≤
      4 * R * (tauOutsideCells Y η n).card / J Y η := by
  have hJr : (0 : ℝ) < J Y η := by exact_mod_cast hJ
  have hd : (1 / 2 : ℝ) * J Y η ≤
      ((windowFamily (words Y η) (x0 Y) (ell Y) R).card : ℝ) :=
    window_family_density (words Y η) (x0 Y) (ell Y) R hR hbreit
  have hV : (0 : ℝ) < (windowFamily (words Y η) (x0 Y) (ell Y) R).card :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * J Y η) hd
  apply (full_tau_window_error_le Y η R hR s n hn hdQ theta).trans
  apply (div_le_div_iff₀ hV hJr).mpr
  have hm := mul_le_mul_of_nonneg_left hd
    (by positivity : (0 : ℝ) ≤ 4 * R * (tauOutsideCells Y η n).card)
  nlinarith

theorem tau_outside_cells_assembly (Y η : ℝ) :
    (∑ s : Fin (Q Y), initialWeight Y s *
      ∑ n ∈ probe Y, sampleWeight Y s n *
        ((tauOutsideCells Y η n).card : ℝ) / J Y η) =
      tauOutsideMean Y η := by
  simp_rw [mul_div_assoc]
  rw [class_mean_eq_assembly]
  simp_rw [card_tau_outside_cells]
  unfold tauOutsideMean tauOutsideCellTest
  simp only [J, M, Nat.cast_mul]
  simp_rw [← mul_div_assoc, ← sum_div, div_div, mul_sum]
  rw [sum_comm]
  congr 1
  ring

def tauOutsideWindowMean (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (theta : Fin (R * TauArray.G R) → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    ∑ n ∈ probe Y, sampleWeight Y s n * tauOutsideWindowError Y η R hR theta s n

theorem tau_outside_window_mean_nonneg (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (theta : Fin (R * TauArray.G R) → ℝ) :
    0 ≤ tauOutsideWindowMean Y η R hR theta := by
  apply sum_nonneg
  intro s _
  apply mul_nonneg (initial_weight_nonneg Y s)
  apply sum_nonneg
  intro n _
  apply mul_nonneg (sample_weight_nonneg Y s n)
  exact div_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _)

theorem tau_outside_window_mean_le (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (hJ : 0 < J Y η) (hbreit : 2 * R ≤ ell Y - x0 Y) (theta : Fin (R * TauArray.G R) → ℝ)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) :
    tauOutsideWindowMean Y η R hR theta ≤ 4 * R * tauOutsideMean Y η := by
  unfold tauOutsideWindowMean
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ∑ n ∈ probe Y, sampleWeight Y s n *
          (4 * R * (tauOutsideCells Y η n).card / J Y η) := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      apply sum_le_sum
      intro n _
      by_cases hz : sampleWeight Y s n = 0
      · simp only [hz, zero_mul, le_refl]
      · have hn : n % Q Y = s.val := by
          by_contra hnot
          exact hz (by simp [sampleWeight, classSample, hnot])
        exact mul_le_mul_of_nonneg_left
          (tau_outside_window_error_le Y η R hR hJ hbreit theta s n hn hdQ)
          (sample_weight_nonneg Y s n)
    _ = 4 * R * (∑ s : Fin (Q Y), initialWeight Y s *
        ∑ n ∈ probe Y, sampleWeight Y s n *
          ((tauOutsideCells Y η n).card : ℝ) / J Y η) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro n _
      ring
    _ = _ := by rw [tau_outside_cells_assembly]

#print axioms tau_outside_window_error_le
#print axioms tau_outside_cells_assembly
#print axioms tau_outside_window_mean_le

end LambertDigits.Poisson.Hits
