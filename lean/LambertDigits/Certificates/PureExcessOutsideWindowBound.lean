import LambertDigits.Certificates.PureExcessOutsideWindow
import LambertDigits.Certificates.PureExcessOutsideBound

/-! The complete exterior-window restoration vanishes on the original scales. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectRestoration
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open LambertDigits.Binary PureDirectTargets PureDirectArithmetic PureDirectOutside PureDirectModel
set_option backward.isDefEq.respectTransparency false

variable {a r t : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)
  (hq : 0 < phasePeriod r t)

theorem outsideCells_mean (Y η : ℝ) :
    (∑ s : Fin (Q Y), initialWeight Y s *
      ∑ n ∈ probe Y, sampleWeight Y s n *
        ((outsideCells r t Y η n).card : ℝ) / cellCount r Y η) = directOutsideMean r t Y η := by
  simp_rw [mul_div_assoc]
  rw [class_mean_eq_assembly]
  simp_rw [card_outsideCells]
  unfold directOutsideMean physicalOutsideCellTest
  simp only [cellCount, M, Nat.cast_mul]
  simp_rw [← mul_div_assoc, ← sum_div, div_div, mul_sum]
  rw [sum_comm]
  congr 1
  ring

theorem outsideWindowMean_le (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (R : ℕ) (hR : 0 < R) (hJ : 0 < cellCount r Y η)
    (hwide : 2 * R ≤ r*ell Y-r*x0 Y)
    (θ : Fin (R * size (r := r) (t := t) d sites k₀) → ℝ)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hperiod : ∀ v ∈ words Y η,
      FiniteEncoding.finiteLabelPeriod sites k₀ (phasePeriod r t) ∣ Q Y / v) :
    outsideWindowMean d sites k₀ hq Y η R θ ≤ 4 * R * directOutsideMean r t Y η := by
  unfold outsideWindowMean
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s * ∑ n ∈ probe Y,
        sampleWeight Y s n * (4 * R * (outsideCells r t Y η n).card / cellCount r Y η) := by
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
          (outsideWindowError_le d sites k₀ hq hprime Y η R hR hJ hwide θ s n hn hdQ hperiod)
          (sample_weight_nonneg Y s n)
    _ = 4 * R * (∑ s : Fin (Q Y), initialWeight Y s *
        ∑ n ∈ probe Y, sampleWeight Y s n *
          ((outsideCells r t Y η n).card : ℝ) / cellCount r Y η) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro n _
      ring
    _ = _ := by rw [outsideCells_mean]

/-- All actual exterior sources disappear, with no change of dilation scales. -/
theorem outsideWindowMean_tendsto (hr : 0 < r)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (R : ℕ) (hR : 0 < R)
    (θ : ℝ → Fin (R * size (r := r) (t := t) d sites k₀) → ℝ) :
    Tendsto (fun Y => outsideWindowMean d sites k₀ hq Y (1/2) R (θ Y)) atTop (𝓝 0) := by
  have hper := fixedPeriod_dvd_quotient_eventually
    (FiniteEncoding.finiteLabelPeriod sites k₀ (phasePeriod r t))
    (Nat.mul_pos hq (FiniteEncoding.valuationPeriod_pos k₀ hprime))
  apply squeeze_zero' (Eventually.of_forall fun Y =>
    outsideWindowMean_nonneg d sites k₀ hq Y (1/2) R (θ Y))
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
      nu_tendsto.eventually_ge_atTop 1, minus_cell_incidence_pos,
      minus_window_width_eventually R, hper] with Y hlam hnu hJ hb hp
    have hdsq : D Y ≤ D Y^2 := by nlinarith [D_pos Y]
    have hdQ : ∀ v ∈ words Y (1/2), v ∣ Q Y := fun v hv =>
      dvd_Q_of_le_D_sq hlam hnu (dilations_pos hv) ((dilations_le hv).trans hdsq)
    have hperiod : ∀ v ∈ words Y (1/2),
        FiniteEncoding.finiteLabelPeriod sites k₀ (phasePeriod r t) ∣ Q Y/v :=
      fun v hv => hp v (dilations_pos hv) (dilations_le hv)
    have hwide : 2*R ≤ r*ell Y-r*x0 Y := by
      rw [← Nat.mul_sub_left_distrib]
      exact hb.trans (Nat.le_mul_of_pos_left _ hr)
    have hJp : 0 < cellCount r Y (1/2) := by
      rw [cellCount_eq]
      exact Nat.mul_pos hr hJ.1
    exact outsideWindowMean_le d sites k₀ hq hprime Y (1/2) R hR hJp hwide (θ Y) hdQ hperiod
  · simpa only [mul_zero] using
      (outsideMean_full_tendsto hr t).const_mul (4*(R : ℝ))

end LambertDigits.Certificates.PureDirectRestoration

#print axioms LambertDigits.Certificates.PureDirectRestoration.outsideWindowMean_tendsto
