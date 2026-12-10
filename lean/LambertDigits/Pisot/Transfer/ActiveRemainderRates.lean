import LambertDigits.Pisot.Transfer.ActiveReadField
import LambertDigits.Pisot.Transfer.ActivePivotRates

/-! # A vanishing remainder-entropy budget under active scaling -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Pisot.Transfer

theorem log_active_nu_le_loglog_d {f : ℕ → ℤ} {Y : ℝ}
    (hnu : 16 ≤ activeNu f Y) :
    Real.log (activeNu f Y) ≤
      4 * (1 + Real.log (Real.log (activeD f Y : ℝ))) := by
  obtain ⟨_, hnuX, hDX⟩ := active_reparametrization f Y
  have hlower := LambertDigits.Arithmetic.Model.PaperParameter.log_D_lower
    (Real.exp (Real.exp (activeMass f Y))) (by rwa [hnuX])
  rw [hnuX, hDX] at hlower
  have hnu0 : 0 < activeNu f Y := by linarith
  have hs : 4 ≤ Real.sqrt (activeNu f Y) := by
    nlinarith [Real.sqrt_nonneg (activeNu f Y), Real.sq_sqrt hnu0.le]
  have hloglog : 0 ≤ Real.log (Real.log (activeD f Y : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hh := Real.log_le_log (div_pos (Real.sqrt_pos.mpr hnu0) (by norm_num)) hlower
  rw [Real.log_div (Real.sqrt_pos.mpr hnu0).ne' (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_sqrt hnu0.le] at hh
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

theorem active_density_log_nu_tendsto {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => LambertDigits.Arithmetic.Model.divisorDensity (activeD f Y) * Real.log (activeNu f Y))
      atTop (𝓝 0) := by
  have hmajor := (LambertDigits.Foundations.Entropy.divisor_density_remainder_budget_tendsto.comp (active_d_tendsto hdiv)).const_mul 4
  simp only [mul_zero] at hmajor
  apply squeeze_zero' _ _ hmajor
  · filter_upwards [(active_nu_tendsto hdiv).eventually_ge_atTop 1] with Y hnu
    exact mul_nonneg (LambertDigits.Foundations.Entropy.divisor_density_nonneg _) (Real.log_nonneg hnu)
  · filter_upwards [(active_nu_tendsto hdiv).eventually_ge_atTop 16] with Y hnu
    have hh := mul_le_mul_of_nonneg_left (log_active_nu_le_loglog_d hnu)
      (LambertDigits.Foundations.Entropy.divisor_density_nonneg (activeD f Y))
    simpa only [Function.comp_apply, mul_left_comm] using hh

/-- The read-mask entropy cost per offset really vanishes on the active scale. -/
theorem active_density_remainder_entropy_tendsto {f : ℕ → ℤ} {C : ℝ}
    (hC : 0 ≤ C) (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => LambertDigits.Arithmetic.Model.divisorDensity (activeD f Y) *
      (Real.logb 2 (1 + activeRemainderBudget f C Y) + 3)) atTop (𝓝 0) := by
  let B := LambertDigits.Foundations.Entropy.Remainder.mertensRemainderConstant
  let K := 1 + C * (18 + 3 * B)
  have hB : 1 ≤ B := LambertDigits.Foundations.Entropy.Remainder.mertens_remainder_constant_ge_one
  have hK : 0 < K := by dsimp only [K]; positivity
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hmajor : Tendsto (fun Y => LambertDigits.Arithmetic.Model.divisorDensity (activeD f Y) *
        (Real.log K / Real.log 2 + 3) +
        (LambertDigits.Arithmetic.Model.divisorDensity (activeD f Y) * Real.log (activeNu f Y)) / Real.log 2)
      atTop (𝓝 0) := by
    simpa only [zero_mul, zero_div, add_zero, Function.comp_def] using
      ((LambertDigits.Foundations.Entropy.divisor_density_tendsto.comp (active_d_tendsto hdiv)).mul_const
        (Real.log K / Real.log 2 + 3)).add ((active_density_log_nu_tendsto hdiv).div_const (Real.log 2))
  apply squeeze_zero' _ _ hmajor
  · exact Eventually.of_forall (fun Y => mul_nonneg (LambertDigits.Foundations.Entropy.divisor_density_nonneg _)
      (add_nonneg (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
        (by linarith [active_remainder_budget_nonneg f hC (Y := Y)])) (by norm_num)))
  · filter_upwards [(active_nu_tendsto hdiv).eventually_ge_atTop 1] with Y hnu
    have hm : 1 + activeRemainderBudget f C Y ≤ K * activeNu f Y := by
      have hprod : 0 ≤ (activeNu f Y - 1) * (1 + C * (3 * B + 2)) := by positivity
      dsimp only [K, activeRemainderBudget, B] at *
      nlinarith
    have hlog := Real.log_le_log (by linarith [active_remainder_budget_nonneg f hC (Y := Y)]) hm
    rw [Real.log_mul hK.ne' (by linarith : activeNu f Y ≠ 0)] at hlog
    have hdivlog := div_le_div_of_nonneg_right hlog hlog2.le
    unfold Real.logb
    calc
      _ ≤ LambertDigits.Arithmetic.Model.divisorDensity (activeD f Y) *
          ((Real.log K + Real.log (activeNu f Y)) / Real.log 2 + 3) :=
        mul_le_mul_of_nonneg_left (by linarith) (LambertDigits.Foundations.Entropy.divisor_density_nonneg _)
      _ = _ := by ring

theorem active_h_div_nu_tendsto {f : ℕ → ℤ} {c : ℝ}
    (hc : 0 < c) (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => (activeH f c Y : ℝ) / activeNu f Y) atTop (𝓝 (3 / c)) := by
  apply LambertDigits.Foundations.Entropy.natCeil_rate (active_nu_tendsto hdiv)
  · apply tendsto_const_nhds.congr'
    filter_upwards [(active_nu_tendsto hdiv).eventually_gt_atTop 0] with Y hnu
    field_simp [hnu.ne']
  · exact Eventually.of_forall (fun Y => div_nonneg (mul_nonneg (by norm_num)
      (active_nu_nonneg f Y)) hc.le)

theorem active_h_div_ell_tendsto {f : ℕ → ℤ} {c : ℝ}
    (hc : 0 < c) (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => (activeH f c Y : ℝ) / activeEll f Y) atTop (𝓝 0) := by
  have hh := (active_h_div_nu_tendsto hc hdiv).mul (active_nu_div_ell_tendsto hdiv)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [(active_nu_tendsto hdiv).eventually_gt_atTop 0] with Y hnu
  field_simp [hnu.ne']

theorem eventually_active_shifts_card_le {f : ℕ → ℤ} {c : ℝ}
    (hc : 0 < c) (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, ((activeShifts f c Y).card : ℝ) ≤
      4 * ((LambertDigits.Foundations.Entropy.dilations (activeD f Y)).card : ℝ) * (activeEll f Y : ℝ) := by
  have hell : Tendsto (fun Y => (activeEll f Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (active_ell_tendsto hdiv)
  have hrate : Tendsto (fun Y => (2 * (activeH f c Y : ℝ) + 3) / (activeEll f Y : ℝ))
      atTop (𝓝 0) := by
    have hh := ((active_h_div_ell_tendsto hc hdiv).const_mul 2).add
      ((tendsto_inv_atTop_zero.comp hell).const_mul 3)
    simp only [mul_zero, add_zero] at hh
    exact hh.congr (fun Y => by dsimp only [Function.comp_def]; ring)
  filter_upwards [hrate.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hell.eventually_gt_atTop 0] with Y hr he
  have hsmall : 2 * (activeH f c Y : ℝ) + 3 ≤ (activeEll f Y : ℝ) :=
    ((div_lt_one he).mp hr).le
  have hD : 1 ≤ (activeD f Y : ℝ) := by exact_mod_cast active_d_pos f Y
  have hM : (activeD f Y : ℝ) ≤ 2 * ((LambertDigits.Foundations.Entropy.dilations (activeD f Y)).card : ℝ) := by
    rw [LambertDigits.Foundations.Entropy.dilations_card]
    have hn : activeD f Y ≤ 2 * (activeD f Y - activeD f Y / 2) := by omega
    exact_mod_cast hn
  rw [active_shifts_card]
  push_cast
  nlinarith

/-- The entire genuine finite read-field budget is o(M·ell). -/
theorem active_remainder_budget_normalized_tendsto {f : ℕ → ℤ} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y =>
      (((activeShifts f c Y).card : ℝ) * LambertDigits.Arithmetic.Model.divisorDensity (activeD f Y) *
        (Real.logb 2 (1 + activeRemainderBudget f C Y) + 3)) /
      (((LambertDigits.Foundations.Entropy.dilations (activeD f Y)).card : ℝ) * (activeEll f Y : ℝ)))
      atTop (𝓝 0) := by
  have hmajor := (active_density_remainder_entropy_tendsto hC hdiv).const_mul 4
  simp only [mul_zero] at hmajor
  apply squeeze_zero' _ _ hmajor
  · exact Eventually.of_forall (fun Y => div_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (LambertDigits.Foundations.Entropy.divisor_density_nonneg _))
        (add_nonneg (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
          (by linarith [active_remainder_budget_nonneg f hC (Y := Y)])) (by norm_num)))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  · filter_upwards [eventually_active_shifts_card_le hc hdiv,
      (active_ell_tendsto hdiv).eventually_gt_atTop 0] with Y hcard hell
    have hM : (0 : ℝ) < (LambertDigits.Foundations.Entropy.dilations (activeD f Y)).card :=
      by exact_mod_cast LambertDigits.Foundations.Entropy.dilations_card_pos (active_d_pos f Y)
    have he : (0 : ℝ) < activeEll f Y := by exact_mod_cast hell
    have hb : 0 ≤ LambertDigits.Arithmetic.Model.divisorDensity (activeD f Y) *
        (Real.logb 2 (1 + activeRemainderBudget f C Y) + 3) := by
      apply mul_nonneg (LambertDigits.Foundations.Entropy.divisor_density_nonneg _)
      exact add_nonneg (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
        (by linarith [active_remainder_budget_nonneg f hC (Y := Y)])) (by norm_num)
    apply (div_le_iff₀ (mul_pos hM he)).mpr
    have hh := mul_le_mul_of_nonneg_right hcard hb
    nlinarith

#print axioms active_density_remainder_entropy_tendsto
#print axioms eventually_active_shifts_card_le
#print axioms active_remainder_budget_normalized_tendsto

end LambertDigits.Pisot.Transfer
