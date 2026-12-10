import LambertDigits.Additive.Model.TameExceptions

/-!
# Vanishing exceptional costs for each fixed tame parameter

Only above a C-dependent threshold do the new candidates have cubic
cardinality and maximum offset N. Thereafter the unchanged scalar
majorants apply. All three actual masses are even o(lambda^-5).
-/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped Topology BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

theorem badClassMass_tendsto (C : ℕ) : Tendsto (badClassMass C) atTop (𝓝 0) := by
  have hs : Tendsto (fun Y => 2 * (lambda Y) ^ (-15 : ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 15)).comp
      lambda_tendsto).const_mul 2
    simpa only [mul_zero, Function.comp_def] using h
  have hc : Tendsto (fun Y => exp 3 *
      (lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (7 * nu Y))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (cubic_cap_rate_tendsto 7).const_mul (exp 3)
  apply squeeze_zero' (Eventually.of_forall (badClassMass_nonneg C)) ?_
    (by simpa only [zero_add] using hs.add hc)
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
    TameParameters.eventually_candidates_bounds C] with Y hlambda hnu hk
  exact badClassMass_simple_bound C Y hlambda hnu hk.1

theorem restCapMass_tendsto (C : ℕ) : Tendsto (restCapMass C) atTop (𝓝 0) := by
  have hc : Tendsto (fun Y => (6 * exp 3) *
      (lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (3 * nu Y))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (cubic_cap_rate_tendsto 3).const_mul (6 * exp 3)
  obtain ⟨YR, hYR⟩ := remainder_prime_window_threshold
  apply squeeze_zero' (Eventually.of_forall (restCapMass_nonneg C)) ?_ hc
  filter_upwards [lambda_tendsto.eventually_ge_atTop 0,
    eventually_four_Q_le_N, TameParameters.eventually_candidates_bounds C,
    eventually_ge_atTop YR] with Y hlambda hN hk hY
  exact restCapMass_simple_bound C Y hlambda hN hk.1 hk.2 (hYR Y hY)

theorem eventually_squareMass_le (C : ℕ) :
    ∀ᶠ Y : ℝ in atTop, squareMass C Y ≤ 6 / lambda Y ^ 9 := by
  filter_upwards [lambda_tendsto.eventually_gt_atTop 0,
    eventually_four_Q_le_N, TameParameters.eventually_candidates_bounds C]
    with Y hlam hN hT
  have hP : 0 < P Y := Nat.ceil_pos.mpr (pow_pos hlam 12)
  have hcard := hT.1
  have hbase := squareMass_le C hP hN hT.2
  have hPbound : lambda Y ^ 12 ≤ (P Y : ℝ) := Nat.le_ceil _
  calc
    squareMass C Y ≤ 6 * (TameParameters.candidates C Y).card / (P Y : ℝ) := hbase
    _ ≤ 6 * lambda Y ^ 3 / (P Y : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    _ ≤ 6 * lambda Y ^ 3 / lambda Y ^ 12 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hlam 12) hPbound
    _ = 6 / lambda Y ^ 9 := by field_simp

theorem squareMass_tendsto (C : ℕ) : Tendsto (squareMass C) atTop (𝓝 0) := by
  have hh : Tendsto (fun Y => 6 / lambda Y ^ 9) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (9 : ℕ) ≠ 0)).comp lambda_tendsto).const_div_atTop 6
  exact squeeze_zero' (Eventually.of_forall (squareMass_nonneg C))
    (eventually_squareMass_le C) hh

private theorem lambda_five_saturation_identity {x : ℝ} (hx : 0 < x) :
    x ^ 5 * (2 * x ^ (-15 : ℝ)) = 2 * x ^ (-10 : ℝ) := by
  calc
    _ = 2 * (x ^ 5 * x ^ (-15 : ℝ)) := by ring
    _ = _ := by
      rw [← rpow_natCast x 5, ← rpow_add hx]
      norm_num

theorem lambda_five_mul_badClassMass_tendsto (C : ℕ) :
    Tendsto (fun Y => lambda Y ^ 5 * badClassMass C Y) atTop (𝓝 0) := by
  have hs : Tendsto (fun Y => 2 * (lambda Y) ^ (-10 : ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 10)).comp
      lambda_tendsto).const_mul 2
    simpa only [mul_zero, Function.comp_def] using h
  have hc : Tendsto (fun Y => exp 3 * (lambda Y ^ 5 *
      (lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (7 * nu Y))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (lambda_five_cubic_cap_rate_tendsto 7).const_mul (exp 3)
  apply squeeze_zero' (g := fun Y => 2 * (lambda Y) ^ (-10 : ℝ) +
    exp 3 * (lambda Y ^ 5 *
      (lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (7 * nu Y)))) ?_ ?_
    (by simpa only [zero_add] using hs.add hc)
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with Y hlambda
    exact mul_nonneg (pow_nonneg hlambda _) (badClassMass_nonneg C Y)
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
      nu_tendsto.eventually_ge_atTop 1, TameParameters.eventually_candidates_bounds C]
      with Y hlambda hnu hk
    have h := mul_le_mul_of_nonneg_left (badClassMass_simple_bound C Y hlambda hnu hk.1)
      (pow_nonneg (by linarith : 0 ≤ lambda Y) 5)
    rw [mul_add, lambda_five_saturation_identity (by linarith : 0 < lambda Y)] at h
    simpa only [mul_left_comm (lambda Y ^ 5) (exp 3)] using h

theorem lambda_five_mul_restCapMass_tendsto (C : ℕ) :
    Tendsto (fun Y => lambda Y ^ 5 * restCapMass C Y) atTop (𝓝 0) := by
  have hc : Tendsto (fun Y => (6 * exp 3) * (lambda Y ^ 5 *
      (lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (3 * nu Y))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (lambda_five_cubic_cap_rate_tendsto 3).const_mul (6 * exp 3)
  obtain ⟨YR, hYR⟩ := remainder_prime_window_threshold
  apply squeeze_zero' (g := fun Y => (6 * exp 3) * (lambda Y ^ 5 *
    (lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (3 * nu Y)))) ?_ ?_ hc
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with Y hlambda
    exact mul_nonneg (pow_nonneg hlambda _) (restCapMass_nonneg C Y)
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 0, eventually_four_Q_le_N,
      TameParameters.eventually_candidates_bounds C, eventually_ge_atTop YR]
      with Y hlambda hN hk hY
    have h := mul_le_mul_of_nonneg_left
      (restCapMass_simple_bound C Y hlambda hN hk.1 hk.2 (hYR Y hY)) (pow_nonneg hlambda 5)
    simpa only [mul_left_comm (lambda Y ^ 5) (6 * exp 3)] using h

theorem lambda_five_squareMass_tendsto (C : ℕ) :
    Tendsto (fun Y => lambda Y ^ 5 * squareMass C Y) atTop (𝓝 0) := by
  have hh : Tendsto (fun Y => 6 / lambda Y ^ 4) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp lambda_tendsto).const_div_atTop 6
  apply squeeze_zero' ?_ ?_ hh
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with Y hlam
    exact mul_nonneg (pow_nonneg hlam _) (squareMass_nonneg C Y)
  · filter_upwards [lambda_tendsto.eventually_gt_atTop 0, eventually_squareMass_le C]
      with Y hlam hs
    calc
      lambda Y ^ 5 * squareMass C Y ≤ lambda Y ^ 5 * (6 / lambda Y ^ 9) :=
        mul_le_mul_of_nonneg_left hs (pow_nonneg hlam.le _)
      _ = 6 / lambda Y ^ 4 := by field_simp

private theorem eventually_le_inv_four_of_lambda_five {g : ℝ → ℝ}
    (hg : Tendsto (fun Y => lambda Y ^ 5 * g Y) atTop (𝓝 0)) :
    ∀ᶠ Y : ℝ in atTop, g Y ≤ 1 / lambda Y ^ 4 := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    hg.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with Y hl hgY
  have hl0 : 0 < lambda Y := by linarith
  calc
    g Y ≤ 1 / lambda Y ^ 5 :=
      (le_div_iff₀ (pow_pos hl0 5)).mpr (by simpa only [mul_comm] using hgY)
    _ ≤ 1 / lambda Y ^ 4 :=
      one_div_le_one_div_of_le (pow_pos hl0 4) (pow_le_pow_right₀ hl (by decide : 4 ≤ 5))

theorem badClassMass_eventually_le (C : ℕ) :
    ∀ᶠ Y : ℝ in atTop, badClassMass C Y ≤ 1 / lambda Y ^ 4 :=
  eventually_le_inv_four_of_lambda_five (lambda_five_mul_badClassMass_tendsto C)

theorem restCapMass_eventually_le (C : ℕ) :
    ∀ᶠ Y : ℝ in atTop, restCapMass C Y ≤ 1 / lambda Y ^ 4 :=
  eventually_le_inv_four_of_lambda_five (lambda_five_mul_restCapMass_tendsto C)

theorem exception_threshold (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      badClassMass C Y + squareMass C Y + restCapMass C Y ≤ ε := by
  have h : Tendsto (fun Y => badClassMass C Y + squareMass C Y + restCapMass C Y)
      atTop (𝓝 0) := by
    simpa only [zero_add] using
      ((badClassMass_tendsto C).add (squareMass_tendsto C)).add (restCapMass_tendsto C)
  obtain ⟨Y1, hY1⟩ := eventually_atTop.mp (h.eventually (ge_mem_nhds hε))
  exact ⟨max 1 Y1, le_max_left _ _, fun Y hY => hY1 Y ((le_max_right _ _).trans hY)⟩

#print axioms lambda_five_mul_badClassMass_tendsto
#print axioms lambda_five_mul_restCapMass_tendsto
#print axioms lambda_five_squareMass_tendsto
#print axioms exception_threshold

end LambertDigits.Additive.Model.TameModel
