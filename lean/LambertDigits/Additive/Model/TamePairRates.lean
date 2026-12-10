import LambertDigits.Additive.Model.TamePairRatesDefinitions
import LambertDigits.Additive.Model.TameExceptionRates
import LambertDigits.Additive.Model.TameCandidates

/-!
# Vanishing rates of the sharp f-pair transfer

The source boundary is C times the existing finite partner boundary,
with the actual enlarged reading length. The coupling error contains
only LPrime, not the candidate count. The remainder cap and large squares
are used with their already established lambda^5 costs. All statements
hold for every fixed C, including C=0.
-/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Additive.Model.TameModel
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

theorem collisionBoundary_f_nonneg (C : ℕ) {u : ℝ} (hu : 0 ≤ u) (L : ℕ) :
    0 ≤ collisionBoundary_f C u L :=
  mul_nonneg (Nat.cast_nonneg C) (collisionBoundary_nonneg hu L)

theorem collisionBoundaryMean_f_nonneg (C : ℕ) {Y : ℝ} (hY : 0 ≤ Y) (η : ℝ) :
    0 ≤ collisionBoundaryMean_f C Y η := by
  unfold collisionBoundaryMean_f
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro d hd
  exact collisionBoundary_f_nonneg C (by unfold N; positivity) _

theorem collisionBoundary_f_le_majorant (C : ℕ) {Y u : ℝ} (hY : 5 ≤ Y)
    (hlambda : (TameParameters.K C : ℝ) + 2 ≤ lambda Y)
    (hYu : Y ≤ u) (huY : u ≤ 2 * Y)
    (hL : (TameParameters.LPrime C Y : ℝ) + 1 ≤ Y) :
    collisionBoundary_f C u (TameParameters.LPrime C Y) ≤
      (C : ℝ) * collisionBoundaryMajorant Y := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg C)
  have hY0 : 0 < Y := by linarith
  have hlogY : 0 ≤ log Y := (log_pos (by linarith : 1 < Y)).le
  have hK0 : (0 : ℝ) ≤ TameParameters.K C := Nat.cast_nonneg _
  have hlambda0 : 0 ≤ lambda Y := by linarith
  have hlamLog : lambda Y ≤ log Y := log_le_self hlogY
  have hLpow : ((TameParameters.LPrime C Y + 1 : ℕ) : ℝ) ≤ 2 * log Y ^ 2 := by
    have hpow := pow_le_pow_left₀ hlambda0 hlamLog 2
    have hLe := TameParameters.LPrime_add_one_le_two_lambda_sq C hlambda
    push_cast
    linarith
  have hlog5 : log (5 : ℝ) ≤ log Y := log_le_log (by norm_num) hY
  have hlogprod : log (5 * Y) ≤ 2 * log Y := by
    rw [log_mul (by norm_num : (5 : ℝ) ≠ 0) hY0.ne']
    linarith
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hlogb : logb 2 (5 * Y) ≤ 2 * log Y / log 2 :=
    div_le_div_of_nonneg_right hlogprod hlog2.le
  have hlogb0 : 0 ≤ logb 2 (5 * Y) := logb_nonneg (by norm_num) (by linarith)
  calc
    collisionBoundary u (TameParameters.LPrime C Y) ≤
        ((TameParameters.LPrime C Y + 1 : ℕ) : ℝ) * logb 2 (5 * Y) / Y :=
      collisionBoundary_le_uniform (by linarith) hYu huY hL
    _ ≤ (2 * log Y ^ 2) * (2 * log Y / log 2) / Y :=
      div_le_div_of_nonneg_right (mul_le_mul hLpow hlogb hlogb0 (by positivity)) hY0.le
    _ = _ := by unfold collisionBoundaryMajorant; ring

theorem eventually_collisionBoundaryMean_f_half_le (C : ℕ) :
    ∀ᶠ Y : ℝ in atTop, collisionBoundaryMean_f C Y (1 / 2) ≤
      (C : ℝ) * collisionBoundaryMajorant Y := by
  filter_upwards [eventually_ge_atTop (5 : ℝ),
    lambda_tendsto.eventually_ge_atTop ((TameParameters.K C : ℝ) + 2),
    lambda_sq_div_Y_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with Y hY hlambda hratio
  have hY0 : 0 < Y := by linarith
  have hL : (TameParameters.LPrime C Y : ℝ) + 1 ≤ Y := by
    have hh := (div_le_iff₀ hY0).mp hratio
    linarith [TameParameters.LPrime_add_one_le_two_lambda_sq C hlambda]
  have hM : (0 : ℝ) < M Y (1 / 2) := by
    exact_mod_cast M_pos Y (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  unfold collisionBoundaryMean_f
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ ∑ d ∈ words Y (1 / 2), (C : ℝ) * collisionBoundaryMajorant Y := by
      apply sum_le_sum
      intro d hd
      have hscale := half_dilation_scale_bounds hY0.le hd
      exact collisionBoundary_f_le_majorant C hY hlambda hscale.1 hscale.2 hL
    _ = _ := by simp only [sum_const, nsmul_eq_mul, M]; ring

theorem collisionBoundaryMean_f_half_tendsto (C : ℕ) :
    Tendsto (fun Y => collisionBoundaryMean_f C Y (1 / 2)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun Y => (C : ℝ) * collisionBoundaryMajorant Y) atTop (𝓝 0) := by
    simpa only [mul_zero] using collisionBoundaryMajorant_tendsto.const_mul (C : ℝ)
  apply squeeze_zero' ?_ (eventually_collisionBoundaryMean_f_half_le C) hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
  exact collisionBoundaryMean_f_nonneg C hY (1 / 2)

theorem pairCouplingError_f_nonneg (C : ℕ) (Y : ℝ) : 0 ≤ pairCouplingError_f C Y := by
  unfold pairCouplingError_f
  exact mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (add_nonneg (by positivity) (restCapMass_nonneg C Y)) (squareMass_nonneg C Y))

/-- Two established lambda^5 costs give the concrete quadratic majorant. -/
theorem pairCouplingError_f_bound (C : ℕ) {Y : ℝ}
    (hlambda : (TameParameters.K C : ℝ) + 2 ≤ lambda Y)
    (hrest : lambda Y ^ 5 * restCapMass C Y ≤ 1)
    (hsquare : lambda Y ^ 5 * squareMass C Y ≤ 1) :
    pairCouplingError_f C Y ≤ 12 / lambda Y ^ 2 := by
  have hK0 : (0 : ℝ) ≤ TameParameters.K C := Nat.cast_nonneg _
  have hlambda0 : 0 < lambda Y := by linarith
  have hlambda1 : 1 ≤ lambda Y := by linarith
  have hL : (TameParameters.LPrime C Y : ℝ) ≤ 2 * lambda Y ^ 2 := by
    linarith [TameParameters.LPrime_add_one_le_two_lambda_sq C hlambda]
  have hmass (m : ℝ) (hm : 0 ≤ m) (hm5 : lambda Y ^ 5 * m ≤ 1) :
      2 * lambda Y ^ 2 * m ≤ 2 / lambda Y ^ 2 := by
    have hm4 : lambda Y ^ 4 * m ≤ 1 :=
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hlambda1 (by decide : 4 ≤ 5)) hm).trans hm5
    apply (le_div_iff₀ (sq_pos_of_pos hlambda0)).mpr
    calc
      _ = 2 * (lambda Y ^ 4 * m) := by ring
      _ ≤ 2 := by linarith
  have hcap := hmass (restCapMass C Y) (restCapMass_nonneg C Y) hrest
  have hsquarecap := hmass (squareMass C Y) (squareMass_nonneg C Y) hsquare
  calc
    pairCouplingError_f C Y ≤
        (2 * lambda Y ^ 2) * (4 / lambda Y ^ 4 + restCapMass C Y + squareMass C Y) :=
      mul_le_mul_of_nonneg_right hL
        (add_nonneg (add_nonneg (by positivity) (restCapMass_nonneg C Y)) (squareMass_nonneg C Y))
    _ = 8 / lambda Y ^ 2 + 2 * lambda Y ^ 2 * restCapMass C Y +
        2 * lambda Y ^ 2 * squareMass C Y := by field_simp; ring
    _ ≤ 8 / lambda Y ^ 2 + 2 / lambda Y ^ 2 + 2 / lambda Y ^ 2 :=
      add_le_add (add_le_add le_rfl hcap) hsquarecap
    _ = 12 / lambda Y ^ 2 := by ring

theorem eventually_pairCouplingError_f_le (C : ℕ) :
    ∀ᶠ Y : ℝ in atTop, pairCouplingError_f C Y ≤ 12 / lambda Y ^ 2 := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop ((TameParameters.K C : ℝ) + 2),
    (lambda_five_mul_restCapMass_tendsto C).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    (lambda_five_squareMass_tendsto C).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with Y hlambda hrest hsquare
  exact pairCouplingError_f_bound C hlambda hrest hsquare

theorem pairCouplingError_f_tendsto (C : ℕ) :
    Tendsto (pairCouplingError_f C) atTop (𝓝 0) := by
  have hmajorant : Tendsto (fun Y : ℝ => 12 / lambda Y ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp lambda_tendsto)
  exact squeeze_zero' (Eventually.of_forall (pairCouplingError_f_nonneg C))
    (eventually_pairCouplingError_f_le C) hmajorant

theorem collision_transfer_rates_f_threshold (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      collisionBoundaryMean_f C Y (1 / 2) ≤ ε ∧ pairCouplingError_f C Y ≤ ε := by
  obtain ⟨YB, hYB, hB⟩ := exception_rate_threshold (collisionBoundaryMean_f_half_tendsto C) ε hε
  obtain ⟨YC, hYC, hC⟩ := exception_rate_threshold (pairCouplingError_f_tendsto C) ε hε
  refine ⟨max YB YC, hYB.trans (le_max_left _ _), ?_⟩
  intro Y hY
  exact ⟨hB Y ((le_max_left _ _).trans hY), hC Y ((le_max_right _ _).trans hY)⟩

#print axioms collisionBoundaryMean_f_half_tendsto
#print axioms pairCouplingError_f_bound
#print axioms pairCouplingError_f_tendsto
#check @collision_transfer_rates_f_threshold
#print axioms collision_transfer_rates_f_threshold

end LambertDigits.Additive.Model.TameModel
