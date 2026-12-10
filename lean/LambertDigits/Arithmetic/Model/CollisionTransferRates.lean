import LambertDigits.Arithmetic.Model.CollisionTransfer

/-!
# Vanishing errors in the arithmetic pair transfer

The source scales range through `[Y,2Y]`.  The finite boundary correction
is bounded uniformly before averaging, and the global coupling error is
normalised by the exact incidence count.
-/

noncomputable section
open Filter Finset Real
open scoped BigOperators Topology Classical

namespace LambertDigits.Arithmetic.Model.PaperArray

open PaperParameter

set_option backward.isDefEq.respectTransparency false

theorem half_dilation_scale_bounds {Y : ℝ} (hY : 0 ≤ Y) {d : ℕ}
    (hd : d ∈ words Y (1 / 2)) : Y ≤ N Y / d ∧ N Y / d ≤ 2 * Y := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast dilations_pos hd
  have hdD : (d : ℝ) ≤ D Y := by exact_mod_cast dilations_le hd
  have hhalf := dilations_restricted hd
  have hDhalf : (D Y : ℝ) ≤ 2 * d := by norm_num at hhalf; linarith
  constructor
  · apply (le_div_iff₀ hdpos).mpr
    have hm := mul_le_mul_of_nonneg_right hdD hY
    change Y * d ≤ (D Y : ℝ) * Y
    nlinarith
  · apply (div_le_iff₀ hdpos).mpr
    have hm := mul_le_mul_of_nonneg_right hDhalf hY
    change (D Y : ℝ) * Y ≤ 2 * Y * d
    nlinarith

theorem collisionBoundary_nonneg {u : ℝ} (hu : 0 ≤ u) (L : ℕ) :
    0 ≤ collisionBoundary u L := by unfold collisionBoundary; positivity

theorem collisionBoundaryMean_nonneg {Y : ℝ} (hY : 0 ≤ Y) (η : ℝ) :
    0 ≤ collisionBoundaryMean Y η := by
  unfold collisionBoundaryMean
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro d hd
  exact collisionBoundary_nonneg (by unfold N; positivity) _

theorem collisionBoundary_le_uniform {Y u : ℝ} {L : ℕ}
    (hY : 1 ≤ Y) (hYu : Y ≤ u) (huY : u ≤ 2 * Y)
    (hL : (L : ℝ) + 1 ≤ Y) :
    collisionBoundary u L ≤ ((L + 1 : ℕ) : ℝ) * logb 2 (5 * Y) / Y := by
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le hY0 hYu
  have hVpos : 0 < ⌊2 * u⌋₊ + (L + 1) := by omega
  have hVrpos : (0 : ℝ) < (⌊2 * u⌋₊ + (L + 1) : ℕ) := by exact_mod_cast hVpos
  have hV : ((⌊2 * u⌋₊ + (L + 1) : ℕ) : ℝ) ≤ 5 * Y := by
    have hh := Nat.floor_le (by positivity : 0 ≤ 2 * u)
    push_cast
    linarith
  have hlog : (Nat.log 2 (⌊2 * u⌋₊ + (L + 1)) : ℝ) ≤ logb 2 (5 * Y) :=
    (natLog_le_logb _ 2).trans (logb_le_logb_of_le (by norm_num) hVrpos hV)
  have hlog0 : 0 ≤ logb 2 (5 * Y) := logb_nonneg (by norm_num) (by linarith)
  unfold collisionBoundary
  calc
    _ ≤ ((L + 1 : ℕ) : ℝ) * logb 2 (5 * Y) / u :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)) hu0.le
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hlog0) hY0 hYu

def collisionBoundaryMajorant (Y : ℝ) : ℝ := (4 / log 2) * (log Y ^ 3 / Y)

theorem collisionBoundaryMajorant_tendsto :
    Tendsto collisionBoundaryMajorant atTop (𝓝 0) := by
  have h : Tendsto (fun Y : ℝ => log Y ^ 3 / Y) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero] using tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  change Tendsto (fun Y : ℝ => (4 / log 2) * (log Y ^ 3 / Y)) atTop (𝓝 0)
  simpa only [mul_zero] using h.const_mul (4 / log 2)

theorem collisionBoundary_le_majorant {Y u : ℝ} (hY : 5 ≤ Y)
    (hlambda : 18 ≤ lambda Y) (hYu : Y ≤ u) (huY : u ≤ 2 * Y)
    (hL : (LPrime Y : ℝ) + 1 ≤ Y) :
    collisionBoundary u (LPrime Y) ≤ collisionBoundaryMajorant Y := by
  have hY0 : 0 < Y := by linarith
  have hlogY : 0 ≤ log Y := (log_pos (by linarith : 1 < Y)).le
  have hlambda0 : 0 ≤ lambda Y := by linarith
  have hlamLog : lambda Y ≤ log Y := log_le_self hlogY
  have hLpow : ((LPrime Y + 1 : ℕ) : ℝ) ≤ 2 * log Y ^ 2 := by
    have hpow := pow_le_pow_left₀ hlambda0 hlamLog 2
    have hLe := LPrime_add_one_le_two_lambda_sq hlambda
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
    _ ≤ ((LPrime Y + 1 : ℕ) : ℝ) * logb 2 (5 * Y) / Y :=
      collisionBoundary_le_uniform (by linarith) hYu huY hL
    _ ≤ (2 * log Y ^ 2) * (2 * log Y / log 2) / Y :=
      div_le_div_of_nonneg_right (mul_le_mul hLpow hlogb hlogb0 (by positivity)) hY0.le
    _ = _ := by unfold collisionBoundaryMajorant; ring

theorem eventually_collisionBoundaryMean_half_le :
    ∀ᶠ Y : ℝ in atTop, collisionBoundaryMean Y (1 / 2) ≤ collisionBoundaryMajorant Y := by
  filter_upwards [eventually_ge_atTop (5 : ℝ), lambda_tendsto.eventually_ge_atTop 18,
    lambda_sq_div_Y_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with Y hY hlambda hratio
  have hY0 : 0 < Y := by linarith
  have hL : (LPrime Y : ℝ) + 1 ≤ Y := by
    have hh := (div_le_iff₀ hY0).mp hratio
    linarith [LPrime_add_one_le_two_lambda_sq hlambda]
  have hM : (0 : ℝ) < M Y (1 / 2) := by
    exact_mod_cast M_pos Y (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  unfold collisionBoundaryMean
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ ∑ d ∈ words Y (1 / 2), collisionBoundaryMajorant Y := by
      apply sum_le_sum
      intro d hd
      have hscale := half_dilation_scale_bounds hY0.le hd
      exact collisionBoundary_le_majorant hY hlambda hscale.1 hscale.2 hL
    _ = _ := by simp only [sum_const, nsmul_eq_mul, M]; ring

theorem collisionBoundaryMean_half_tendsto :
    Tendsto (fun Y => collisionBoundaryMean Y (1 / 2)) atTop (𝓝 0) := by
  apply squeeze_zero' ?_ eventually_collisionBoundaryMean_half_le collisionBoundaryMajorant_tendsto
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
  exact collisionBoundaryMean_nonneg hY (1 / 2)

def pairCouplingError (Y : ℝ) : ℝ :=
  (k Y : ℝ) * (4 / lambda Y ^ 4 + restCapMass Y)

theorem pairCouplingError_nonneg (Y : ℝ) : 0 ≤ pairCouplingError Y := by
  unfold pairCouplingError
  exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) (restCapMass_nonneg Y))

theorem pairCouplingError_bound {Y : ℝ} (hlambda : 1 ≤ lambda Y)
    (hk : (k Y : ℝ) ≤ lambda Y ^ 3) :
    pairCouplingError Y ≤ 4 / lambda Y + lambda Y ^ 5 * restCapMass Y := by
  have hlambda0 : 0 < lambda Y := by linarith
  have hfirst : (k Y : ℝ) * (4 / lambda Y ^ 4) ≤ 4 / lambda Y := by
    calc
      _ ≤ lambda Y ^ 3 * (4 / lambda Y ^ 4) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by field_simp
  have hsecond : (k Y : ℝ) * restCapMass Y ≤ lambda Y ^ 5 * restCapMass Y :=
    mul_le_mul_of_nonneg_right (hk.trans (pow_le_pow_right₀ hlambda (by decide : 3 ≤ 5)))
      (restCapMass_nonneg Y)
  unfold pairCouplingError
  rw [mul_add]
  exact add_le_add hfirst hsecond

theorem pairCouplingError_tendsto : Tendsto pairCouplingError atTop (𝓝 0) := by
  have hfirst : Tendsto (fun Y => 4 / lambda Y) atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.comp lambda_tendsto).const_mul (4 : ℝ)
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using hh
  have hsum := hfirst.add lambda_five_mul_restCapMass_tendsto
  apply squeeze_zero' (Eventually.of_forall pairCouplingError_nonneg) ?_
    (by simpa only [zero_add] using hsum)
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1, eventually_candidates_bounds]
    with Y hlambda hk
  apply pairCouplingError_bound hlambda
  simpa only [card_candidates, k] using hk.1

/-- One real threshold controls both errors in the finite source-pair transfer. -/
theorem collision_transfer_rates_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      collisionBoundaryMean Y (1 / 2) ≤ ε ∧ pairCouplingError Y ≤ ε := by
  obtain ⟨YB, hYB, hB⟩ := exception_rate_threshold collisionBoundaryMean_half_tendsto ε hε
  obtain ⟨YC, hYC, hC⟩ := exception_rate_threshold pairCouplingError_tendsto ε hε
  refine ⟨max YB YC, hYB.trans (le_max_left _ _), ?_⟩
  intro Y hY
  exact ⟨hB Y ((le_max_left _ _).trans hY), hC Y ((le_max_right _ _).trans hY)⟩

#print axioms collisionBoundaryMean_half_tendsto
#print axioms pairCouplingError_tendsto
#print axioms collision_transfer_rates_threshold

end LambertDigits.Arithmetic.Model.PaperArray
