import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ModelPaper

/-! # The actual active mean and outside-prime windows at the paper scales

The lower endpoint is the literal floor lambda^12. The upper endpoint
is identified with the already proved exponential cutoff. The MStar
active Mertens hypothesis is then applied to the actual two endpoints.
-/

namespace LambertDigits.Resonance.Geometry.Converse.ExponentialParameters

open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology
noncomputable section

private theorem natReal_tendsto : Tendsto (fun Y : ℕ => (Y : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

theorem z_eq_window_upper {Y : ℕ} (hY : 0 < Y) :
    z Y = LambertDigits.Arithmetic.Model.PaperParameter.windowUpper (Y : ℝ) := by
  rw [z, N_cast]
  exact LambertDigits.Arithmetic.Model.PaperParameter.mean_upper_bound_eq_window_upper (Nat.cast_pos.mpr hY)

theorem z_tendsto : Tendsto z atTop atTop := by
  apply (LambertDigits.Arithmetic.Model.PaperParameter.window_upper_tendsto.comp natReal_tendsto).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with Y hY
  exact (z_eq_window_upper hY).symm

theorem w_tendsto : Tendsto w atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by decide : (12 : ℕ) ≠ 0)).comp lambda_tendsto)

theorem w_cast_tendsto : Tendsto (fun Y => (w Y : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp w_tendsto

theorem w_le_z_eventually : ∀ᶠ Y in atTop, (w Y : ℝ) ≤ z Y := by
  filter_upwards [natReal_tendsto.eventually LambertDigits.Arithmetic.Model.PaperParameter.eventually_p_le_window_upper,
    eventually_gt_atTop (0 : ℕ)] with Y hP hY
  rw [z_eq_window_upper hY]
  exact (Nat.floor_le (by positivity : 0 ≤ lambda Y ^ 12)).trans
    ((Nat.le_ceil _).trans hP)

theorem log_log_N_bounds_eventually :
    ∀ᶠ Y in atTop, lambda Y ≤ log (log (N Y : ℝ)) ∧
      log (log (N Y : ℝ)) ≤ lambda Y + log 2 := by
  simpa only [N_cast, lambda, Function.comp_def] using
    natReal_tendsto.eventually LambertDigits.Arithmetic.Model.PaperParameter.eventually_log_log_N_bounds

theorem log_log_z {Y : ℕ} (hY : 0 < Y) (hN : 1 < (N Y : ℝ)) (hlam : 0 < lambda Y) :
    log (log (z Y)) = log (log (N Y : ℝ)) - 4 * nu Y := by
  rw [z_eq_window_upper hY, N_cast] at ⊢
  rw [N_cast] at hN
  exact LambertDigits.Arithmetic.Model.PaperParameter.log_log_window_upper hN hlam

theorem log_log_w_bounds_eventually :
    ∀ᶠ Y in atTop, 0 ≤ log (log (w Y : ℝ)) ∧ log (log (w Y : ℝ)) ≤ 14 * nu Y := by
  filter_upwards [w_cast_tendsto.eventually_ge_atTop (exp 1),
    natReal_tendsto.eventually LambertDigits.Arithmetic.Model.PaperParameter.eventually_log_log_P_bounds]
    with Y hw hP
  have hwpos : (0 : ℝ) < w Y := (exp_pos 1).trans_le hw
  have hwlog : 1 ≤ log (w Y : ℝ) := by simpa using log_le_log (exp_pos 1) hw
  refine ⟨log_nonneg hwlog, ?_⟩
  apply (log_le_log (by linarith : 0 < log (w Y : ℝ))
    (log_le_log hwpos ?_)).trans hP.2
  exact (Nat.floor_le (by positivity : 0 ≤ lambda Y ^ 12)).trans (Nat.le_ceil _)

def mu {a : ℕ} (d : MStarData a) (Y : ℕ) : ℝ :=
  ∑ p ∈ activePrimeWindow d.P₀ (w Y) (z Y), (p : ℝ)⁻¹

theorem mu_nonneg {a : ℕ} (d : MStarData a) (Y : ℕ) : 0 ≤ mu d Y := by
  unfold mu
  positivity

/-- The actual active intensity has error O(nu); the constant comes from
its fixed class witness, not from a separate probabilistic assumption. -/
theorem mu_error_eventually {a : ℕ} (d : MStarData a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y in atTop, |mu d Y - d.κ₀ * lambda Y| ≤ C * nu Y := by
  obtain ⟨C, hC, hM⟩ := d.active_mertens
  have hkappa := d.κ₀_pos
  refine ⟨20 * d.κ₀ + 2 * C, by positivity, ?_⟩
  filter_upwards [z_tendsto.eventually hM, w_cast_tendsto.eventually hM,
    w_le_z_eventually, log_log_N_bounds_eventually, log_log_w_bounds_eventually,
    nu_tendsto.eventually_ge_atTop 1, lambda_tendsto.eventually_gt_atTop 0,
    N_tendsto.eventually_gt_atTop 1, eventually_gt_atTop (0 : ℕ)]
      with Y hz hw hwz hN hwl hn hlam hN1 hY
  rw [mu, activePrimeWindow_sum_eq_difference d.P₀ _ _ hwz]
  rw [log_log_z hY hN1 hlam] at hz
  obtain ⟨hzlo, hzhi⟩ := abs_le.mp hz
  obtain ⟨hwlo, hwhi⟩ := abs_le.mp hw
  have hκ := d.κ₀_pos
  have h2 : log (2 : ℝ) ≤ 1 := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh ⊢
    exact hh
  have hNlo := mul_le_mul_of_nonneg_left hN.1 hκ.le
  have hNhi := mul_le_mul_of_nonneg_left hN.2 hκ.le
  have hwllo := mul_nonneg hκ.le hwl.1
  have hwlhi := mul_le_mul_of_nonneg_left hwl.2 hκ.le
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hC (sub_nonneg.mpr hn),
    mul_nonneg hκ.le (sub_nonneg.mpr hn)]

theorem mu_div_lambda_tendsto {a : ℕ} (d : MStarData a) :
    Tendsto (fun Y => mu d Y / lambda Y) atTop (𝓝 d.κ₀) := by
  obtain ⟨C, hC, hbound⟩ := mu_error_eventually d
  have hsmall : Tendsto (fun Y => C * (nu Y / lambda Y)) atTop (𝓝 0) := by
    simpa only [nu, lambda, LambertDigits.Arithmetic.Model.PaperParameter.nu, Function.comp_def, mul_zero] using
      (LambertDigits.Arithmetic.Model.PaperParameter.nu_div_lambda_tendsto.comp natReal_tendsto).const_mul C
  have hdom : ∀ᶠ Y in atTop,
      |mu d Y / lambda Y - d.κ₀| ≤ C * (nu Y / lambda Y) := by
    filter_upwards [hbound, lambda_tendsto.eventually_gt_atTop 0] with Y hb hl
    have heq : mu d Y / lambda Y - d.κ₀ =
        (mu d Y - d.κ₀ * lambda Y) / lambda Y := by field_simp
    rw [heq, abs_div, abs_of_pos hl]
    exact (div_le_div_of_nonneg_right hb hl.le).trans_eq (by ring)
  have herr := squeeze_zero' (Eventually.of_forall fun Y =>
    abs_nonneg (mu d Y / lambda Y - d.κ₀)) hdom hsmall
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using herr

theorem mu_bounds_eventually {a : ℕ} (d : MStarData a) :
    ∀ᶠ Y in atTop, d.κ₀ * lambda Y / 2 ≤ mu d Y ∧ mu d Y ≤ 2 * d.κ₀ * lambda Y := by
  filter_upwards [(mu_div_lambda_tendsto d).eventually (le_mem_nhds (by linarith [d.κ₀_pos] : d.κ₀ / 2 < d.κ₀)),
    (mu_div_lambda_tendsto d).eventually_le_const (by linarith [d.κ₀_pos] : d.κ₀ < 2 * d.κ₀),
    lambda_tendsto.eventually_gt_atTop 0] with Y hlo hhi hl
  constructor
  · have hh := (le_div_iff₀ hl).mp hlo
    linarith
  · exact (div_le_iff₀ hl).mp hhi

theorem mu_tendsto {a : ℕ} (d : MStarData a) : Tendsto (mu d) atTop atTop := by
  apply tendsto_atTop_mono' atTop ((mu_bounds_eventually d).mono (fun _ h => h.1))
  simpa only [mul_div_assoc, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    lambda_tendsto.const_mul_atTop (half_pos d.κ₀_pos)

#print axioms mu_error_eventually
#print axioms mu_div_lambda_tendsto
#print axioms mu_bounds_eventually
#print axioms mu_tendsto

end
end LambertDigits.Resonance.Geometry.Converse.ExponentialParameters

namespace LambertDigits.Resonance.Geometry.Converse.ExponentialData
open Filter LambertDigits.Resonance.ZeroBlocks
open scoped Topology
noncomputable section
variable {a : ℕ} {d : MStarData a} (C : ExponentialData d)

theorem mean_eq_paper {eta : ℝ} {B : ℕ} (h : C.PaperParameter eta B) (Y : ℕ) :
    C.mean Y = ExponentialParameters.mu d Y := by
  simp only [mean, C.primes_eq_paper h, ExponentialParameters.mu]

theorem mean_div_lambda_tendsto_of_paperParameters {eta : ℝ} {B : ℕ}
    (h : C.PaperParameter eta B) :
    Tendsto (fun Y => C.mean Y / ExponentialParameters.lambda Y) atTop (𝓝 d.κ₀) := by
  simpa only [C.mean_eq_paper h] using ExponentialParameters.mu_div_lambda_tendsto d

theorem mean_bounds_of_paperParameters {eta : ℝ} {B : ℕ}
    (h : C.PaperParameter eta B) :
    ∀ᶠ Y in atTop, d.κ₀ * ExponentialParameters.lambda Y / 2 ≤ C.mean Y ∧
      C.mean Y ≤ 2 * d.κ₀ * ExponentialParameters.lambda Y := by
  simpa only [C.mean_eq_paper h] using ExponentialParameters.mu_bounds_eventually d

theorem mean_tendsto_of_paperParameters {eta : ℝ} {B : ℕ}
    (h : C.PaperParameter eta B) : Tendsto C.mean atTop atTop := by
  change Tendsto (fun Y => C.mean Y) atTop atTop
  simpa only [C.mean_eq_paper h] using ExponentialParameters.mu_tendsto d

#print axioms mean_div_lambda_tendsto_of_paperParameters
#print axioms mean_tendsto_of_paperParameters
end
end LambertDigits.Resonance.Geometry.Converse.ExponentialData
