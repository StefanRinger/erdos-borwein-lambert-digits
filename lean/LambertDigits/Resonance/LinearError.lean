import LambertDigits.Resonance.LinearBudget
import LambertDigits.MultiValue.Model.Exponential.AdaptiveTails

/-! # The relative error of the distinguished count fits in the geometric tail -/

noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters

private theorem error_le_ratio {μ Λ₀ η a k : ℝ} {L : ℕ}
    (hμ : 1 ≤ μ) (hΛ : 0 < Λ₀) (ha : 0 < a) (hlow : Λ₀ ^ η / 2 ≤ μ)
    (hlog : k * log a + 2 * L + 4 + log 2 / 2 ≤ η * log Λ₀ / 2) :
    error μ L ≤ a ^ (-k) := by
  have hμ0 := zero_lt_one.trans_le hμ
  have hden := sqrt_pos_of_pos hμ0
  have hnum : 0 < 2 * (L : ℝ) + 4 := by positivity
  calc
    _ ≤ (2 * (L : ℝ) + 4) / sqrt μ := by
      apply (div_le_div_iff₀ hμ0 hden).mpr
      rw [add_mul, mul_assoc, mul_self_sqrt hμ0.le]
      have h := mul_le_mul_of_nonneg_left (one_le_sqrt.mpr hμ) (Nat.cast_nonneg L)
      nlinarith [mul_le_mul_of_nonneg_right h hden.le, sq_sqrt hμ0.le]
    _ ≤ _ := by
      have h := log_le_log (by positivity : 0 < Λ₀ ^ η / 2) hlow
      rw [log_div (by positivity) (by norm_num), log_rpow hΛ] at h
      apply (log_le_log_iff (div_pos hnum hden) (rpow_pos_of_pos ha _)).mp
      rw [log_div hnum.ne' hden.ne', log_sqrt hμ0.le, log_rpow ha]
      linarith [log_le_sub_one_of_pos hnum]

variable {a : Fin 2 → ℕ} {d : MultiValueData a} (p : WindowPivot d)

/-- The logarithm of the full block spacing has leading coefficient
strictly below the exponent available from the distinguished class. -/
private theorem spacing_eventually {η κ : ℝ} (he : 0 < η) (hκ : 0 < κ)
    (hκe : 2 / η ≤ κ) :
    ∀ᶠ Y in atTop, p.atomK κ Y * log (p.base Y) + 2 * L0 d Y + 4 + log 2 / 2 ≤
      η * log (lambda d Y) / 2 := by
  have ht : 1 / (2 * κ) < η := by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * κ)).mpr
    linarith [(div_le_iff₀ he).mp hκe]
  have hconst : Tendsto (fun Y => (4 + log 2 / 2) / p.logCellH Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop p.logCellH_tendsto
  have hlim : Tendsto (fun Y =>
      (p.blockStep κ Y * log (p.base Y) + 2 * L0 d Y + (4 + log 2 / 2)) / p.logCellH Y)
      atTop (𝓝 (1 / (2 * κ))) := by
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
      ((p.blockStep_log_base_div_logCellH_tendsto hκ).add
        (p.L0_div_logCellH_tendsto_zero.const_mul 2)).add hconst
  filter_upwards [hlim.eventually_le_const ht, p.logCellH_tendsto.eventually_gt_atTop 0,
    p.logCellH_upper_eventually] with Y hu hH hΛ
  have h := (div_le_iff₀ hH).mp hu
  have hk : p.atomK κ Y * log (p.base Y) ≤ p.blockStep κ Y * log (p.base Y) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (p.log_base_pos Y).le
  change 2 * p.logCellH Y ≤ log (lambda d Y) at hΛ
  linarith [mul_le_mul_of_nonneg_left hΛ he.le]

theorem error_eventually {η κ : ℝ} (he : 0 < η) (hκ : 0 < κ) (hκe : 2 / η ≤ κ)
    (hlow : ∀ᶠ Y : ℕ in atTop, (lambda d Y) ^ η / 2 ≤ d.classWindowMass Y 0) (B : ℕ) :
    ∀ᶠ Y : ℕ in atTop, 1 ≤ d.classWindowMass Y 0 ∧
      error (d.classWindowMass Y 0) (L0 d Y) ≤ 1 ∧
      error (d.classWindowMass Y 0) (L0 d Y) ≤ p.tailFactor κ B Y := by
  have hΛ : Tendsto (lambda d) atTop atTop :=
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.lambda_tendsto d.majorantModel
  filter_upwards [hlow, hΛ.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop he).comp hΛ).eventually_ge_atTop 2,
    spacing_eventually p he hκ hκe, p.selected_geometric_le_twice_eventually κ]
    with Y hμ hΛ0 hpow hsize hgeom
  change 2 ≤ lambda d Y ^ η at hpow
  have hm : 1 ≤ d.classWindowMass Y 0 := by linarith
  have hrel : error (d.classWindowMass Y 0) (L0 d Y) ≤ p.selectedRatio κ Y :=
    error_le_ratio hm hΛ0 (p.base_pos Y) hμ hsize
  refine ⟨hm, hrel.trans hgeom.1.le, hrel.trans ?_⟩
  have hr := p.selectedRatio_pos κ Y
  apply le_add_of_le_of_nonneg _ (mul_nonneg (Nat.cast_nonneg _)
    (rpow_nonneg (p.base_pos Y).le _))
  exact (le_div_iff₀ (sub_pos.mpr hgeom.1)).mpr
    (mul_le_of_le_one_right hr.le (sub_le_self _ hr.le))

end LambertDigits.Resonance.Lattice.Linear
