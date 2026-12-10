import LambertDigits.MultiValue.Model.Exponential.AdaptiveWeights

/-! # The literal multivalue atom factor

the exchange factor exp(5 L0) and the whole finite
nonpivot correction alphabet are retained. Their logarithmic costs vanish
relative to the true adaptive cell height.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

/-- the true finite-type interval width.
-/
def atomDelta (κ : ℝ) (Y : ℕ) : ℝ := cellWidth κ (p.cellH Y)

/-- every class-label and exchange cost is present.
-/
def atomTheta (κ C : ℝ) (Y : ℕ) : ℝ :=
  C * exp (5 * (L0 d Y : ℝ)) * (2 * (L0 d Y : ℝ) + 1) ^ (rank - 1) *
    p.atomDelta κ Y / varrho d Y

theorem atomTheta_pos (κ : ℝ) {C : ℝ} (hC : 0 < C) {Y : ℕ}
    (hH : 0 < p.cellH Y) : 0 < p.atomTheta κ C Y := by
  have hD : 0 < p.atomDelta κ Y := cellWidth_pos hH
  have hv := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y
  unfold atomTheta
  positivity

/-- exact logarithm of the full atom factor.
-/
theorem log_inv_atomTheta (κ : ℝ) {C : ℝ} (hC : 0 < C) {Y : ℕ}
    (hH : 0 < p.cellH Y) :
    log (1 / p.atomTheta κ C Y) = (1 / (2 * κ)) * p.logCellH Y - log C -
      5 * (L0 d Y : ℝ) - (rank - 1 : ℕ) * log (2 * (L0 d Y : ℝ) + 1) -
        log (1 / varrho d Y) := by
  have hw : 0 < 2 * (L0 d Y : ℝ) + 1 := by positivity
  have hp : 0 < (2 * (L0 d Y : ℝ) + 1) ^ (rank - 1) := pow_pos hw _
  have he : 0 < exp (5 * (L0 d Y : ℝ)) := exp_pos _
  have hδ : 0 < p.atomDelta κ Y := cellWidth_pos hH
  have hv := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y
  have hdlog : log (p.atomDelta κ Y) = (-1 / (2 * κ)) * p.logCellH Y := by
    unfold atomDelta cellWidth logCellH
    rw [log_rpow (Nat.cast_pos.mpr hH)]
  unfold atomTheta
  rw [one_div, log_inv, log_div (mul_pos (mul_pos (mul_pos hC he) hp) hδ).ne' hv.ne',
    log_mul (mul_pos (mul_pos hC he) hp).ne' hδ.ne',
    log_mul (mul_pos hC he).ne' hp.ne', log_mul hC.ne' he.ne', log_pow, log_exp, hdlog]
  simp only [one_div, log_inv]
  ring

/-- the leading logarithmic information is unchanged
by the exponential exchange cost and finite multivalue correction alphabet.
-/
theorem log_inv_atomTheta_div_logCellH_tendsto (κ : ℝ) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun Y => log (1 / p.atomTheta κ C Y) / p.logCellH Y)
      atTop (𝓝 (1 / (2 * κ))) := by
  have hc : Tendsto (fun Y => log C / p.logCellH Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop p.logCellH_tendsto
  have he := p.L0_div_logCellH_tendsto_zero.const_mul 5
  have ha := p.log_correction_width_div_logCellH_tendsto_zero.const_mul ((rank - 1 : ℕ) : ℝ)
  have hcst : Tendsto (fun _ : ℕ => (1 / (2 * κ) : ℝ)) atTop (𝓝 (1 / (2 * κ))) :=
    tendsto_const_nhds
  have hh := (((hcst.sub hc).sub he).sub ha).sub
    p.log_inv_varrho_div_logCellH_tendsto_zero
  simp only [mul_zero, sub_zero] at hh
  apply hh.congr'
  filter_upwards [p.cellH_tendsto.eventually_gt_atTop 0,
    p.logCellH_tendsto.eventually_gt_atTop 0] with Y hH hlog
  rw [p.log_inv_atomTheta κ hC hH]
  field_simp [hlog.ne']
  <;> ring

/-- the information per retained card diverges.
-/
theorem log_inv_atomTheta_tendsto {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) :
    Tendsto (fun Y => log (1 / p.atomTheta κ C Y)) atTop atTop := by
  have hs : 0 < 1 / (2 * κ) := by positivity
  have hratio := (p.log_inv_atomTheta_div_logCellH_tendsto κ hC).eventually
    (le_mem_nhds (show (1 / (2 * κ)) / 2 < 1 / (2 * κ) by linarith))
  have hlo : ∀ᶠ Y : ℕ in atTop,
      ((1 / (2 * κ)) / 2) * p.logCellH Y ≤ log (1 / p.atomTheta κ C Y) := by
    filter_upwards [hratio, p.logCellH_tendsto.eventually_gt_atTop 0] with Y hr hh
    exact (le_div_iff₀ hh).mp hr
  exact tendsto_atTop_mono' atTop hlo (p.logCellH_tendsto.const_mul_atTop (half_pos hs))

/-- the actual multivalue atom factor tends to zero.
-/
theorem atomTheta_tendsto_zero {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) :
    Tendsto (p.atomTheta κ C) atTop (𝓝 0) := by
  apply (tendsto_exp_neg_atTop_nhds_zero.comp (p.log_inv_atomTheta_tendsto hκ hC)).congr'
  filter_upwards [p.cellH_tendsto.eventually_gt_atTop 0] with Y hH
  simp only [Function.comp_apply, one_div, log_inv, neg_neg,
    exp_log (p.atomTheta_pos κ hC hH)]

theorem atomTheta_between_zero_one_eventually {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) :
    ∀ᶠ Y : ℕ in atTop, 0 < p.atomTheta κ C Y ∧ p.atomTheta κ C Y < 1 := by
  filter_upwards [(p.atomTheta_tendsto_zero hκ hC).eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    p.cellH_tendsto.eventually_gt_atTop 0] with Y ht hH
  exact ⟨p.atomTheta_pos κ hC hH, ht⟩

end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
