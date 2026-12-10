import LambertDigits.MultiValue.Model.Exponential.WindowMass
import LambertDigits.MultiValue.Model.FiniteTypes
import LambertDigits.Normality.Divergence.Exponential.GainFoundations

/-! # Actual scales for an adaptive prime-class pivot

a chosen class has mean bounded below by a fixed
positive multiple of the total active mass. All geometry below uses its
actual Poisson mean, even when the class varies with the output scale.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters

variable {rank : ℕ} {a : Fin rank → ℕ}

/-- actual class choices and a uniform positive share.
-/
structure WindowPivot (d : MultiValueData a) where
  classIndex : ℕ → Fin rank
  share : ℝ
  share_pos : 0 < share
  lower : ∀ᶠ Y : ℕ in atTop,
    share * d.activeMass (Y : ℝ) ≤ d.classWindowMass (Y : ℝ) (classIndex Y)

/-- the actual independent pivot exists.
-/
theorem exists_independent_windowPivot (d : MultiValueData a) {B : ℕ}
    (hshare : d.HasIndependentMassShare B) :
    ∃ p : WindowPivot d, ∀ Y,
      MultiplicativelyIndependent (a (p.classIndex Y)) B := by
  obtain ⟨c, hc, pivot, hpivot, hlower⟩ := d.exists_actual_independent_window_pivot_nat hshare
  have hr : (0 : ℝ) < rank := Nat.cast_pos.mpr d.rank_pos
  exact ⟨⟨pivot, c / rank, div_pos hc hr, hlower⟩, hpivot⟩

/-- a pivot of positive share exists without an
independence condition, using the full active union.
-/
theorem exists_windowPivot (d : MultiValueData a) : Nonempty (WindowPivot d) := by
  obtain ⟨c, hc, pivot, _, hlower⟩ :=
    d.exists_actual_window_pivot univ d.allClasses_hasPositiveCombinedMassShare
  have hr : (0 : ℝ) < rank := Nat.cast_pos.mpr d.rank_pos
  exact ⟨⟨fun Y => pivot (Y : ℝ), c / rank, div_pos hc hr,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlower⟩⟩

abbrev lambda (d : MultiValueData a) :=
  LambertDigits.Normality.Divergence.Exponential.ActiveParameters.lambda d.majorantModel
abbrev nu (d : MultiValueData a) :=
  LambertDigits.Normality.Divergence.Exponential.ActiveParameters.nu d.majorantModel
abbrev L0 (d : MultiValueData a) :=
  LambertDigits.Normality.Divergence.Exponential.ActiveParameters.L0 d.majorantModel
abbrev varrho (d : MultiValueData a) :=
  LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho d.majorantModel

namespace WindowPivot
variable {d : MultiValueData a} (p : WindowPivot d)

/-- the selected class's genuine Poisson mean.
-/
def mean (Y : ℕ) : ℝ := d.classWindowMass (Y : ℝ) (p.classIndex Y)
/-- the true rounded square-root scale.
-/
def cellH (Y : ℕ) : ℕ := poissonCellHeight (p.mean Y)
/-- the logarithm of the true cell height.
-/
def logCellH (Y : ℕ) : ℝ := log (p.cellH Y : ℝ)

theorem mean_nonneg (Y : ℕ) : 0 ≤ p.mean Y :=
  d.classWindowMass_nonneg _ _

/-- two-sided comparison uses only the chosen positive share.
-/
theorem mean_bounds_eventually :
    ∀ᶠ Y : ℕ in atTop, p.share * lambda d Y ≤ p.mean Y ∧ p.mean Y ≤ lambda d Y := by
  filter_upwards [p.lower, (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.mu_bounds_eventually
    d.majorantModel)] with Y hlo hhi
  refine ⟨hlo, le_trans ?_ hhi.2⟩
  have h := Finset.single_le_sum (s := (univ : Finset (Fin rank)))
    (fun b _ => d.classWindowMass_nonneg (Y : ℝ) b) (mem_univ (p.classIndex Y))
  change d.classWindowMass (Y : ℝ) (p.classIndex Y) ≤ d.activeWindowMass (Y : ℝ)
  simpa only [d.sum_classWindowMass] using h

/-- the actual pivot mean diverges.
-/
theorem mean_tendsto : Tendsto p.mean atTop atTop :=
  tendsto_atTop_mono' atTop p.lower
    ((LambertDigits.Normality.Divergence.Exponential.ActiveParameters.lambda_tendsto d.majorantModel).const_mul_atTop
      p.share_pos)

theorem cellH_tendsto : Tendsto p.cellH atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp p.mean_tendsto)

theorem cellH_cast_tendsto : Tendsto (fun Y => (p.cellH Y : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp p.cellH_tendsto

theorem logCellH_tendsto : Tendsto p.logCellH atTop atTop :=
  Real.tendsto_log_atTop.comp p.cellH_cast_tendsto

theorem cellH_sq_le_mean (Y : ℕ) : (p.cellH Y : ℝ) ^ 2 ≤ p.mean Y :=
  poissonCellHeight_sq_le (p.mean_nonneg Y)

/-- the exact factor two in the rounded square-root bound.
-/
theorem mean_le_two_cellH_sq_eventually :
    ∀ᶠ Y : ℕ in atTop, p.mean Y ≤ 2 * (p.cellH Y : ℝ) ^ 2 := by
  filter_upwards [p.cellH_tendsto.eventually_ge_atTop 3] with Y hH
  have hHr : (3 : ℝ) ≤ p.cellH Y := by exact_mod_cast hH
  have hf := Nat.lt_floor_add_one (sqrt (p.mean Y))
  change sqrt (p.mean Y) < (p.cellH Y : ℝ) + 1 at hf
  have hs := sq_sqrt (p.mean_nonneg Y)
  nlinarith [sqrt_nonneg (p.mean Y), sq_nonneg ((p.cellH Y : ℝ) - 2)]

/-- total active mass is controlled by the
actual pivot height, with a constant depending only on the positive share.
-/
theorem lambda_le_cellH_sq_eventually :
    ∀ᶠ Y : ℕ in atTop, lambda d Y ≤ (2 / p.share) * (p.cellH Y : ℝ) ^ 2 := by
  filter_upwards [p.mean_bounds_eventually, p.mean_le_two_cellH_sq_eventually]
    with Y hm hH
  have hh : lambda d Y ≤ (2 * (p.cellH Y : ℝ) ^ 2) / p.share :=
    (le_div_iff₀ p.share_pos).mpr (by nlinarith [hm.1])
  convert hh using 1 <;> ring

/-- the logarithmic height remains comparable
with the total active logarithm under every adaptive choice.
-/
theorem logCellH_lower_eventually :
    ∀ᶠ Y : ℕ in atTop, nu d Y / 4 ≤ p.logCellH Y := by
  filter_upwards [p.lambda_le_cellH_sq_eventually,
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.lambda_tendsto d.majorantModel).eventually_gt_atTop 0,
    p.cellH_tendsto.eventually_gt_atTop 0,
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.nu_tendsto d.majorantModel).eventually_ge_atTop
      (2 * log (2 / p.share))] with Y hmass hlambda hH hnu
  have hc : 0 < (2 : ℝ) / p.share := div_pos (by norm_num) p.share_pos
  have hHr : (0 : ℝ) < p.cellH Y := Nat.cast_pos.mpr hH
  have hlog := log_le_log hlambda hmass
  rw [log_mul hc.ne' (pow_pos hHr 2).ne', log_pow] at hlog
  change nu d Y ≤ log (2 / p.share) + 2 * p.logCellH Y at hlog
  linarith

theorem logCellH_upper_eventually :
    ∀ᶠ Y : ℕ in atTop, 2 * p.logCellH Y ≤ nu d Y := by
  filter_upwards [p.mean_bounds_eventually, p.cellH_tendsto.eventually_gt_atTop 0]
    with Y hm hH
  have hHr : (0 : ℝ) < p.cellH Y := Nat.cast_pos.mpr hH
  have hh := log_le_log (pow_pos hHr 2) ((p.cellH_sq_le_mean Y).trans hm.2)
  simpa only [log_pow, logCellH, nu, LambertDigits.Normality.Divergence.Exponential.ActiveParameters.nu,
    Nat.cast_ofNat] using hh

/-- any nonnegative error negligible relative to
the total logarithm is also negligible relative to the pivot logarithm.
-/
theorem quotient_logCellH_tendsto_zero (f : ℕ → ℝ)
    (hf : ∀ᶠ Y : ℕ in atTop, 0 ≤ f Y)
    (hlim : Tendsto (fun Y => f Y / nu d Y) atTop (𝓝 0)) :
    Tendsto (fun Y => f Y / p.logCellH Y) atTop (𝓝 0) := by
  have hu : Tendsto (fun Y => 4 * (f Y / nu d Y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul 4
  apply squeeze_zero' _ _ hu
  · filter_upwards [hf, p.logCellH_tendsto.eventually_ge_atTop 0] with Y hfy hH
    exact div_nonneg hfy hH
  · filter_upwards [hf, p.logCellH_lower_eventually,
      (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.nu_tendsto d.majorantModel).eventually_gt_atTop 0]
      with Y hfy hH hnu
    have hh := div_le_div_of_nonneg_left hfy (by positivity : 0 < nu d Y / 4) hH
    convert hh using 1 <;> ring

theorem L0_div_logCellH_tendsto_zero :
    Tendsto (fun Y => (L0 d Y : ℝ) / p.logCellH Y) atTop (𝓝 0) :=
  p.quotient_logCellH_tendsto_zero _ (Eventually.of_forall (fun _ => Nat.cast_nonneg _))
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.L0_div_nu_tendsto_zero d.majorantModel)

theorem log_inv_varrho_div_logCellH_tendsto_zero :
    Tendsto (fun Y => log (1 / varrho d Y) / p.logCellH Y) atTop (𝓝 0) :=
  p.quotient_logCellH_tendsto_zero _
    (Eventually.of_forall (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.log_inv_varrho_nonneg
      d.majorantModel))
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.log_inv_varrho_div_nu_tendsto_zero d.majorantModel)

end WindowPivot
end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters
