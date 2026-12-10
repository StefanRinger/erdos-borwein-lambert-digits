import LambertDigits.MultiValue.Model.Pisot.AdaptiveParameters
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.WindowLengths

/-! # Uniform full-card windows at the true real reading base -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

def realWindowUpper (β : ℝ) : ℝ := 1 / p.realAngleMin β + 1

theorem realWindowUpper_pos {β : ℝ} (hβ : 1 < β) : 0 < p.realWindowUpper β := by
  have h := p.realAngleMin_pos hβ
  unfold realWindowUpper
  positivity

/-- comparison holds uniformly in all actual
means and centers, not just for one fixed class or one fixed cell.
-/
theorem realCellWindowLength_comparable_eventually {β : ℝ} (hβ : 1 < β) :
    ∀ᶠ Y in atTop, ∀ (μ : ℝ) (v k : ℤ),
      (p.cellH Y : ℝ) / (2 * p.realAngleMax β) ≤
        (cellWindowLength (p.realAngle β Y) μ v (p.cellH Y) k : ℝ) ∧
      (cellWindowLength (p.realAngle β Y) μ v (p.cellH Y) k : ℝ) ≤
        p.realWindowUpper β * p.cellH Y := by
  filter_upwards [p.cellH_cast_tendsto.eventually_ge_atTop (2 * p.realAngleMax β),
    p.cellH_tendsto.eventually_ge_atTop 1] with Y hH hHone
  intro μ v k
  have ha := p.realAngle_pos hβ Y
  have hab := p.realAngle_bounds hβ Y
  have hb := cellWindowLength_bounds ha μ v (p.cellH Y) k
  constructor
  · have hdiv : (2 : ℝ) ≤ (p.cellH Y : ℝ) / p.realAngle β Y :=
      (le_div_iff₀ ha).mpr (by linarith)
    have hc : (p.cellH Y : ℝ) / (2 * p.realAngleMax β) ≤
        (p.cellH Y : ℝ) / (2 * p.realAngle β Y) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
    have he : (p.cellH Y : ℝ) / (2 * p.realAngle β Y) =
        ((p.cellH Y : ℝ) / p.realAngle β Y) / 2 := by ring
    rw [he] at hc
    linarith [hb.1]
  · refine (cellWindowLength_le_mul_height ha μ v hHone k).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold realWindowUpper
    have hi := one_div_le_one_div_of_le (p.realAngleMin_pos hβ) hab.1
    linarith

theorem realCellWindowLength_large_eventually {β : ℝ} (hβ : 1 < β) (T : ℕ) :
    ∀ᶠ Y in atTop, ∀ (μ : ℝ) (v k : ℤ),
      T ≤ cellWindowLength (p.realAngle β Y) μ v (p.cellH Y) k := by
  filter_upwards [p.realCellWindowLength_comparable_eventually hβ,
    p.cellH_cast_tendsto.eventually_ge_atTop ((T : ℝ) * (2 * p.realAngleMax β))]
    with Y hc hH
  intro μ v k
  have hdiv : (T : ℝ) ≤ (p.cellH Y : ℝ) / (2 * p.realAngleMax β) :=
    (le_div_iff₀ (mul_pos (by norm_num) (p.realAngleMax_pos hβ))).mpr hH
  exact_mod_cast hdiv.trans (hc μ v k).1

/-- one fixed constant absorbs all true cell-window
lengths in the atom budget; the exponential exchange cost stays explicit.
-/
def realAtomBudgetConstant (β : ℝ) (κ : ℝ) : ℝ :=
  4 * (p.realWindowUpper β) ^ (1 - 1 / (2 * κ)) / p.realReserveConstant β

theorem realAtomBudgetConstant_pos {β : ℝ} (hβ : 1 < β) (κ : ℝ) :
    0 < p.realAtomBudgetConstant β κ :=
  div_pos (mul_pos (by norm_num) (rpow_pos_of_pos (p.realWindowUpper_pos hβ) _))
    (p.realReserveConstant_pos hβ)

theorem realBudget_bound_eventually {β : ℝ} (hβ : 1 < β) {κ : ℝ} (hκ : 2 ≤ κ) :
    ∀ᶠ Y in atTop, ∀ (μ : ℝ) (v k : ℤ),
      let Δ := cellWindowLength (p.realAngle β Y) μ v (p.cellH Y) k
      exp (5 * (L0 d Y : ℝ)) *
        (4 * (Δ : ℝ) * cellWidth κ Δ * ((2 * L0 d Y + 1) ^ (rank - 1) : ℕ)) /
        (p.realSelection β κ Y).threshold ≤ p.atomTheta κ (p.realAtomBudgetConstant β κ) Y := by
  filter_upwards [p.realCellWindowLength_comparable_eventually hβ,
    p.realCellWindowLength_large_eventually hβ 1,
    p.cellH_tendsto.eventually_gt_atTop 0] with Y hc hl hH
  intro μ v k
  dsimp only
  let Δ := cellWindowLength (p.realAngle β Y) μ v (p.cellH Y) k
  have hΔ : 0 < Δ := lt_of_lt_of_le Nat.zero_lt_one (hl μ v k)
  have hpow := cell_count_power_le hκ (p.realWindowUpper_pos hβ) hH hΔ (hc μ v k).2
  have hρ := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y
  have hres := p.realReserveConstant_pos hβ
  have hHr : (0 : ℝ) < p.cellH Y := Nat.cast_pos.mpr hH
  have hnum := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ exp (5 * (L0 d Y : ℝ)) * 4 *
      ((2 * L0 d Y + 1) ^ (rank - 1) : ℕ) by positivity)
  have hh := div_le_div_of_nonneg_right hnum
    (mul_nonneg (mul_nonneg hres.le hρ.le) hHr.le)
  convert hh using 1
  · dsimp only [realSelection, Δ]
    ring
  · unfold atomTheta realAtomBudgetConstant atomDelta
    push_cast
    field_simp [hρ.ne', hres.ne', hHr.ne']
    <;> ring

end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
