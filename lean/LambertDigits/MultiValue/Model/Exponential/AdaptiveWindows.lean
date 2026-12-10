import LambertDigits.MultiValue.Model.Exponential.AdaptiveSelection
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.WindowLengths

/-! # Uniform integer windows for an adaptively changing logarithmic angle -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

def windowUpper (B : ℕ) : ℝ := 1 / p.angleMin B + 1

theorem windowUpper_pos {B : ℕ} (hB : 2 ≤ B) : 0 < p.windowUpper B := by
  have h := p.angleMin_pos hB
  unfold windowUpper
  positivity

/-- comparison holds uniformly in all actual
means and centers, not just for one fixed class or one fixed cell.
-/
theorem cellWindowLength_comparable_eventually {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, ∀ (μ : ℝ) (v k : ℤ),
      (p.cellH Y : ℝ) / (2 * p.angleMax B) ≤
        (cellWindowLength (p.angle B Y) μ v (p.cellH Y) k : ℝ) ∧
      (cellWindowLength (p.angle B Y) μ v (p.cellH Y) k : ℝ) ≤
        p.windowUpper B * p.cellH Y := by
  filter_upwards [p.cellH_cast_tendsto.eventually_ge_atTop (2 * p.angleMax B),
    p.cellH_tendsto.eventually_ge_atTop 1] with Y hH hHone
  intro μ v k
  have ha := p.angle_pos hB Y
  have hab := p.angle_bounds hB Y
  have hb := cellWindowLength_bounds ha μ v (p.cellH Y) k
  constructor
  · have hdiv : (2 : ℝ) ≤ (p.cellH Y : ℝ) / p.angle B Y :=
      (le_div_iff₀ ha).mpr (by linarith)
    have hc : (p.cellH Y : ℝ) / (2 * p.angleMax B) ≤
        (p.cellH Y : ℝ) / (2 * p.angle B Y) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
    have he : (p.cellH Y : ℝ) / (2 * p.angle B Y) =
        ((p.cellH Y : ℝ) / p.angle B Y) / 2 := by ring
    rw [he] at hc
    linarith [hb.1]
  · refine (cellWindowLength_le_mul_height ha μ v hHone k).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold windowUpper
    have hi := one_div_le_one_div_of_le (p.angleMin_pos hB) hab.1
    linarith

theorem cellWindowLength_large_eventually {B : ℕ} (hB : 2 ≤ B) (T : ℕ) :
    ∀ᶠ Y in atTop, ∀ (μ : ℝ) (v k : ℤ),
      T ≤ cellWindowLength (p.angle B Y) μ v (p.cellH Y) k := by
  filter_upwards [p.cellWindowLength_comparable_eventually hB,
    p.cellH_cast_tendsto.eventually_ge_atTop ((T : ℝ) * (2 * p.angleMax B))]
    with Y hc hH
  intro μ v k
  have hdiv : (T : ℝ) ≤ (p.cellH Y : ℝ) / (2 * p.angleMax B) :=
    (le_div_iff₀ (mul_pos (by norm_num) (p.angleMax_pos hB))).mpr hH
  exact_mod_cast hdiv.trans (hc μ v k).1

/-- one fixed constant absorbs all true cell-window
lengths in the atom budget; the exponential exchange cost stays explicit.
-/
def atomBudgetConstant (B : ℕ) (κ : ℝ) : ℝ :=
  4 * (p.windowUpper B) ^ (1 - 1 / (2 * κ)) / p.reserveConstant B

theorem atomBudgetConstant_pos {B : ℕ} (hB : 2 ≤ B) (κ : ℝ) :
    0 < p.atomBudgetConstant B κ :=
  div_pos (mul_pos (by norm_num) (rpow_pos_of_pos (p.windowUpper_pos hB) _))
    (p.reserveConstant_pos hB)

theorem budget_bound_eventually {B : ℕ} (hB : 2 ≤ B) {κ : ℝ} (hκ : 2 ≤ κ) :
    ∀ᶠ Y in atTop, ∀ (μ : ℝ) (v k : ℤ),
      let Δ := cellWindowLength (p.angle B Y) μ v (p.cellH Y) k
      exp (5 * (L0 d Y : ℝ)) *
        (4 * (Δ : ℝ) * cellWidth κ Δ * ((2 * L0 d Y + 1) ^ (rank - 1) : ℕ)) /
        (p.selection B κ Y).threshold ≤ p.atomTheta κ (p.atomBudgetConstant B κ) Y := by
  filter_upwards [p.cellWindowLength_comparable_eventually hB,
    p.cellWindowLength_large_eventually hB 1,
    p.cellH_tendsto.eventually_gt_atTop 0] with Y hc hl hH
  intro μ v k
  dsimp only
  let Δ := cellWindowLength (p.angle B Y) μ v (p.cellH Y) k
  have hΔ : 0 < Δ := lt_of_lt_of_le Nat.zero_lt_one (hl μ v k)
  have hpow := cell_count_power_le hκ (p.windowUpper_pos hB) hH hΔ (hc μ v k).2
  have hρ := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y
  have hres := p.reserveConstant_pos hB
  have hHr : (0 : ℝ) < p.cellH Y := Nat.cast_pos.mpr hH
  have hnum := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ exp (5 * (L0 d Y : ℝ)) * 4 *
      ((2 * L0 d Y + 1) ^ (rank - 1) : ℕ) by positivity)
  have hh := div_le_div_of_nonneg_right hnum
    (mul_nonneg (mul_nonneg hres.le hρ.le) hHr.le)
  convert hh using 1
  · dsimp only [selection, Δ]
    ring
  · unfold atomTheta atomBudgetConstant atomDelta
    push_cast
    field_simp [hρ.ne', hres.ne', hHr.ne']
    <;> ring

end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
