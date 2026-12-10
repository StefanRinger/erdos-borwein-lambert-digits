import LambertDigits.Resonance.LinearConstants
import LambertDigits.Resonance.LinearError
import LambertDigits.Resonance.LinearGap
import LambertDigits.MultiValue.Model.Exponential.AdaptiveAtoms

/-! # The adaptive atom inequalities with a distinguished linear factor -/

noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters
open LambertDigits.Resonance.Geometry.Converse

variable {a : Fin 2 → ℕ} {d : MultiValueData a} (p : WindowPivot d)

/-- The target and tail together use at most one quarter of the width
available on each actual window. This absorbs both linear corrections. -/
private theorem width_eventually {κ CT CW : ℝ}
    (hκ : 0 < κ) (hCT : 0 ≤ CT) (hCW : 0 < CW) {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, ∀ (M : ℝ) (K : ℕ) (e : ℝ), p.mean Y ≤ M → 0 < K →
      (K : ℝ) ≤ CW * p.cellH Y → e ≤ p.tailFactor κ B Y →
      CT * p.base Y ^ (-2 * M) + 2 * p.rhoMax Y * p.tailFactor κ B Y +
        2 * p.rhoMax Y * e ≤
        p.rhoMin Y * log (p.base Y) * cellWidth κ K := by
  have hc : 0 < CW ^ (-1 / (2 * κ)) / 4 := by positivity
  filter_upwards [(p.target_tail_div_widthScale_tendsto_zero κ hCT hB).eventually_le_const hc,
    p.cellH_tendsto.eventually_gt_atTop 0] with Y hsmall hH
  intro M K e hM hK hKH he
  have hw := (div_le_iff₀ (p.widthScale_pos κ hH)).mp hsmall
  have hwidth := cellWidth_lower_of_cell_length_le hκ hCW hH hK hKH
  have ht := mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (p.base_one_le Y) (show -2 * M ≤ -2 * p.mean Y by linarith)) hCT
  have ht0 := mul_nonneg hCT (rpow_nonneg (p.base_pos Y).le (-2 * p.mean Y))
  have herr := mul_le_mul_of_nonneg_left he (p.rhoMax_pos Y).le
  calc
    _ ≤ CW ^ (-1 / (2 * κ)) * p.widthScale κ Y := by linarith
    _ = p.rhoMin Y * log (p.base Y) *
        (CW ^ (-1 / (2 * κ)) * cellWidth κ (p.cellH Y)) := by
      unfold WindowPivot.widthScale WindowPivot.atomDelta
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hwidth
      (mul_nonneg (p.rhoMin_pos Y).le (p.log_base_pos Y).le)

/-- A positive power of the total prime mass in the distinguished class
suffices, even when the adaptive pivot is the other class. -/
theorem budget_eventually (C : ModelData d) {B : ℕ}
    (h : C.PaperParameters B) (hB : 2 ≤ B) {κ c₀ : ℝ}
    (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (ht : ∀ b ∈ d.independentClasses B, ∀ n : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |logRatio (a b) B - (n : ℝ) / q|)
    (hp : ∀ Y, MultiplicativelyIndependent (a (p.classIndex Y)) B)
    (htheta : C.theta = p.atomTheta κ (p.atomBudgetConstant B κ))
    {η : ℝ} (he : 0 < η) (hκe : 2 / η ≤ κ)
    (hlow : ∀ᶠ Y : ℕ in atTop, (lambda d Y) ^ η / 2 ≤ d.classWindowMass Y 0) :
    ∀ᶠ Y in atTop, Budget C B Y (p.selection B κ Y) κ c₀ := by
  have hκ0 : 0 < κ := by linarith
  filter_upwards [p.actualAtomScales_eventually C h hB hκ hc₀ ht hp htheta,
    error_eventually p he hκ0 hκe hlow B, gap_eventually p κ hB,
    width_eventually p hκ0 (show 0 ≤ (1 : ℝ) / |(d.coeff 1 : ℝ)| by positivity)
      (p.windowUpper_pos hB) hB,
    p.cellWindowLength_comparable_eventually hB, p.cellWindowLength_large_eventually hB 1]
    with Y hscales herr hgap hwidth hcomp hlarge
  have hμ : C.mean Y = d.classWindowMass (Y : ℝ) := funext (C.mean_eq_classWindowMass h Y)
  have hD := mean_le_reference d Y
  refine ⟨hscales, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hμ]
    exact herr.1
  · rw [hμ]
    exact hD
  · rw [hμ]
    exact herr.1.trans hD
  · rw [hμ]
    exact herr.2.1
  · rw [hμ, h.L_eq, h.J_eq]
    exact hgap
  · intro c
    rw [hμ, h.J_eq, p.selection_rhoMin]
    exact hwidth _ _ _ (p.selection_totalMean_ge_mean B κ Y)
      (lt_of_lt_of_le Nat.zero_lt_one (hlarge _ _ _)) (hcomp _ _ _).2 herr.2.2

end LambertDigits.Resonance.Lattice.Linear
#print axioms LambertDigits.Resonance.Lattice.Linear.budget_eventually
