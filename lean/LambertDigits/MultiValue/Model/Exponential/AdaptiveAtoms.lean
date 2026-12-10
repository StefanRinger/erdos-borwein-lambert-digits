import LambertDigits.MultiValue.Model.Exponential.AdaptiveAtomBounds
import LambertDigits.MultiValue.Model.Exponential.AdaptiveFiniteType

/-! # Closed adaptive multi-value local atoms

every deterministic field of the actual finite-source
atom is now proved from the literal scales. The uniform finite-type input
is precisely the arithmetic input supplied by the finite family theorem.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

/-- all deterministic atom inequalities hold for
the actual adaptive construction, with no atom or coverage premise.
-/
theorem actualAtomScales_eventually (C : ModelData d) {B : ℕ}
    (h : C.PaperParameters B) (hB : 2 ≤ B) {κ c₀ : ℝ}
    (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (ht : ∀ b ∈ d.independentClasses B, ∀ n : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |logRatio (a b) B - (n : ℝ) / q|)
    (hp : ∀ Y, MultiplicativelyIndependent (a (p.classIndex Y)) B)
    (htheta : C.theta = p.atomTheta κ (p.atomBudgetConstant B κ)) :
    ∀ᶠ Y in atTop, C.ActualAtomScales B Y (p.selection B κ Y) κ c₀ := by
  have hκ0 : 0 < κ := by linarith
  filter_upwards [p.cellH_cast_tendsto.eventually_ge_atTop 16,
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.L0_tendsto d.majorantModel).eventually_ge_atTop 16,
    p.typical_bulk_eventually,
    p.mantissa_threshold_eventually hB hκ hc₀ ht hp,
    p.selection_threshold_pos_eventually hB κ,
    p.selection_gap_bound_eventually C h hB κ,
    p.selection_width_bound_eventually C h hB hκ0,
    p.budget_bound_eventually hB hκ] with Y hH hL hbulk hwindow hthreshold hgap hwidth hbudget
  have hH0 : 0 < p.cellH Y := by exact_mod_cast (show (0 : ℝ) < p.cellH Y by linarith)
  have hmean : C.mean Y (p.classIndex Y) = p.mean Y := C.mean_eq_classWindowMass h Y _
  refine {
    angle_pos := p.angle_pos hB Y
    theta_nonneg := fun b => (p.classWeight_pos Y b).le
    theta_pivot := p.classWeight_self Y
    class_logs := p.selection_class_logs B κ Y
    base_log := p.selection_base_log B κ Y
    kappa_ge_two := hκ
    c_pos := hc₀
    finite_type := p.pivot_finiteType ht hp Y
    height_large := hH
    radius_large := hL
    height_square := ?_
    pivot_bulk := ?_
    window_large := fun c => hwindow C c
    threshold_pos := hthreshold
    probability_pos := ?_
    gap_bound := hgap
    width_bound := hwidth
    budget_bound := ?_ }
  · change (p.cellH Y : ℝ)^2 ≤ C.mean Y (p.classIndex Y)
    rw [hmean]
    exact p.cellH_sq_le_mean Y
  · change ((L0 d Y : ℝ) + 4) * p.cellH Y ≤ C.mean Y (p.classIndex Y) / 2
    rw [hmean]
    exact hbulk
  · rw [htheta]
    exact p.atomTheta_pos κ (p.atomBudgetConstant_pos hB κ) hH0
  · intro c
    rw [htheta]
    exact hbudget _ _ _

/-- Local-atom step: the actual selected finite
remainder carrier satisfies the required atom theorem unconditionally
from the explicit finite-type theorem and the chosen positive-share pivot.
-/
theorem selectedPaperData_localAtoms {B : ℕ} (hB : 2 ≤ B) {κ c₀ : ℝ}
    (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (ht : ∀ b ∈ d.independentClasses B, ∀ n : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |logRatio (a b) B - (n : ℝ) / q|)
    (hp : ∀ Y, MultiplicativelyIndependent (a (p.classIndex Y)) B) :
    (selectedPaperData d B (p.atomTheta κ (p.atomBudgetConstant B κ))
      (p.selection B κ)).LocalAtoms (by omega : 0 < B) := by
  apply selectedPaperData_localAtoms_of_scales d (by omega : 0 < B)
    (p.atomTheta κ (p.atomBudgetConstant B κ)) (p.selection B κ) κ c₀
  exact p.actualAtomScales_eventually _
    (paperData_parameters d B _ (zeroPaperSelection d B _)) hB hκ hc₀ ht hp rfl

end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
