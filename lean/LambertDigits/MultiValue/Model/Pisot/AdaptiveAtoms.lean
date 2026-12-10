import LambertDigits.MultiValue.Model.Pisot.TorusAtoms
import LambertDigits.MultiValue.Model.Pisot.AdaptiveWindows
import LambertDigits.MultiValue.Model.Exponential.AdaptiveWidth
import LambertDigits.MultiValue.Model.Exponential.AdaptiveAtomBounds

/-! # Closed adaptive cube scales for every active Pisot value

the common finite family type fixes the window threshold
before the pivot varies. All actual target, tail and exchange budgets follow
from the genuine class means and the common arithmetic scale.
-/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
open LambertDigits.MultiValue.Model.Pisot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

theorem real_pivot_finiteType {β κ c₀ : ℝ}
    (ht : ∀ b : Fin rank, ∀ n : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |log β / log (a b : ℝ) - (n : ℝ) / q|) (Y : ℕ) :
    ∀ n : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |p.realAngle β Y - (n : ℝ) / q| :=
  ht (p.classIndex Y)

/-- The actual real windows uniformly dominate every class threshold. -/
theorem real_mantissa_threshold_eventually {β : ℝ} (hβ : 1 < β) {κ c₀ : ℝ}
    (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (ht : ∀ b : Fin rank, ∀ n : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |log β / log (a b : ℝ) - (n : ℝ) / q|) :
    ∀ᶠ Y in atTop, ∀ (C : ModelData d) (c : C.ActualCell Y (p.realSelection β κ Y)),
      multiMantissaThreshold (C.pivotValue_one_lt (p.realSelection β κ Y)) hκ hc₀
        (p.real_pivot_finiteType ht Y) (p.classIndex Y) (p.classWeight_self Y) ≤
      cellWindowLength (p.realAngle β Y)
        ((p.realSelection β κ Y).effectiveMean (C.mean Y))
        (MembershipParameters.center d Y (p.classIndex Y)) (p.cellH Y) c.2 := by
  have ha (b : Fin rank) : 1 < (a b : ℝ) := by
    exact_mod_cast (show 1 < a b by have := d.two_le_value b; omega)
  have hself (b : Fin rank) : (log (a b : ℝ) / log (a b : ℝ)) = 1 :=
    div_self (log_pos (ha b)).ne'
  let threshold (b : Fin rank) : ℕ :=
    multiMantissaThreshold (ha b) hκ hc₀ (ht b)
      (theta := fun j : Fin rank => log (a j : ℝ) / log (a b : ℝ)) b (hself b)
  let T : ℕ := (univ : Finset (Fin rank)).sup threshold
  filter_upwards [p.realCellWindowLength_large_eventually hβ T] with Y hY
  intro C c
  have hle : threshold (p.classIndex Y) ≤ T := Finset.le_sup (f := threshold) (mem_univ _)
  have hthreshold : threshold (p.classIndex Y) =
      multiMantissaThreshold (C.pivotValue_one_lt (p.realSelection β κ Y)) hκ hc₀
        (p.real_pivot_finiteType ht Y) (p.classIndex Y) (p.classWeight_self Y) := rfl
  rw [hthreshold] at hle
  exact hle.trans (hY _ _ _)

/-- The full source carrier needs only the actual integer geometry at two. -/
theorem real_selection_width_bound_eventually (C : ModelData d)
    (h : C.PaperParameters 2) {β κ CT : ℝ} (hβ : 1 < β) (hκ : 0 < κ) (hCT : 0 ≤ CT) :
    ∀ᶠ Y in atTop, ∀ c : C.ActualCell Y (p.realSelection β κ Y),
      CT * (a (p.realSelection β κ Y).pivot : ℝ) ^
        (-2 * (p.realSelection β κ Y).totalMean (C.mean Y)) +
        (p.realSelection β κ Y).rhoMax a *
          (p.realSelection β κ Y).tailFactor (a (p.realSelection β κ Y).pivot) (C.J Y) ≤
      (p.realSelection β κ Y).rhoMin a * log (a (p.realSelection β κ Y).pivot : ℝ) * cellWidth κ
        (cellWindowLength (p.realSelection β κ Y).angle
          ((p.realSelection β κ Y).effectiveMean (C.mean Y))
          ((p.realSelection β κ Y).center (p.realSelection β κ Y).pivot)
          (p.realSelection β κ Y).H c.2) := by
  filter_upwards [p.target_tail_le_cellWidth_eventually hκ hCT
      (p.realWindowUpper_pos hβ) (by norm_num : 2 ≤ (2 : ℕ)),
    p.realCellWindowLength_comparable_eventually hβ,
    p.realCellWindowLength_large_eventually hβ 1] with Y hwidth hcomp hlarge
  intro c
  have hM : p.mean Y ≤ (p.realSelection β κ Y).totalMean (C.mean Y) := by
    rw [show C.mean Y = d.classWindowMass (Y : ℝ) from funext (C.mean_eq_classWindowMass h Y)]
    exact p.realSelection_totalMean_ge_mean β κ Y
  have hw := hwidth ((p.realSelection β κ Y).totalMean (C.mean Y))
    (cellWindowLength (p.realAngle β Y) ((p.realSelection β κ Y).effectiveMean (C.mean Y))
      ((p.realSelection β κ Y).center (p.realSelection β κ Y).pivot) (p.cellH Y) c.2) hM
    (lt_of_lt_of_le Nat.zero_lt_one (hlarge _ _ _)) (hcomp _ _ _).2
  simpa only [h.J_eq, CellParameters.rhoMin, CellParameters.rhoMax, SelectionParameters.tailFactor,
    rhoMin, rhoMax, tailFactor, selectedRatio, totalWeight, realSelection, base, neg_mul] using hw

/-- all deterministic fields of the true full signed
cube atom hold for the adaptive class selection, without a separate
coverage, exchange or tail hypothesis.
-/
theorem actualCubeAtomScales_eventually (C : ModelData d) (h : C.PaperParameters 2)
    {q : ℕ} {Φ : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} {v : Fin q → ℝ}
    {grid : ℕ} {hgrid : 0 < grid} (G : LambertDigits.Pisot.Transfer.CubeExchangeGeometry Φ β v grid hgrid)
    (hβ : 1 < β) {κ c₀ : ℝ} (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (ht : ∀ b : Fin rank, ∀ n : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |log β / log (a b : ℝ) - (n : ℝ) / q|)
    (htheta : C.theta = p.atomTheta κ (p.realAtomBudgetConstant β κ)) :
    ∀ᶠ Y in atTop, ActualCubeAtomScales C G Y (p.realSelection β κ Y) κ c₀ := by
  have hκ0 : 0 < κ := by linarith
  have habs : 0 < |(d.coeff 1 : ℝ)| := abs_pos.mpr (exceptional_constant_ne_zero d)
  have hgap := (p.full_gap_tendsto_zero κ (by norm_num : 2 ≤ (2 : ℕ))).eventually_lt_const
    (div_pos G.gap_pos habs)
  have hwidth := p.real_selection_width_bound_eventually C h hβ hκ0
    (show 0 ≤ G.width / |(d.coeff 1 : ℝ)| from div_nonneg G.width_pos.le habs.le)
  filter_upwards [p.cellH_cast_tendsto.eventually_ge_atTop 16,
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.L0_tendsto d.majorantModel).eventually_ge_atTop 16,
    p.typical_bulk_eventually,
    p.real_mantissa_threshold_eventually hβ hκ hc₀ ht,
    p.realSelection_threshold_pos_eventually hβ κ,
    hgap, hwidth, p.realBudget_bound_eventually hβ hκ,
    d.wordLengthNat_tendsto.eventually_ge_atTop 1]
    with Y hH hL hbulk hwindow hthreshold hgap hwidth hbudget hword
  have hH0 : 0 < p.cellH Y := by exact_mod_cast (show (0 : ℝ) < p.cellH Y by linarith)
  have hmean : C.mean Y (p.classIndex Y) = p.mean Y := C.mean_eq_classWindowMass h Y _
  refine {
    base_pos := lt_trans (by norm_num) hβ
    wordLength_pos := by rw [h.L_eq]; exact hword
    angle_pos := p.realAngle_pos hβ Y
    theta_nonneg := fun b => (p.classWeight_pos Y b).le
    theta_pivot := p.classWeight_self Y
    class_logs := p.realSelection_class_logs β κ Y
    base_log := p.realSelection_base_log β κ Y
    kappa_ge_two := hκ
    c_pos := hc₀
    finite_type := p.real_pivot_finiteType ht Y
    height_large := hH
    radius_large := hL
    height_square := ?_
    pivot_bulk := ?_
    window_large := fun c => hwindow C c
    threshold_pos := hthreshold
    probability_pos := ?_
    gap_bound := ?_
    width_bound := hwidth
    budget_bound := ?_ }
  · change (p.cellH Y : ℝ)^2 ≤ C.mean Y (p.classIndex Y)
    rw [hmean]
    exact p.cellH_sq_le_mean Y
  · change ((L0 d Y : ℝ) + 4) * p.cellH Y ≤ C.mean Y (p.classIndex Y) / 2
    rw [hmean]
    exact hbulk
  · rw [htheta]
    exact p.atomTheta_pos κ (p.realAtomBudgetConstant_pos hβ κ) hH0
  · simpa only [h.J_eq, CellParameters.rhoMax, SelectionParameters.tailFactor,
      rhoMax, tailFactor, selectedRatio, totalWeight, realSelection, base] using hgap
  · intro c
    rw [htheta]
    exact hbudget _ _ _

#print axioms actualCubeAtomScales_eventually
end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
