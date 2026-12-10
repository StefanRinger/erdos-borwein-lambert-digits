import LambertDigits.PrimeInputs.Foundations
import LambertDigits.Collision.ImportShifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The choice `L = exp(c₁ √λ / 2)` and the absolute exponent a -/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.PrimeInputs

def choiceL (c₁ X : ℝ) : ℝ :=
  Real.exp ((c₁ / 2) * Real.sqrt (LambertDigits.Collision.lambda X))

def choiceA (c₁ c : ℝ) : ℝ := c₁ * c / 4

theorem choice_a_pos {c₁ c : ℝ} (h₁ : 0 < c₁) (hc : 0 < c) :
    0 < choiceA c₁ c := by unfold choiceA; positivity

theorem choice_l_rpow (c₁ c X : ℝ) :
    choiceL c₁ X ^ c =
      Real.exp (2 * choiceA c₁ c * Real.sqrt (LambertDigits.Collision.lambda X)) := by
  rw [choiceL, ← Real.exp_mul]
  congr 1
  unfold choiceA
  ring

theorem choice_l_neg_rpow (c₁ c X : ℝ) :
    choiceL c₁ X ^ (-c) =
      Real.exp (-2 * choiceA c₁ c * Real.sqrt (LambertDigits.Collision.lambda X)) := by
  rw [choiceL, ← Real.exp_mul]
  congr 1
  unfold choiceA
  ring

theorem choice_l_tendsto {c₁ : ℝ} (h₁ : 0 < c₁) :
    Tendsto (choiceL c₁) atTop atTop := by
  exact Real.tendsto_exp_atTop.comp
    (LambertDigits.Collision.sqrt_lambda_tendsto.const_mul_atTop (by positivity : 0 < c₁ / 2))

/-- All asymptotic side conditions hold before functions and test
parameters are chosen. The threshold depends only on absolute constants. -/
theorem eventually_parameter_bounds {c₁ c H : ℝ}
    (h₁ : 0 < c₁) (hc : 0 < c) (hH : 0 < H) (K : ℝ) :
    ∀ᶠ X : ℝ in atTop,
      1 < X ∧ 1 ≤ LambertDigits.Collision.lambda X ∧
      1 ≤ choiceL c₁ X ∧ choiceL c₁ X ≤ Real.log X ∧
      K * choiceL c₁ X ≤
        Real.exp (c₁ * Real.sqrt (LambertDigits.Collision.lambda X)) ∧
      Real.exp (choiceA c₁ c * Real.sqrt (LambertDigits.Collision.lambda X)) ≤
        choiceL c₁ X ^ c ∧
      Real.exp (choiceA c₁ c * Real.sqrt (LambertDigits.Collision.lambda X)) ≤
        H * choiceL c₁ X ^ c ∧
      Real.exp (choiceA c₁ c * Real.sqrt (LambertDigits.Collision.lambda X)) ≤ Real.sqrt X ∧
      choiceL c₁ X ^ (-c) ≤
        Real.exp (-choiceA c₁ c * Real.sqrt (LambertDigits.Collision.lambda X)) := by
  have ha : 0 < choiceA c₁ c := choice_a_pos h₁ hc
  have haTop : Tendsto
      (fun X => Real.exp (choiceA c₁ c * Real.sqrt (LambertDigits.Collision.lambda X)))
      atTop atTop := Real.tendsto_exp_atTop.comp
    (LambertDigits.Collision.sqrt_lambda_tendsto.const_mul_atTop ha)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    LambertDigits.Collision.lambda_tendsto.eventually_ge_atTop 1,
    LambertDigits.Collision.sqrt_lambda_tendsto.eventually_ge_atTop (c₁ / 2),
    (choice_l_tendsto h₁).eventually_ge_atTop K,
    haTop.eventually_ge_atTop (1 / H),
    LambertDigits.Collision.eventually_importRange_lt_sqrt (choiceA c₁ c)]
    with X hX hl hs hK hHinv hW
  have hs0 := Real.sqrt_nonneg (LambertDigits.Collision.lambda X)
  have hsq := Real.sq_sqrt (by linarith : 0 ≤ LambertDigits.Collision.lambda X)
  have hLpos : 0 < choiceL c₁ X := Real.exp_pos _
  have hL : 1 ≤ choiceL c₁ X := by
    apply Real.one_le_exp_iff.mpr
    exact mul_nonneg (by positivity) hs0
  have hLupper : choiceL c₁ X ≤ Real.log X := by
    have he : (c₁ / 2) * Real.sqrt (LambertDigits.Collision.lambda X) ≤
        LambertDigits.Collision.lambda X := by nlinarith
    exact (Real.exp_le_exp.mpr he).trans_eq
      (Real.exp_log (Real.log_pos hX))
  have hKL : K * choiceL c₁ X ≤
      Real.exp (c₁ * Real.sqrt (LambertDigits.Collision.lambda X)) := by
    calc
      _ ≤ choiceL c₁ X * choiceL c₁ X :=
        mul_le_mul_of_nonneg_right hK hLpos.le
      _ = _ := by rw [choiceL, ← Real.exp_add]; congr 1; ring
  have hRange : Real.exp (choiceA c₁ c * Real.sqrt (LambertDigits.Collision.lambda X)) ≤
      choiceL c₁ X ^ c := by
    rw [choice_l_rpow]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ha.le hs0]
  have hHmul : 1 ≤ H *
      Real.exp (choiceA c₁ c * Real.sqrt (LambertDigits.Collision.lambda X)) := by
    have hm := mul_le_mul_of_nonneg_left hHinv hH.le
    simpa only [mul_one_div_cancel hH.ne'] using hm
  have hShift : Real.exp (choiceA c₁ c * Real.sqrt (LambertDigits.Collision.lambda X)) ≤
      H * choiceL c₁ X ^ c := by
    calc
      _ ≤ (H * Real.exp (choiceA c₁ c * Real.sqrt (LambertDigits.Collision.lambda X))) *
          Real.exp (choiceA c₁ c * Real.sqrt (LambertDigits.Collision.lambda X)) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hHmul
          (Real.exp_pos (choiceA c₁ c * Real.sqrt (LambertDigits.Collision.lambda X))).le
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add, choice_l_rpow]
        congr 2
        ring
  have hDecay : choiceL c₁ X ^ (-c) ≤
      Real.exp (-choiceA c₁ c * Real.sqrt (LambertDigits.Collision.lambda X)) := by
    rw [choice_l_neg_rpow]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ha.le hs0]
  exact ⟨hX, hl, hL, hLupper, hKL, hRange, hShift, hW.le, hDecay⟩

#print axioms eventually_parameter_bounds

end LambertDigits.PrimeInputs
