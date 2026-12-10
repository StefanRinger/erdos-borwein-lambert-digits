import LambertDigits.Profiles.Adaptive.PositiveTailReading
import LambertDigits.Profiles.Adaptive.PositiveSlopeGrowth
import LambertDigits.Profiles.Adaptive.AdaptiveModulus

/-! # The entire scaled tail and its actual common exception rate -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto nu_tendsto)
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the remote cutoff beyond the retained word.
-/
def farTailCutoff (Y : ℝ) : ℕ := ⌊Y/2⌋₊

/-- Paper: prop:positive (Proposition F.32), the actual scaled reconstruction tail.
-/
def scaledTailEnvelope (C Y : ℝ) : ℝ :=
  40 * C * factorCountMeanConstant * exp (-2 * lambda Y) +
    6 * C * Y * exp (-(log 2 / 8) * Y)

/-- Paper: prop:positive (Proposition F.32), the actual scaled reconstruction tail.
-/
def tailFailureEnvelope (C Y : ℝ) : ℝ :=
  40 * C * factorCountMeanConstant * lambda Y * exp (-2 * lambda Y) +
    6 * C * Y ^ 2 * exp (-(log 2 / 8) * Y)

/-- Paper: prop:positive (Proposition F.32), the actual scaled reconstruction tail.
-/
def tailFailureNuEnvelope (C Y : ℝ) : ℝ :=
  40 * C * factorCountMeanConstant * lambda Y ^ 2 * exp (-2 * lambda Y) +
    6 * C * Y ^ 3 * exp (-(log 2 / 8) * Y)

/-- Paper: prop:positive (Proposition F.32), the actual scaled reconstruction tail.
-/
theorem recoveryTailScalesEventually {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, 10 ≤ Y ∧ 0 ≤ lambda Y ∧
      extendedLength B Y ≤ farTailCutoff Y ∧
      (farTailCutoff Y : ℝ) + 1 ≤ Y ∧
      (B : ℝ) ^ ell Y ≤ exp ((log 2 / 8) * Y) := by
  have hlog := baseLogPositive hB
  let a : ℝ := 4 / log (B : ℝ)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hc : 0 < log 2 / (8 * log (B : ℝ)) := by
    exact div_pos (log_pos one_lt_two) (mul_pos (by norm_num) hlog)
  filter_upwards [eventually_ge_atTop (10 : ℝ), lambda_tendsto.eventually_ge_atTop 1,
    lambda_tendsto.eventually_ge_atTop (a + 2),
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_sq_div_Y_tendsto.eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_sq_div_Y_tendsto.eventually (ge_mem_nhds hc)]
      with Y hY hlam hlarge hratio hsmall
  have hY0 : 0 < Y := by linarith
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ 4 * lambda Y / log (B : ℝ) by positivity)
  change (initialCutoff B Y : ℝ) < 4 * lambda Y / log (B : ℝ) + 1 at hceil
  have harg : 4 * lambda Y / log (B : ℝ) = a * lambda Y := by dsimp only [a]; ring
  rw [harg] at hceil
  have hH : (initialCutoff B Y : ℝ) ≤ lambda Y ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hlarge (show 0 ≤ lambda Y by linarith)]
  have hell : (ell Y : ℝ) ≤ lambda Y ^ 2 := Nat.floor_le (sq_nonneg _)
  have hL : (extendedLength B Y : ℝ) ≤ 2 * lambda Y ^ 2 := by
    simp only [extendedLength, Nat.cast_add]
    linarith
  have hquarter := (div_le_iff₀ hY0).mp hratio
  have hLJ : extendedLength B Y ≤ farTailCutoff Y := Nat.le_floor (by linarith)
  have hJ : (farTailCutoff Y : ℝ) ≤ Y / 2 := Nat.floor_le (by positivity)
  have hsmall' := (div_le_iff₀ hY0).mp hsmall
  have hcancel : log (B : ℝ) * (log 2 / (8 * log (B : ℝ)) * Y) =
      (log 2 / 8) * Y := by field_simp [hlog.ne'] <;> ring
  have hexponent : log (B : ℝ) * (ell Y : ℝ) ≤ (log 2 / 8) * Y := by
    calc
      _ ≤ log (B : ℝ) * lambda Y ^ 2 := mul_le_mul_of_nonneg_left hell hlog.le
      _ ≤ log (B : ℝ) * (log 2 / (8 * log (B : ℝ)) * Y) :=
        mul_le_mul_of_nonneg_left hsmall' hlog.le
      _ = _ := hcancel
  refine ⟨hY, by linarith, hLJ, by linarith, ?_⟩
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB0]
  exact exp_le_exp.mpr hexponent

/-- Paper: prop:positive (Proposition F.32), the actual scaled reconstruction tail.
-/
theorem scaledTailTwoRangeBound {B : ℕ} (hB : 2 ≤ B)
    {C Y : ℝ} (hC : 0 ≤ C) (hY : 10 ≤ Y)
    (hpow : (B : ℝ) ^ ell Y ≤ exp ((log 2 / 8) * Y)) :
    (B : ℝ) ^ ell Y *
      ((10 * C * factorCountMeanConstant * log (10 * Y) ^ 2) /
          (B : ℝ) ^ extendedLength B Y +
        C * (4 * Y + (farTailCutoff Y : ℝ) + 3) /
          (B : ℝ) ^ farTailCutoff Y) ≤ scaledTailEnvelope C Y := by
  have hY0 : 0 < Y := by linarith
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hact := factorCountMeanConstantPos
  have hcoef : 0 ≤ 10 * C * factorCountMeanConstant := by positivity
  have hlogY : log Y = exp (lambda Y) := (Real.exp_log (log_pos (by linarith))).symm
  have hlogup : log (10 * Y) ≤ 2 * log Y := by
    rw [log_mul (by norm_num : (10 : ℝ) ≠ 0) hY0.ne']
    have hh := log_le_log (by norm_num : (0 : ℝ) < 10) hY
    linarith
  have hlog0 : 0 ≤ log (10 * Y) := log_nonneg (by linarith)
  have hlogsq : log (10 * Y) ^ 2 ≤ 4 * log Y ^ 2 := by
    have hh := pow_le_pow_left₀ hlog0 hlogup 2
    nlinarith
  have hpowid : log Y ^ 2 * exp (-4 * lambda Y) = exp (-2 * lambda Y) := by
    rw [hlogY, pow_two, ← exp_add, ← exp_add]
    congr 1
    ring
  have hnear : (B : ℝ) ^ ell Y *
      ((10 * C * factorCountMeanConstant * log (10 * Y) ^ 2) /
        (B : ℝ) ^ extendedLength B Y) ≤
      40 * C * factorCountMeanConstant * exp (-2 * lambda Y) := by
    calc
      _ = (10 * C * factorCountMeanConstant) *
          (log (10 * Y) ^ 2 * PositiveTower.baseWeight B (initialCutoff B Y)) := by
        simp only [extendedLength, pow_add, PositiveTower.baseWeight]
        field_simp [hB0.ne'] <;> ring
      _ ≤ (10 * C * factorCountMeanConstant) *
          (4 * log Y ^ 2 * exp (-4 * lambda Y)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hlogsq (initialCutoffWeightBound hB Y)
            (PositiveTower.baseWeightPositive hB _).le (by positivity)) hcoef
      _ = _ := by rw [mul_assoc 4, hpowid]; ring
  have hJup : (farTailCutoff Y : ℝ) ≤ Y / 2 := Nat.floor_le (by positivity)
  have hJlo : Y / 4 ≤ (farTailCutoff Y : ℝ) := by
    have hh := Nat.lt_floor_add_one (Y / 2)
    change Y / 2 < (farTailCutoff Y : ℝ) + 1 at hh
    linarith
  have hlogB : log 2 ≤ log (B : ℝ) :=
    log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hB)
  have hJpow : exp ((log 2 / 4) * Y) ≤ (B : ℝ) ^ farTailCutoff Y := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB0]
    apply exp_le_exp.mpr
    have hh := mul_le_mul hlogB hJlo (by linarith : 0 ≤ Y / 4) (baseLogPositive hB).le
    nlinarith
  have hinv : 1 / (B : ℝ) ^ farTailCutoff Y ≤ exp (-(log 2 / 4) * Y) := by
    calc
      _ ≤ 1 / exp ((log 2 / 4) * Y) := one_div_le_one_div_of_le (exp_pos _) hJpow
      _ = _ := by rw [show -(log 2 / 4) * Y = -((log 2 / 4) * Y) by ring, exp_neg]; simp
  have hscaled : (B : ℝ) ^ ell Y / (B : ℝ) ^ farTailCutoff Y ≤
      exp (-(log 2 / 8) * Y) := by
    calc
      _ = (B : ℝ) ^ ell Y * (1 / (B : ℝ) ^ farTailCutoff Y) := by ring
      _ ≤ exp ((log 2 / 8) * Y) * exp (-(log 2 / 4) * Y) :=
        mul_le_mul hpow hinv (by positivity) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  have hnum : C * (4 * Y + (farTailCutoff Y : ℝ) + 3) ≤ 6 * C * Y := by
    have hh := mul_le_mul_of_nonneg_left
      (show 4 * Y + (farTailCutoff Y : ℝ) + 3 ≤ 6 * Y by linarith) hC
    nlinarith
  have hfar : (B : ℝ) ^ ell Y *
      (C * (4 * Y + (farTailCutoff Y : ℝ) + 3) /
        (B : ℝ) ^ farTailCutoff Y) ≤
      6 * C * Y * exp (-(log 2 / 8) * Y) := by
    calc
      _ = (C * (4 * Y + (farTailCutoff Y : ℝ) + 3)) *
          ((B : ℝ) ^ ell Y / (B : ℝ) ^ farTailCutoff Y) := by ring
      _ ≤ _ := mul_le_mul hnum hscaled (by positivity) (by positivity)
  rw [mul_add]
  exact add_le_add hnear hfar

/-- Paper: prop:positive (Proposition F.32), the actual scaled reconstruction tail.
-/
theorem tailFailureEnvelopeTendsto (C : ℝ) :
    Tendsto (tailFailureEnvelope C) atTop (𝓝 0) := by
  have hnear : Tendsto (fun Y =>
      40 * C * factorCountMeanConstant * lambda Y * exp (-2 * lambda Y))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one, mul_zero, mul_assoc] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 2 (by norm_num)).comp
        lambda_tendsto).const_mul (40 * C * factorCountMeanConstant)
  have hfar : Tendsto (fun Y : ℝ => 6 * C * Y ^ 2 * exp (-(log 2 / 8) * Y))
      atTop (𝓝 0) := by
    simpa only [Real.rpow_two, mul_zero, mul_assoc] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (log 2 / 8)
        (div_pos (log_pos one_lt_two) (by norm_num))).const_mul (6 * C)
  change Tendsto (fun Y =>
    40 * C * factorCountMeanConstant * lambda Y * exp (-2 * lambda Y) +
      6 * C * Y ^ 2 * exp (-(log 2 / 8) * Y)) atTop (𝓝 0)
  simpa only [add_zero] using hnear.add hfar

/-- Paper: prop:positive (Proposition F.32), the actual scaled reconstruction tail.
-/
theorem tailFailureNuEnvelopeTendsto (C : ℝ) :
    Tendsto (tailFailureNuEnvelope C) atTop (𝓝 0) := by
  have hnear : Tendsto (fun Y =>
      40 * C * factorCountMeanConstant * lambda Y ^ 2 * exp (-2 * lambda Y))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_two, mul_zero, mul_assoc] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 2 (by norm_num)).comp
        lambda_tendsto).const_mul (40 * C * factorCountMeanConstant)
  have hfar : Tendsto (fun Y : ℝ => 6 * C * Y ^ 3 * exp (-(log 2 / 8) * Y))
      atTop (𝓝 0) := by
    simpa only [Real.rpow_ofNat, mul_zero, mul_assoc] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (log 2 / 8)
        (div_pos (log_pos one_lt_two) (by norm_num))).const_mul (6 * C)
  change Tendsto (fun Y =>
    40 * C * factorCountMeanConstant * lambda Y ^ 2 * exp (-2 * lambda Y) +
      6 * C * Y ^ 3 * exp (-(log 2 / 8) * Y)) atTop (𝓝 0)
  simpa only [add_zero] using hnear.add hfar

/-- Paper: prop:positive (Proposition F.32), the actual scaled reconstruction tail.
-/
theorem tailFailureEnvelopeLeInvNuEventually {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, tailFailureEnvelope C Y ≤ 1 / nu Y := by
  have hact := factorCountMeanConstantPos
  filter_upwards [eventually_gt_atTop (1 : ℝ), lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_gt_atTop 0,
    (tailFailureNuEnvelopeTendsto C).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with Y hY hlam hnu hsmall
  have hlam0 : 0 ≤ lambda Y := by linarith
  have hnuLam : nu Y ≤ lambda Y := log_le_self hlam0
  have hlamY : lambda Y ≤ Y :=
    (log_le_self (log_pos hY).le).trans (log_le_self (by linarith))
  have hnuY := hnuLam.trans hlamY
  have hnear : nu Y *
      (40 * C * factorCountMeanConstant * lambda Y * exp (-2 * lambda Y)) ≤
      40 * C * factorCountMeanConstant * lambda Y ^ 2 * exp (-2 * lambda Y) := by
    have hh := mul_le_mul_of_nonneg_right hnuLam
      (show 0 ≤ 40 * C * factorCountMeanConstant * lambda Y * exp (-2 * lambda Y)
        by positivity)
    nlinarith
  have hfar : nu Y * (6 * C * Y ^ 2 * exp (-(log 2 / 8) * Y)) ≤
      6 * C * Y ^ 3 * exp (-(log 2 / 8) * Y) := by
    have hh := mul_le_mul_of_nonneg_right hnuY
      (show 0 ≤ 6 * C * Y ^ 2 * exp (-(log 2 / 8) * Y) by positivity)
    nlinarith
  apply (le_div_iff₀ hnu).mpr
  calc
    _ = nu Y * (40 * C * factorCountMeanConstant * lambda Y * exp (-2 * lambda Y)) +
        nu Y * (6 * C * Y ^ 2 * exp (-(log 2 / 8) * Y)) := by
      unfold tailFailureEnvelope
      ring
    _ ≤ tailFailureNuEnvelope C Y := add_le_add hnear hfar
    _ ≤ 1 := hsmall

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.recoveryTailScalesEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.scaledTailTwoRangeBound
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.tailFailureEnvelopeTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.tailFailureNuEnvelopeTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.tailFailureEnvelopeLeInvNuEventually
