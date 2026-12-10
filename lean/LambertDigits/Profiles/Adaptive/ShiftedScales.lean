import LambertDigits.Profiles.Adaptive.WindowMertens
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The shifted real scales centered at the actual bounded-spread integers

No x^(2/3) center displacement is introduced: the center remains h=v.
-/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Step 2. The center is the actual integer h.
-/
def shiftedLambda (h : ℕ) (t : ℝ) : ℝ := (h : ℝ) + t * sqrt (h : ℝ)

/-- Paper: prop:bounded (Proposition F.33), Step 2. The full real output scale.
-/
def shiftedScale (h : ℕ) (t : ℝ) : ℝ := exp (exp (shiftedLambda h t))

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem shiftedScaleLambda (h : ℕ) (t : ℝ) :
    LambertDigits.Arithmetic.Model.PaperParameter.lambda (shiftedScale h t) = shiftedLambda h t := by
  change log (log (exp (exp (shiftedLambda h t)))) = shiftedLambda h t
  rw [Real.log_exp, Real.log_exp]

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem shiftedScaleNu (h : ℕ) (t : ℝ) :
    LambertDigits.Arithmetic.Model.PaperParameter.nu (shiftedScale h t) = log (shiftedLambda h t) := by
  change log (LambertDigits.Arithmetic.Model.PaperParameter.lambda (shiftedScale h t)) = log (shiftedLambda h t)
  rw [shiftedScaleLambda]

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem sqrtDivCenterTendsto {h : ℕ → ℕ} (hh : Tendsto h atTop atTop) :
    Tendsto (fun i => sqrt (h i : ℝ) / (h i : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => sqrt (h i : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hh)
  have hinv := ht.inv_tendsto_atTop
  change Tendsto (fun i : ℕ => (sqrt (h i : ℝ))⁻¹) atTop (𝓝 0) at hinv
  simpa only [Real.sqrt_div_self] using hinv

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem shiftedLambdaDivCenterTendsto {h : ℕ → ℕ} (hh : Tendsto h atTop atTop)
    (t : ℝ) :
    Tendsto (fun i => shiftedLambda (h i) t / (h i : ℝ)) atTop (𝓝 1) := by
  have hz := (sqrtDivCenterTendsto hh).const_mul t
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add hz
  simp only [mul_zero, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [hh.eventually_ge_atTop 1] with i hi
  have hne : (h i : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hi))
  change 1 + t * (sqrt (h i : ℝ) / (h i : ℝ)) =
    ((h i : ℝ) + t * sqrt (h i : ℝ)) / (h i : ℝ)
  field_simp [hne] <;> ring

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem shiftedLambdaTendsto {h : ℕ → ℕ} (hh : Tendsto h atTop atTop) (t : ℝ) :
    Tendsto (fun i => shiftedLambda (h i) t) atTop atTop := by
  have hr := (shiftedLambdaDivCenterTendsto hh t).eventually
    (le_mem_nhds (by norm_num : (1/2 : ℝ) < 1))
  have hhalf : Tendsto (fun i => (h i : ℝ) / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hh).atTop_div_const (by norm_num : (0 : ℝ) < 2)
  apply tendsto_atTop_mono' atTop _ hhalf
  filter_upwards [hr,hh.eventually_ge_atTop 1] with i hi hpos
  have hposR : (0 : ℝ) < h i := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hpos)
  have hmul := (le_div_iff₀ hposR).mp hi
  linarith

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem shiftedScaleTendsto {h : ℕ → ℕ} (hh : Tendsto h atTop atTop) (t : ℝ) :
    Tendsto (fun i => shiftedScale (h i) t) atTop atTop :=
  Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp (shiftedLambdaTendsto hh t))

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem shiftedMuDivCenterTendsto {h : ℕ → ℕ} (hh : Tendsto h atTop atTop) (t : ℝ) :
    Tendsto (fun i => Window.mu (shiftedScale (h i) t) / (h i : ℝ)) atTop (𝓝 1) := by
  have hmu := Window.muDivLambdaTendsto.comp (shiftedScaleTendsto hh t)
  have hprod := hmu.mul (shiftedLambdaDivCenterTendsto hh t)
  simp only [one_mul] at hprod
  apply hprod.congr'
  filter_upwards [(shiftedLambdaTendsto hh t).eventually_gt_atTop 0,
    hh.eventually_ge_atTop 1] with i hlam hi
  have hh0 : (h i : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hi))
  change Window.mu (shiftedScale (h i) t) / LambertDigits.Arithmetic.Model.PaperParameter.lambda (shiftedScale (h i) t) *
    (shiftedLambda (h i) t / (h i : ℝ)) = Window.mu (shiftedScale (h i) t) / (h i : ℝ)
  rw [shiftedScaleLambda]
  field_simp [hlam.ne',hh0] <;> ring

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem shiftedNuSquaredDivCenterTendsto {h : ℕ → ℕ} (hh : Tendsto h atTop atTop) (t : ℝ) :
    Tendsto (fun i => LambertDigits.Arithmetic.Model.PaperParameter.nu (shiftedScale (h i) t) ^ 2 / (h i : ℝ))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => log x ^ 2 / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_two, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have hprod := (hlog.comp (shiftedLambdaTendsto hh t)).mul
    (shiftedLambdaDivCenterTendsto hh t)
  simp only [zero_mul] at hprod
  apply hprod.congr'
  filter_upwards [(shiftedLambdaTendsto hh t).eventually_gt_atTop 0,
    hh.eventually_ge_atTop 1] with i hlam hi
  have hh0 : (h i : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hi))
  change log (shiftedLambda (h i) t) ^ 2 / shiftedLambda (h i) t *
    (shiftedLambda (h i) t / (h i : ℝ)) = LambertDigits.Arithmetic.Model.PaperParameter.nu (shiftedScale (h i) t) ^ 2 / (h i : ℝ)
  rw [shiftedScaleNu]
  field_simp [hlam.ne',hh0] <;> ring

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem shiftedNuDivRootTendsto {h : ℕ → ℕ} (hh : Tendsto h atTop atTop) (t : ℝ) :
    Tendsto (fun i => LambertDigits.Arithmetic.Model.PaperParameter.nu (shiftedScale (h i) t) / sqrt (h i : ℝ))
      atTop (𝓝 0) := by
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp (shiftedNuSquaredDivCenterTendsto hh t)
  simp only [Real.sqrt_zero] at hs
  apply hs.congr'
  filter_upwards [(shiftedLambdaTendsto hh t).eventually_ge_atTop 1] with i hlam
  have hnu : 0 ≤ LambertDigits.Arithmetic.Model.PaperParameter.nu (shiftedScale (h i) t) := by
    rw [shiftedScaleNu]
    exact Real.log_nonneg hlam
  change sqrt (LambertDigits.Arithmetic.Model.PaperParameter.nu (shiftedScale (h i) t) ^ 2 / (h i : ℝ)) =
    LambertDigits.Arithmetic.Model.PaperParameter.nu (shiftedScale (h i) t) / sqrt (h i : ℝ)
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hnu]

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem shiftedMuCenterErrorTendsto {h : ℕ → ℕ}
    (hh : Tendsto h atTop atTop) (t : ℝ) :
    Tendsto (fun i => (Window.mu (shiftedScale (h i) t) - shiftedLambda (h i) t) /
      sqrt (h i : ℝ)) atTop (𝓝 0) := by
  have h20 : Tendsto (fun i => 20 *
      (LambertDigits.Arithmetic.Model.PaperParameter.nu (shiftedScale (h i) t) / sqrt (h i : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (shiftedNuDivRootTendsto hh t).const_mul 20
  have hbound : ∀ᶠ i : ℕ in atTop,
      |(Window.mu (shiftedScale (h i) t) - shiftedLambda (h i) t) / sqrt (h i : ℝ)| ≤
        20 * (LambertDigits.Arithmetic.Model.PaperParameter.nu (shiftedScale (h i) t) / sqrt (h i : ℝ)) := by
    filter_upwards [(shiftedScaleTendsto hh t).eventually Window.muDeviationEventually] with i hi
    rw [shiftedScaleLambda] at hi
    have hneg : Window.mu (shiftedScale (h i) t) - shiftedLambda (h i) t ≤ 0 := by linarith [hi.1]
    rw [abs_div, abs_of_nonpos hneg, abs_of_nonneg (sqrt_nonneg _)]
    have hd := div_le_div_of_nonneg_right hi.2.1 (sqrt_nonneg (h i : ℝ))
    simpa only [neg_sub, mul_div_assoc] using hd
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq, sub_zero] using squeeze_zero'
    (Filter.Eventually.of_forall fun i => abs_nonneg
      ((Window.mu (shiftedScale (h i) t) - shiftedLambda (h i) t) / sqrt (h i : ℝ)))
    hbound h20

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.shiftedScaleLambda
#print axioms LambertDigits.Profiles.Adaptive.shiftedScaleNu
#print axioms LambertDigits.Profiles.Adaptive.sqrtDivCenterTendsto
#print axioms LambertDigits.Profiles.Adaptive.shiftedLambdaDivCenterTendsto
#print axioms LambertDigits.Profiles.Adaptive.shiftedLambdaTendsto
#print axioms LambertDigits.Profiles.Adaptive.shiftedScaleTendsto
#print axioms LambertDigits.Profiles.Adaptive.shiftedMuDivCenterTendsto
#print axioms LambertDigits.Profiles.Adaptive.shiftedNuSquaredDivCenterTendsto
#print axioms LambertDigits.Profiles.Adaptive.shiftedNuDivRootTendsto
#print axioms LambertDigits.Profiles.Adaptive.shiftedMuCenterErrorTendsto
