import LambertDigits.Profiles.Adaptive.AdaptiveParameters
import LambertDigits.Arithmetic.Model.ParameterBounds

/-! # The prime window after the adaptive dilation has been chosen

The prime-window calculations use the adaptive scale parameters
and the profile class of width c times sqrt(v).
-/

noncomputable section
open Filter Real Finset
open scoped Topology Classical BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto nu_tendsto)

/-- Paper: prop:positive (Proposition F.32), the actual adaptive prime window.
-/
def primeUpper (s : ℕ → ℝ) (Y : ℝ) : ℝ := exp (log (sampleScale s Y) / lambda Y ^ 4)
/-- Paper: prop:positive (Proposition F.32), the actual adaptive prime window.
-/
def primeWindow (s : ℕ → ℝ) (Y : ℝ) : Finset ℕ :=
  (⌊primeUpper s Y⌋₊).primesLE.filter (fun p : ℕ => lambda Y ^ 12 < (p : ℝ))
/-- Paper: prop:positive (Proposition F.32), the actual adaptive prime window.
-/
def poissonMean (s : ℕ → ℝ) (Y : ℝ) : ℝ := ∑ p ∈ primeWindow s Y, (p : ℝ)⁻¹

/-- Paper: prop:positive (Proposition F.32), the actual adaptive prime window.
-/
theorem sampleScalePos (s : ℕ → ℝ) {Y : ℝ} (hY : 0 < Y) : 0 < sampleScale s Y :=
  mul_pos (by exact_mod_cast dilationPos s Y) hY

/-- Paper: prop:positive (Proposition F.32), the actual adaptive prime window.
-/
theorem scaleLeSample (s : ℕ → ℝ) {Y : ℝ} (hY : 0 ≤ Y) : Y ≤ sampleScale s Y := by
  have hD : (1 : ℝ) ≤ dilation s Y := by exact_mod_cast (Nat.succ_le_of_lt (dilationPos s Y))
  simpa only [one_mul, sampleScale] using mul_le_mul_of_nonneg_right hD hY

/-- Paper: prop:positive (Proposition F.32), the actual adaptive prime window.
-/
theorem primeUpperEqRpow (s : ℕ → ℝ) {Y : ℝ} (hY : 0 < Y) :
    primeUpper s Y = (sampleScale s Y) ^ ((lambda Y ^ 4)⁻¹) := by
  rw [Real.rpow_def_of_pos (sampleScalePos s hY)]
  simp only [primeUpper, div_eq_mul_inv]

/-- Paper: prop:positive (Proposition F.32), the actual adaptive prime window.
-/
theorem poissonMeanEqPrimeWindow (s : ℕ → ℝ) (Y : ℝ) :
    poissonMean s Y = LambertDigits.Arithmetic.Model.primeWindow (lambda Y ^ 12) (primeUpper s Y) := by
  simp only [poissonMean, primeWindow, LambertDigits.Arithmetic.Model.primeWindow, one_div]

/-- Paper: prop:positive (Proposition F.32), the actual adaptive prime window.
-/
theorem poissonMeanNonneg (s : ℕ → ℝ) (Y : ℝ) : 0 ≤ poissonMean s Y :=
  sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))

/-- Paper: prop:positive (Proposition F.32), the actual adaptive prime window.
-/
theorem primeExponentTendsto (s : ℕ → ℝ) :
    Tendsto (fun Y => log (sampleScale s Y) / lambda Y ^ 4) atTop atTop := by
  have hlow := (Real.tendsto_exp_div_pow_atTop 4).comp lambda_tendsto
  apply tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
  have he : exp (lambda Y) = log Y := Real.exp_log (Real.log_pos hY)
  simp only [Function.comp_apply]
  rw [he]
  exact div_le_div_of_nonneg_right
    (log_le_log (by linarith) (scaleLeSample s (by linarith))) (by positivity)

/-- Paper: prop:positive (Proposition F.32), the actual adaptive prime window.
-/
theorem primeUpperTendsto (s : ℕ → ℝ) : Tendsto (primeUpper s) atTop atTop :=
  Real.tendsto_exp_atTop.comp (primeExponentTendsto s)

/-- Paper: prop:positive (Proposition F.32), the actual adaptive prime window.
-/
theorem primeUpperAboveLower (s : ℕ → ℝ) :
    ∀ᶠ Y : ℝ in atTop, lambda Y ^ 12 ≤ primeUpper s Y := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℝ),
    ((Real.tendsto_exp_div_pow_atTop 16).comp lambda_tendsto).eventually_ge_atTop 1]
    with Y hlam hY he
  have hlam0 : 0 < lambda Y := by linarith
  have he16 : lambda Y ^ 16 ≤ exp (lambda Y) := by
    have h := (le_div_iff₀ (pow_pos hlam0 16)).mp he
    simpa only [one_mul] using h
  have he4 : lambda Y ^ 12 ≤ exp (lambda Y) / lambda Y ^ 4 := by
    apply (le_div_iff₀ (pow_pos hlam0 4)).mpr
    calc
      lambda Y ^ 12 * lambda Y ^ 4 = lambda Y ^ 16 := by ring
      _ ≤ exp (lambda Y) := he16
  have hlog : exp (lambda Y) / lambda Y ^ 4 ≤ log (sampleScale s Y) / lambda Y ^ 4 := by
    rw [show exp (lambda Y) = log Y from Real.exp_log (Real.log_pos hY)]
    exact div_le_div_of_nonneg_right
      (log_le_log (by linarith) (scaleLeSample s (by linarith))) (by positivity)
  have hexp : log (sampleScale s Y) / lambda Y ^ 4 ≤ primeUpper s Y := by
    have h := Real.add_one_le_exp (log (sampleScale s Y) / lambda Y ^ 4)
    unfold primeUpper
    linarith
  exact he4.trans (hlog.trans hexp)

/-- Paper: prop:positive (Proposition F.32), the actual adaptive prime window.
-/
theorem logLogPrimeUpper {s : ℕ → ℝ} {Y : ℝ}
    (hN : 1 < sampleScale s Y) (hlam : 0 < lambda Y) :
    log (log (primeUpper s Y)) = log (log (sampleScale s Y)) - 4 * nu Y := by
  rw [primeUpper, log_exp, log_div (log_pos hN).ne' (pow_ne_zero 4 hlam.ne'), log_pow]
  simp only [Nat.cast_ofNat, nu, LambertDigits.Arithmetic.Model.PaperParameter.nu]

/-- Paper: prop:positive (Proposition F.32), the actual adaptive prime window.
-/
theorem logLogSampleBounds {ψ : ℕ → ℤ} {Nψ : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ Nψ c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, lambda Y ≤ log (log (sampleScale s Y)) ∧
      log (log (sampleScale s Y)) ≤ lambda Y + log 2 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), dilationLeFrameBound hK hs,
    LambertDigits.Arithmetic.Model.PaperParameter.eventually_D_le_Y] with Y hY hD hold
  have hY0 : 0 < Y := by linarith
  have hNY := scaleLeSample s hY0.le
  have hNup : sampleScale s Y ≤ Y ^ 2 := by
    have hcast : (dilation s Y : ℝ) ≤ (LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) := by
      exact_mod_cast hD
    have hd : (dilation s Y : ℝ) ≤ Y := hcast.trans hold
    change (dilation s Y : ℝ) * Y ≤ Y ^ 2
    nlinarith
  have hloglo : log Y ≤ log (sampleScale s Y) := log_le_log hY0 hNY
  have hlogup : log (sampleScale s Y) ≤ 2 * log Y := by
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (sampleScalePos s hY0) hNup
  refine ⟨log_le_log (log_pos hY) hloglo, ?_⟩
  have h := log_le_log (log_pos (hY.trans_le hNY)) hlogup
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (log_pos hY).ne'] at h
  simpa only [lambda, LambertDigits.Arithmetic.Model.PaperParameter.lambda, add_comm] using h

/-- Paper: prop:positive (Proposition F.32), the actual adaptive prime window.
-/
theorem poissonMeanDeviation {ψ : ℕ → ℤ} {Nψ : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ Nψ c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, |poissonMean s Y - lambda Y| ≤ 20 * nu Y := by
  obtain ⟨X₀, _hX₀, hX⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 (by norm_num)
  have hbottom : Tendsto (fun Y => lambda Y ^ 12) atTop atTop :=
    (tendsto_pow_atTop (by decide : (12 : ℕ) ≠ 0)).comp lambda_tendsto
  filter_upwards [hbottom.eventually_ge_atTop X₀, primeUpperAboveLower s,
    logLogSampleBounds hK hs, lambda_tendsto.eventually_gt_atTop 0,
    nu_tendsto.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℝ)]
    with Y hbot horder hN hlam hν hY
  have hm := hX (lambda Y ^ 12) (primeUpper s Y) hbot horder
  rw [← poissonMeanEqPrimeWindow, logLogPrimeUpper (hY.trans_le (scaleLeSample s (by linarith))) hlam] at hm
  have hbottomLog : log (log (lambda Y ^ 12)) = log (12 * nu Y) := by
    rw [log_pow]
    rfl
  rw [hbottomLog] at hm
  have hbotlo : 0 ≤ log (12 * nu Y) := log_nonneg (by linarith)
  have hbethi : log (12 * nu Y) ≤ 12 * nu Y := log_le_self (by linarith)
  have hlog2 : log 2 ≤ 1 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hh := abs_le.mp hm
  apply abs_le.mpr
  constructor <;> linarith [hN.1, hN.2]

/-- Paper: prop:positive (Proposition F.32), the actual adaptive prime window.
-/
theorem poissonMeanDivLambdaTendsto {ψ : ℕ → ℤ} {Nψ : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ Nψ c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => poissonMean s Y / lambda Y) atTop (𝓝 1) := by
  have hb : Tendsto (fun Y => 20 * (nu Y / lambda Y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using LambertDigits.Arithmetic.Model.PaperParameter.nu_div_lambda_tendsto.const_mul 20
  have hd : ∀ᶠ Y : ℝ in atTop,
      |poissonMean s Y / lambda Y - 1| ≤ 20 * (nu Y / lambda Y) := by
    filter_upwards [poissonMeanDeviation hK hs, lambda_tendsto.eventually_gt_atTop 0]
      with Y hY hlam
    have he : poissonMean s Y / lambda Y - 1 = (poissonMean s Y - lambda Y) / lambda Y := by field_simp
    rw [he, abs_div, abs_of_pos hlam]
    calc
      |poissonMean s Y - lambda Y| / lambda Y ≤ (20 * nu Y) / lambda Y :=
        div_le_div_of_nonneg_right hY hlam.le
      _ = 20 * (nu Y / lambda Y) := by ring
  have h := squeeze_zero' (Eventually.of_forall fun Y => abs_nonneg
    (poissonMean s Y / lambda Y - 1)) hd hb
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using h

/-- Paper: prop:positive (Proposition F.32), the actual adaptive prime window.
-/
theorem poissonMeanLeLambda {ψ : ℕ → ℤ} {Nψ : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ Nψ c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, poissonMean s Y ≤ lambda Y := by
  obtain ⟨X₀, _hX₀, hX⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 (by norm_num)
  have hbottom : Tendsto (fun Y => lambda Y ^ 12) atTop atTop :=
    (tendsto_pow_atTop (by decide : (12 : ℕ) ≠ 0)).comp lambda_tendsto
  filter_upwards [hbottom.eventually_ge_atTop X₀, primeUpperAboveLower s,
    logLogSampleBounds hK hs, lambda_tendsto.eventually_gt_atTop 0,
    nu_tendsto.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℝ)]
    with Y hbot horder hN hlam hν hY
  have hm := hX (lambda Y ^ 12) (primeUpper s Y) hbot horder
  rw [← poissonMeanEqPrimeWindow, logLogPrimeUpper (hY.trans_le (scaleLeSample s (by linarith))) hlam] at hm
  have hbottomLog : log (log (lambda Y ^ 12)) = log (12 * nu Y) := by
    rw [log_pow]
    rfl
  rw [hbottomLog] at hm
  have hbotlo : 0 ≤ log (12 * nu Y) := log_nonneg (by linarith)
  have hlog2 : log 2 ≤ 1 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  linarith [(abs_le.mp hm).2, hN.2]

/-- Paper: prop:positive (Proposition F.32), the actual adaptive prime window.
-/
theorem poissonMeanTendsto {ψ : ℕ → ℤ} {Nψ : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ Nψ c Γ s) (hs : SpreadDiverges s) :
    Tendsto (poissonMean s) atTop atTop := by
  have hh : ∀ᶠ Y : ℝ in atTop, (1 / 2 : ℝ) ≤ poissonMean s Y / lambda Y :=
    (poissonMeanDivLambdaTendsto hK hs).eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  apply tendsto_atTop_mono' atTop ?_
    (Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) lambda_tendsto)
  filter_upwards [hh, lambda_tendsto.eventually_gt_atTop 0] with Y h hlam
  have hmul := (le_div_iff₀ hlam).mp h
  linarith

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.primeUpperEqRpow
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.poissonMeanDeviation
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.poissonMeanDivLambdaTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.poissonMeanLeLambda
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.poissonMeanTendsto
