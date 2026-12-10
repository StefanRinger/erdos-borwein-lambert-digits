import LambertDigits.Foundations.Analytic.RealActiveReadWindow
import LambertDigits.Normality.Divergence.ActiveScaleComparison
import LambertDigits.Arithmetic.Model.ModulusBounds
import LambertDigits.Arithmetic.Model.ParameterBounds

/-! literal real-source the corresponding statement scale absorption. The source N and
output Y remain real; only the internal finite the corresponding statement cut uses floor N.
-/
noncomputable section
open Filter Real LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:tail (Lemma F.5), the literal ceiling padding pays the
full exponential threshold for every positive fractional exponent. -/
theorem realTailPaddingLower {B : ℕ} (hB : 2 ≤ B) {η : ℝ} (hη : 0 < η) (lam : ℝ) :
    exp (4 * lam) ≤ ((B : ℝ) ^ ⌈4 * lam / (η * log (B : ℝ))⌉₊) ^ η := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hB0 : (0 : ℝ) < B := lt_trans zero_lt_one hB1
  have hden : 0 < η * log (B : ℝ) := mul_pos hη (log_pos hB1)
  have hc : 4 * lam / (η * log (B : ℝ)) ≤
      (⌈4 * lam / (η * log (B : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
  have hm := (div_le_iff₀ hden).mp hc
  rw [rpow_def_of_pos (pow_pos hB0 _), log_pow]
  apply exp_le_exp.mpr
  nlinarith

/-- Paper: lem:tail (Lemma F.5), polynomial and logarithmic costs
are absorbed uniformly along every diverging real scale. -/
theorem realTailPolynomialAbsorption (scale : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop) (A : ℝ) :
    Tendsto (fun Y : ℝ => A * (scale Y ^ (3 : ℕ) * exp (-2 * scale Y)) +
      scale Y ^ (2 : ℕ) * exp (-4 * scale Y)) atTop (𝓝 0) := by
  have hfirst : Tendsto (fun Y : ℝ => scale Y ^ (3 : ℕ) * exp (-2 * scale Y))
      atTop (𝓝 0) := by
    simpa only [rpow_ofNat, Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 2 (by norm_num)).comp hscale
  have hsecond : Tendsto (fun Y : ℝ => scale Y ^ (2 : ℕ) * exp (-4 * scale Y))
      atTop (𝓝 0) := by
    simpa only [rpow_ofNat, Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 4 (by norm_num)).comp hscale
  simpa only [mul_zero, add_zero] using (hfirst.const_mul A).add hsecond

/-- Paper: lem:tail (Lemma F.5), the explicit 1/nu bound for a
true real sample size and the literal ceiling H; no rounding of N occurs. -/
theorem realTailScaleRate {B : ℕ} (hB : 2 ≤ B) {η : ℝ} (hη : 0 < η)
    (scale sample : ℝ → ℝ) (D : ℝ → ℕ) (M error : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop) (hsample : Tendsto sample atTop atTop)
    (hD : ∀ᶠ Y : ℝ in atTop, (D Y : ℝ) ≤ scale Y)
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hM : ∀ᶠ Y : ℝ in atTop, M Y ≤ K * exp (2 * scale Y))
    (herror : Tendsto error atTop (𝓝 0)) :
    ∀ᶠ Y : ℝ in atTop,
      (C * (D Y : ℝ) ^ 2 * M Y + (D Y : ℝ) * error (sample Y)) /
        (((B : ℝ) ^ ⌈4 * scale Y / (η * log (B : ℝ))⌉₊) ^ η) ≤
        1 / log (scale Y) := by
  have hsmall := (realTailPolynomialAbsorption scale hscale (C * K)).eventually_le_const
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hD, hM, hscale.eventually_gt_atTop 1,
    (herror.comp hsample).eventually_le_const (by norm_num : (0 : ℝ) < 1), hsmall]
    with Y hDy hMy hs he hy
  have hs0 : 0 ≤ scale Y := by linarith
  have hν : 0 < log (scale Y) := log_pos hs
  have hνs : log (scale Y) ≤ scale Y := log_le_self hs0
  let U : ℝ := (C * K) * scale Y ^ 2 * exp (2 * scale Y) + scale Y
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hnum : C * (D Y : ℝ) ^ 2 * M Y + (D Y : ℝ) * error (sample Y) ≤ U := by
    apply add_le_add
    · calc
        _ ≤ C * (D Y : ℝ) ^ 2 * (K * exp (2 * scale Y)) :=
          mul_le_mul_of_nonneg_left hMy (by positivity)
        _ ≤ C * scale Y ^ 2 * (K * exp (2 * scale Y)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hDy 2) hC)
            (by positivity)
        _ = _ := by ring
    · calc
        _ ≤ (D Y : ℝ) * 1 := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
        _ ≤ scale Y := by simpa using hDy
  have hid : (U / exp (4 * scale Y)) * scale Y =
      (C * K) * (scale Y ^ (3 : ℕ) * exp (-2 * scale Y)) +
        scale Y ^ (2 : ℕ) * exp (-4 * scale Y) := by
    have heq : exp (2 * scale Y) * exp (-4 * scale Y) = exp (-2 * scale Y) := by
      rw [← exp_add]
      congr 1
      ring
    rw [div_eq_mul_inv, ← exp_neg]
    dsimp [U]
    calc
      _ = (C * K) * scale Y ^ 3 *
          (exp (2 * scale Y) * exp (-4 * scale Y)) +
          scale Y ^ 2 * exp (-4 * scale Y) := by ring
      _ = _ := by rw [heq]; ring
  have hv : U / exp (4 * scale Y) ≤ 1 / log (scale Y) := by
    apply (le_div_iff₀ hν).mpr
    calc
      _ ≤ (U / exp (4 * scale Y)) * scale Y :=
        mul_le_mul_of_nonneg_left hνs (div_nonneg hU (exp_pos _).le)
      _ ≤ 1 := by rw [hid]; exact hy
  have hden := realTailPaddingLower hB hη (scale Y)
  exact (div_le_div_of_nonneg_right hnum (le_trans (exp_pos _).le hden)).trans
    ((div_le_div_of_nonneg_left hU (exp_pos _) hden).trans hv)

/-- Paper: lem:tail (Lemma F.5), the true active source exponential
mean is dominated at the original output scale. -/
theorem realActiveTailScaleRate {a B : ℕ} (data : MStarDataDiv a) (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) {C : ℝ} (hC : 0 ≤ C)
    (error : ℝ → ℝ) (herror : Tendsto error atTop (𝓝 0)) :
    ∀ᶠ Y : ℝ in atTop,
      (C * (data.activeDilation Y : ℝ) ^ 2 *
        exp (activeMass data.P₀ (4 * data.activeSampleSize Y) / 2) +
        (data.activeDilation Y : ℝ) * error (data.activeSampleSize Y)) /
        (((B : ℝ) ^ ⌈4 * data.activeScale Y / (η * log (B : ℝ))⌉₊) ^ η) ≤
        1 / data.activeNu Y := by
  have hM : ∀ᶠ Y : ℝ in atTop,
      exp (activeMass data.P₀ (4 * data.activeSampleSize Y) / 2) ≤
        exp ((log 2 + 1) / 2) * exp (2 * data.activeScale Y) := by
    filter_upwards [data.eventually_exp_activeScale_dilated_le 4 (by norm_num)]
      with Y hY
    exact hY.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith [data.activeScale_pos Y])) (exp_pos _).le)
  have h := realTailScaleRate hB hη data.activeScale data.activeSampleSize data.activeDilation
    (fun Y => exp (activeMass data.P₀ (4 * data.activeSampleSize Y) / 2)) error
    data.activeScale_tendsto data.activeSampleSize_tendsto data.eventually_activeDilation_le_scale
    (exp_pos _).le hC hM herror
  simpa only [data.activeNu_eq] using h

open LambertDigits.Arithmetic.Model.PaperParameter in
/-- Paper: lem:tail (Lemma F.5), the full additive moment majorant
on 4N costs at most a fixed multiple of exp(2 lambda), through real Y. -/
theorem realAdditiveTailMomentGrowth :
    ∀ᶠ Y : ℝ in atTop,
      log (8 * LambertDigits.Arithmetic.Model.PaperParameter.N Y) ^ (2 : ℕ) ≤
        (log 8 + 2) ^ (2 : ℕ) * exp (2 * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y) := by
  filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.eventually_log_log_N_bounds,
    LambertDigits.Arithmetic.Model.PaperParameter.N_tendsto.eventually_gt_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop 0]
    with Y hb hN hs
  have hlogN : log (N Y) ≤ 2 * exp (lambda Y) := by
    have h := exp_le_exp.mpr hb.2
    rw [exp_log (log_pos hN), exp_add, exp_log (by norm_num : (0 : ℝ) < 2)] at h
    simpa only [mul_comm] using h
  have he : 1 ≤ exp (lambda Y) := one_le_exp_iff.mpr hs
  have hl8 : 0 ≤ log (8 : ℝ) := log_nonneg (by norm_num)
  have hl : log (8 * N Y) ≤ (log 8 + 2) * exp (lambda Y) := by
    rw [log_mul (by norm_num : (8 : ℝ) ≠ 0) (by linarith : N Y ≠ 0)]
    nlinarith [mul_le_mul_of_nonneg_left he hl8]
  have hl0 : 0 ≤ log (8 * N Y) := log_nonneg (by nlinarith)
  have hh := pow_le_pow_left₀ hl0 hl 2
  have heq : exp (2 * lambda Y) = exp (lambda Y) ^ (2 : ℕ) := by
    rw [two_mul, exp_add, pow_two]
  simpa only [mul_pow, heq] using hh

/-- Paper: lem:tail (Lemma F.5), literal real additive scales and
eta=1 yield the required explicit 1/nu exceptional probability. -/
theorem realAdditiveTailScaleRate {B : ℕ} (hB : 2 ≤ B) {C : ℝ} (hC : 0 ≤ C)
    (error : ℝ → ℝ) (herror : Tendsto error atTop (𝓝 0)) :
    ∀ᶠ Y : ℝ in atTop,
      (C * (LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) ^ 2 *
        log (8 * LambertDigits.Arithmetic.Model.PaperParameter.N Y) ^ 2 +
        (LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) * error (LambertDigits.Arithmetic.Model.PaperParameter.N Y)) /
        (B : ℝ) ^ ⌈4 * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y / log (B : ℝ)⌉₊ ≤
        1 / LambertDigits.Arithmetic.Model.PaperParameter.nu Y := by
  have hD : ∀ᶠ Y : ℝ in atTop,
      (LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) ≤ LambertDigits.Arithmetic.Model.PaperParameter.lambda Y := by
    filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_gt_atTop 0,
      LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 16] with Y hs hν
    have h := LambertDigits.Arithmetic.Model.PaperParameter.D_le_quarter_lambda hs hν
    linarith
  have h := realTailScaleRate hB (by norm_num : (0 : ℝ) < 1)
    LambertDigits.Arithmetic.Model.PaperParameter.lambda LambertDigits.Arithmetic.Model.PaperParameter.N LambertDigits.Arithmetic.Model.PaperParameter.D
    (fun Y => log (8 * LambertDigits.Arithmetic.Model.PaperParameter.N Y) ^ (2 : ℕ)) error
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto LambertDigits.Arithmetic.Model.PaperParameter.N_tendsto hD
    (sq_nonneg (log 8 + 2)) hC realAdditiveTailMomentGrowth herror
  simpa only [one_mul, rpow_one, LambertDigits.Arithmetic.Model.PaperParameter.nu] using h

/-- Paper: lem:tail (Lemma F.5), the literal floor/ceiling cut is
admissible for the internal the corresponding statement integer range, while N remains real.
-/
theorem realTailTruncationAdmissible {B : ℕ} (hB : 2 ≤ B) {η : ℝ} (hη : 0 < η)
    (scale sample : ℝ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hsample : Tendsto sample atTop atTop)
    (hlog : ∀ᶠ Y : ℝ in atTop, scale Y ≤ 2 * log (sample Y)) :
    ∀ᶠ Y : ℝ in atTop,
      2 * (⌊scale Y ^ (2 : ℕ)⌋₊ + ⌈4 * scale Y / (η * log (B : ℝ))⌉₊) ≤
        ⌊sample Y⌋₊ + 1 := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  let Cpad : ℝ := 4 / (η * log (B : ℝ))
  have hCpad : 0 ≤ Cpad := by
    exact div_nonneg (by norm_num) (mul_nonneg hη.le (log_pos hB1).le)
  have hJ := RealCoverage.readLengthLeTwoScaleSquareEventually scale hscale hCpad
  have hbase : Tendsto (fun Y : ℝ => log (sample Y) ^ (2 : ℕ) / sample Y)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, rpow_ofNat, rpow_one] using
      (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp hsample
  have hscaled : Tendsto (fun Y : ℝ => 16 * (log (sample Y) ^ (2 : ℕ) / sample Y))
      atTop (𝓝 0) := by simpa only [mul_zero] using hbase.const_mul 16
  have hsmall := hscaled.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hJ, hlog, hscale.eventually_ge_atTop 0,
    hsample.eventually_gt_atTop 0, hsmall] with Y hJ hlog hs hN hsmall
  have hcost : 16 * log (sample Y) ^ (2 : ℕ) ≤ sample Y := by
    apply (div_le_one hN).mp
    simpa only [mul_div_assoc] using hsmall
  have hp := pow_le_pow_left₀ hs hlog 2
  have hcut : ((2 * RealCoverage.readLength scale Cpad Y : ℕ) : ℝ) ≤ sample Y := by
    push_cast
    nlinarith
  have hnat : 2 * RealCoverage.readLength scale Cpad Y ≤ ⌊sample Y⌋₊ :=
    (Nat.le_floor_iff hN.le).mpr hcut
  have heq : RealCoverage.readLength scale Cpad Y =
      ⌊scale Y ^ (2 : ℕ)⌋₊ + ⌈4 * scale Y / (η * log (B : ℝ))⌉₊ := by
    unfold RealCoverage.readLength RealCoverage.wordLength Cpad
    congr 2
    ring
  rw [heq] at hnat
  omega

/-- Paper: lem:tail (Lemma F.5), all literal active floor/ceiling
cuts are eventually admitted by the unchanged real source. -/
theorem realActiveTailTruncationAdmissible {a B : ℕ} (data : MStarDataDiv a)
    (hB : 2 ≤ B) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      2 * (⌊data.activeScale Y ^ (2 : ℕ)⌋₊ +
        ⌈4 * data.activeScale Y / (η * log (B : ℝ))⌉₊) ≤
        ⌊data.activeSampleSize Y⌋₊ + 1 :=
  realTailTruncationAdmissible hB hη data.activeScale data.activeSampleSize
    data.activeScale_tendsto data.activeSampleSize_tendsto
    (RealCoverage.activeScaleLeTwoLogSampleEventually data)

/-- Paper: lem:tail (Lemma F.5), the literal additive eta=1 cut
is admissible for every sufficiently large real output scale. -/
theorem realAdditiveTailTruncationAdmissible {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop,
      2 * (LambertDigits.Arithmetic.Model.PaperParameter.ell Y +
        ⌈4 * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y / log (B : ℝ)⌉₊) ≤
        ⌊LambertDigits.Arithmetic.Model.PaperParameter.N Y⌋₊ + 1 := by
  have hlog : ∀ᶠ Y : ℝ in atTop,
      LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ≤ 2 * log (LambertDigits.Arithmetic.Model.PaperParameter.N Y) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
    have hN := LambertDigits.Arithmetic.Model.PaperParameter.Y_le_N (by linarith : 0 ≤ Y)
    have hlog := log_le_log (by linarith : 0 < Y) hN
    have hll := log_le_self (log_pos hY).le
    have hp : 0 < log Y := log_pos hY
    change log (log Y) ≤ _
    linarith
  have h := realTailTruncationAdmissible hB (by norm_num : (0 : ℝ) < 1)
    LambertDigits.Arithmetic.Model.PaperParameter.lambda LambertDigits.Arithmetic.Model.PaperParameter.N
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto LambertDigits.Arithmetic.Model.PaperParameter.N_tendsto hlog
  simpa only [one_mul, LambertDigits.Arithmetic.Model.PaperParameter.ell] using h

end LambertDigits.Foundations.Analytic
