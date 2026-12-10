import LambertDigits.Profiles.Adaptive.WindowSource
import LambertDigits.Arithmetic.Model.Mertens

/-! # The Poisson mean in the literal square-root window construction -/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Profiles.Adaptive.Window
open LambertDigits.Foundations.Entropy
open LambertDigits.Arithmetic.Model.PaperParameter (lambda nu)

def upper (Y : ℝ) : ℝ := exp (log Y / lambda Y ^ 4)
def mu (Y : ℝ) : ℝ := ∑ p ∈ primeWindow Y, (p : ℝ)⁻¹

/-- Paper: lem:window (Lemma F.31), the Poisson mean of the literal window.
-/
theorem upperEqRpow {Y : ℝ} (hY : 0 < Y) :
    upper Y = Y ^ ((lambda Y ^ 4)⁻¹) := by
  rw [Real.rpow_def_of_pos hY]
  simp only [upper, div_eq_mul_inv]

/-- Paper: lem:window (Lemma F.31), the Poisson mean of the literal window.
-/
theorem muNonneg (Y : ℝ) : 0 ≤ mu Y :=
  sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))

/-- Paper: lem:window (Lemma F.31), the Poisson mean of the literal window.
-/
theorem muEqPrimeWindow {Y : ℝ} (hY : 0 < Y) :
    mu Y = LambertDigits.Arithmetic.Model.primeWindow (lambda Y ^ 12) (upper Y) := by
  rw [upperEqRpow hY]
  simp only [mu, primeWindow, LambertDigits.Arithmetic.Model.primeWindow, one_div]

/-- Paper: lem:window (Lemma F.31), the Poisson mean of the literal window.
-/
theorem upperAboveLowerEventually :
    ∀ᶠ Y : ℝ in atTop, lambda Y ^ 12 ≤ upper Y := by
  filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ),
    ((Real.tendsto_exp_div_pow_atTop 16).comp LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto).eventually_ge_atTop 1]
    with Y hlam hY hlarge
  have hlam0 : 0 < lambda Y := by linarith
  have h16 : lambda Y ^ 16 ≤ exp (lambda Y) := by
    have h := (le_div_iff₀ (pow_pos hlam0 16)).mp hlarge
    simpa only [one_mul] using h
  have hpower0 : lambda Y ^ 12 ≤ exp (lambda Y) / lambda Y ^ 4 := by
    apply (le_div_iff₀ (pow_pos hlam0 4)).mpr
    calc
      lambda Y ^ 12 * lambda Y ^ 4 = lambda Y ^ 16 := by ring
      _ ≤ exp (lambda Y) := h16
  have heq : exp (lambda Y) = log Y := Real.exp_log (Real.log_pos hY)
  have hpower : lambda Y ^ 12 ≤ log Y / lambda Y ^ 4 := by
    simpa only [heq] using hpower0
  have he := Real.add_one_le_exp (log Y / lambda Y ^ 4)
  dsimp only [upper]
  linarith

/-- Paper: lem:window (Lemma F.31), the Poisson mean of the literal window.
-/
theorem logLogUpper {Y : ℝ} (hY : 1 < Y) (hlam : 0 < lambda Y) :
    log (log (upper Y)) = lambda Y - 4 * nu Y := by
  rw [upper, log_exp, log_div (log_pos hY).ne' (pow_ne_zero 4 hlam.ne'), log_pow]
  simp only [Nat.cast_ofNat, lambda, nu]

/-- Paper: lem:window (Lemma F.31), the Poisson mean of the literal window.
-/
theorem muMainTerm :
    ∀ᶠ Y : ℝ in atTop,
      |mu Y - (lambda Y - 4 * nu Y - log (12 * nu Y))| ≤ 1 := by
  obtain ⟨X₀, _hX₀, hX⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 (by norm_num)
  have hbottom : Tendsto (fun Y => lambda Y ^ 12) atTop atTop :=
    (tendsto_pow_atTop (by decide : (12 : ℕ) ≠ 0)).comp LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto
  filter_upwards [hbottom.eventually_ge_atTop X₀, upperAboveLowerEventually,
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℝ)]
    with Y hbottom horder hlam hY
  have h := hX (lambda Y ^ 12) (upper Y) hbottom horder
  rw [← muEqPrimeWindow (by linarith), logLogUpper hY hlam] at h
  have hlower : log (log (lambda Y ^ 12)) = log (12 * nu Y) := by
    rw [log_pow]
    rfl
  rwa [hlower] at h

/-- Paper: lem:window (Lemma F.31), the Poisson mean of the literal window.
-/
theorem muDeviationEventually :
    ∀ᶠ Y : ℝ in atTop,
      0 ≤ lambda Y - mu Y ∧ lambda Y - mu Y ≤ 20 * nu Y ∧
        lambda Y / 2 ≤ mu Y := by
  have hratio := LambertDigits.Arithmetic.Model.PaperParameter.nu_div_lambda_tendsto.eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40))
  filter_upwards [muMainTerm, LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_gt_atTop 0, hratio]
    with Y hmain hnu hlam hratio
  have hlo : 0 ≤ log (12 * nu Y) := log_nonneg (by linarith)
  have hhi : log (12 * nu Y) ≤ 12 * nu Y := log_le_self (by linarith)
  have hsmall : nu Y ≤ (1 / 40 : ℝ) * lambda Y := (div_le_iff₀ hlam).mp hratio
  obtain ⟨hminus, hplus⟩ := abs_le.mp hmain
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Paper: lem:window (Lemma F.31), the Poisson mean of the literal window.
-/
theorem muDivLambdaTendsto :
    Tendsto (fun Y => mu Y / lambda Y) atTop (𝓝 1) := by
  have hbound : Tendsto (fun Y => 20 * (nu Y / lambda Y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using LambertDigits.Arithmetic.Model.PaperParameter.nu_div_lambda_tendsto.const_mul 20
  have hdeviation : ∀ᶠ Y : ℝ in atTop,
      |mu Y / lambda Y - 1| ≤ 20 * (nu Y / lambda Y) := by
    filter_upwards [muDeviationEventually, LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_gt_atTop 0]
      with Y hmu hlam
    have he : mu Y / lambda Y - 1 = -(lambda Y - mu Y) / lambda Y := by field_simp; ring
    rw [he, abs_div, abs_neg, abs_of_nonneg hmu.1, abs_of_pos hlam]
    calc
      _ ≤ (20 * nu Y) / lambda Y := div_le_div_of_nonneg_right hmu.2.1 hlam.le
      _ = _ := by ring
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using squeeze_zero'
    (Eventually.of_forall fun Y => abs_nonneg (mu Y / lambda Y - 1)) hdeviation hbound

/-- Paper: lem:window (Lemma F.31), the Poisson mean of the literal window.
-/
theorem primeWindowBelowCubeRootEventually :
    ∀ᶠ Y : ℝ in atTop, primeWindow Y ⊆ Nat.primesLE ⌊Y ^ (1 / 3 : ℝ)⌋₊ := by
  filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop 2,
    eventually_ge_atTop (1 : ℝ)] with Y hlam hY
  have hfour : (3 : ℝ) ≤ lambda Y ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hlam 4
    norm_num at h
    linarith
  have hexp : (lambda Y ^ 4)⁻¹ ≤ (1 / 3 : ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hfour
    simpa only [one_div] using h
  have hup : Y ^ ((lambda Y ^ 4)⁻¹) ≤ Y ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY hexp
  intro p hp
  have hprime := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  exact Nat.mem_primesLE.mpr ⟨hprime.1.trans (Nat.floor_mono hup), hprime.2⟩

end LambertDigits.Profiles.Adaptive.Window
#print axioms LambertDigits.Profiles.Adaptive.Window.upperEqRpow
#print axioms LambertDigits.Profiles.Adaptive.Window.muNonneg
#print axioms LambertDigits.Profiles.Adaptive.Window.muEqPrimeWindow
#print axioms LambertDigits.Profiles.Adaptive.Window.upperAboveLowerEventually
#print axioms LambertDigits.Profiles.Adaptive.Window.logLogUpper
#print axioms LambertDigits.Profiles.Adaptive.Window.muMainTerm
#print axioms LambertDigits.Profiles.Adaptive.Window.muDeviationEventually
#print axioms LambertDigits.Profiles.Adaptive.Window.muDivLambdaTendsto
#print axioms LambertDigits.Profiles.Adaptive.Window.primeWindowBelowCubeRootEventually
