import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ModelConnection
import LambertDigits.Foundations.Canonical.Resonance_Geometry.IndependentFoundation.EntropyTransfer.DilationCRTModulus

/-! # The literal parameter family of Section for the exponential direction

The dilation scale is floor(exp(sqrt(log(log(log Y))))), not the original
loglog-dilation specialization. The modulus is exactly lcm(1,...,D)
times the small-prime product. The lower prime cutoff is a floor so that
p>w is exactly lambda^12<p. The tail coefficient remains 4/(eta log B).
-/

namespace LambertDigits.Resonance.Geometry.Converse.ExponentialParameters

open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology
noncomputable section

def lambda (Y : ℕ) : ℝ := LambertDigits.Arithmetic.Model.PaperParameter.lambda (Y : ℝ)
def nu (Y : ℕ) : ℝ := log (lambda Y)
def D (Y : ℕ) : ℕ := LambertDigits.Arithmetic.Model.PaperParameter.D (Y : ℝ)
def N (Y : ℕ) : ℕ := D Y * Y
def ell (Y : ℕ) : ℕ := LambertDigits.Arithmetic.Model.PaperParameter.ell (Y : ℝ)
def tailFactor (eta : ℝ) (B : ℕ) : ℝ := 4 / (eta * log B)
def H0 (eta : ℝ) (B Y : ℕ) : ℕ := ⌈tailFactor eta B * lambda Y⌉₊
def J (eta : ℝ) (B Y : ℕ) : ℕ := ell Y + H0 eta B Y
def Q (Y : ℕ) : ℕ := dilationCRTModulus (D Y)
def T (eta : ℝ) (B Y : ℕ) : ℕ := D Y * (J eta B Y + 1)
def w (Y : ℕ) : ℕ := ⌊lambda Y ^ 12⌋₊
def z (Y : ℕ) : ℝ := (N Y : ℝ) ^ ((lambda Y ^ 4)⁻¹)

theorem N_cast (Y : ℕ) : (N Y : ℝ) = LambertDigits.Arithmetic.Model.PaperParameter.N (Y : ℝ) := by
  simp only [N, Nat.cast_mul, LambertDigits.Arithmetic.Model.PaperParameter.N, D]

theorem lambda_tendsto : Tendsto lambda atTop atTop :=
  LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.comp tendsto_natCast_atTop_atTop

theorem nu_tendsto : Tendsto nu atTop atTop := Real.tendsto_log_atTop.comp lambda_tendsto

theorem D_tendsto : Tendsto D atTop atTop :=
  LambertDigits.Arithmetic.Model.PaperParameter.D_tendsto.comp tendsto_natCast_atTop_atTop

theorem N_tendsto : Tendsto (fun Y => (N Y : ℝ)) atTop atTop := by
  simpa only [N_cast, Function.comp_def] using LambertDigits.Arithmetic.Model.PaperParameter.N_tendsto.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun Y : ℕ => (Y : ℝ)) atTop atTop)

theorem ell_tendsto : Tendsto ell atTop atTop :=
  LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto.comp tendsto_natCast_atTop_atTop

theorem Q_pos (Y : ℕ) : 0 < Q Y := dilationCRTModulus_pos _
theorem D_pos (Y : ℕ) : 0 < D Y := LambertDigits.Arithmetic.Model.PaperParameter.D_pos _

theorem Q_prime_support (Y : ℕ) : ∀ p ∈ (Q Y).factorization.support, p ≤ D Y := by
  intro p hp
  rw [Nat.support_factorization] at hp
  exact dilationCRTModulus_prime_support (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)

theorem dilation_dvd_Q (Y : ℕ) {r : ℕ} (hr : r ∈ Ioc (D Y / 2) (D Y)) : r ∣ Q Y :=
  dvd_dilationCRTModulus (by have := (mem_Ioc.mp hr).1; omega) (mem_Ioc.mp hr).2

theorem Q_prime_power (Y : ℕ) {p : ℕ} (hp : p ∈ smallPrimeWindow (D Y)) :
    D Y < p ^ (Q Y).factorization p :=
  dilationCRTModulus_small_prime_power (mem_smallPrimeWindow.mp hp).1 (mem_smallPrimeWindow.mp hp).2

theorem D_le_quarter_lambda_eventually : ∀ᶠ Y in atTop, (D Y : ℝ) ≤ lambda Y / 4 := by
  filter_upwards [lambda_tendsto.eventually_gt_atTop 0, nu_tendsto.eventually_ge_atTop 16]
    with Y hl hn
  exact LambertDigits.Arithmetic.Model.PaperParameter.D_le_quarter_lambda hl hn

theorem lambda_upper_eventually :
    ∀ᶠ Y in atTop, lambda Y ≤ 2 * log (log (N Y : ℝ)) := by
  have hb := (tendsto_natCast_atTop_atTop : Tendsto (fun Y : ℕ => (Y : ℝ)) atTop atTop).eventually
    LambertDigits.Arithmetic.Model.PaperParameter.eventually_log_log_N_bounds
  filter_upwards [hb, lambda_tendsto.eventually_ge_atTop 0] with Y hY hl
  rw [N_cast]
  change LambertDigits.Arithmetic.Model.PaperParameter.lambda (Y : ℝ) ≤ 2 * log (log (LambertDigits.Arithmetic.Model.PaperParameter.N (Y : ℝ)))
  change 0 ≤ LambertDigits.Arithmetic.Model.PaperParameter.lambda (Y : ℝ) at hl
  linarith [hY.1]

/-- An elementary quadratic logarithmic bound is enough for every
positive subpower. No Chebyshev or prime-number theorem is required. -/
theorem Q_le_N_rpow_eventually (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ Y in atTop, (Q Y : ℝ) ≤ (N Y : ℝ) ^ epsilon := by
  have he := ((Real.tendsto_exp_div_pow_atTop 2).comp lambda_tendsto).eventually_ge_atTop
    (2 / epsilon)
  filter_upwards [he, D_tendsto.eventually_ge_atTop 2, D_le_quarter_lambda_eventually,
    lambda_tendsto.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℕ)]
    with Y hex hD hDlam hlam hY
  have hlam0 : 0 < lambda Y := by linarith
  have hY1 : (1 : ℝ) < Y := by exact_mod_cast hY
  have hNpos : 0 < (N Y : ℝ) := by rw [N_cast]; exact LambertDigits.Arithmetic.Model.PaperParameter.N_pos (by linarith)
  have hlogQ : log (Q Y : ℝ) ≤ 2 * lambda Y ^ 2 := by
    have hd := log_dilationCRTModulus_le hD
    have hDlam' : (D Y : ℝ) ≤ lambda Y := by linarith
    exact hd.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hDlam' 2) (by norm_num))
  have hexp : (2 / epsilon) * lambda Y ^ 2 ≤ exp (lambda Y) :=
    (le_div_iff₀ (pow_pos hlam0 2)).mp hex
  have hmul := mul_le_mul_of_nonneg_left hexp hepsilon.le
  have heq : exp (lambda Y) = log (Y : ℝ) := exp_log (log_pos hY1)
  rw [heq] at hmul
  have hsmall : 2 * lambda Y ^ 2 ≤ epsilon * log (Y : ℝ) := by
    calc
      _ = epsilon * ((2 / epsilon) * lambda Y ^ 2) := by field_simp <;> ring
      _ ≤ _ := hmul
  have hlogY : log (Y : ℝ) ≤ log (N Y : ℝ) := by
    apply log_le_log (by linarith)
    rw [N_cast]
    exact LambertDigits.Arithmetic.Model.PaperParameter.Y_le_N (by linarith)
  rw [Real.rpow_def_of_pos hNpos]
  have hfinal : log (Q Y : ℝ) ≤ log (N Y : ℝ) * epsilon :=
    hlogQ.trans (hsmall.trans (by nlinarith [mul_le_mul_of_nonneg_left hlogY hepsilon.le]))
  simpa only [exp_log (Nat.cast_pos.mpr (Q_pos Y))] using exp_le_exp.mpr hfinal

theorem tailFactor_pos {eta : ℝ} {B : ℕ} (heta : 0 < eta) (hB : 2 ≤ B) :
    0 < tailFactor eta B := by
  have hb : 0 < log (B : ℝ) := log_pos (by exact_mod_cast (show 1 < B by omega))
  exact div_pos (by norm_num) (mul_pos heta hb)

theorem J_add_one_le_two_lambda_sq_eventually {eta : ℝ} {B : ℕ}
    (heta : 0 < eta) (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, (J eta B Y : ℝ) + 1 ≤ 2 * lambda Y ^ 2 := by
  have hc := (tailFactor_pos heta hB).le
  filter_upwards [lambda_tendsto.eventually_ge_atTop (tailFactor eta B + 2),
    lambda_tendsto.eventually_ge_atTop 1] with Y hlam h1
  have he : (ell Y : ℝ) ≤ lambda Y ^ 2 := Nat.floor_le (sq_nonneg _)
  have hh : (H0 eta B Y : ℝ) < tailFactor eta B * lambda Y + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hc (by linarith))
  unfold J
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hlam) (show 0 ≤ lambda Y by linarith)]

theorem dimension_le_eventually {eta : ℝ} {B : ℕ} (heta : 0 < eta) (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, ((T eta B Y + 1 : ℕ) : ℝ) ≤ lambda Y ^ 3 := by
  filter_upwards [D_le_quarter_lambda_eventually,
    J_add_one_le_two_lambda_sq_eventually heta hB,
    lambda_tendsto.eventually_ge_atTop 2] with Y hD hJ hlam
  have hmul := mul_le_mul hD hJ (by positivity : 0 ≤ (J eta B Y : ℝ) + 1)
    (by positivity : 0 ≤ lambda Y / 4)
  have hp : (2 : ℝ) ≤ lambda Y ^ 3 := by nlinarith [sq_nonneg (lambda Y - 2)]
  unfold T
  push_cast
  nlinarith

theorem T_le_N_eventually {eta : ℝ} {B : ℕ} (heta : 0 < eta) (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, T eta B Y ≤ N Y := by
  have hratio := (LambertDigits.Arithmetic.Model.PaperParameter.lambda_sq_div_Y_tendsto.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun Y : ℕ => (Y : ℝ)) atTop atTop)).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [J_add_one_le_two_lambda_sq_eventually heta hB, hratio,
    eventually_gt_atTop (0 : ℕ)] with Y hJ hr hY
  have hYr : (0 : ℝ) < Y := Nat.cast_pos.mpr hY
  have he : (J eta B Y : ℝ) + 1 ≤ Y := by
    have hh := (div_le_iff₀ hYr).mp hr
    change lambda Y ^ 2 ≤ (1 / 2 : ℝ) * Y at hh
    linarith
  have hn : J eta B Y + 1 ≤ Y := by exact_mod_cast he
  exact Nat.mul_le_mul_left _ hn

theorem D_le_w_eventually : ∀ᶠ Y in atTop, D Y ≤ w Y := by
  filter_upwards [D_le_quarter_lambda_eventually, lambda_tendsto.eventually_ge_atTop 1]
    with Y hD hlam
  have hp : lambda Y ≤ lambda Y ^ 12 := by
    simpa only [pow_one] using pow_le_pow_right₀ hlam (by decide : 1 ≤ 12)
  exact Nat.le_floor (hD.trans (by linarith))

theorem primes_in_model_window_eventually {a : ℕ} (d : MStarData a) :
    ∀ᶠ Y in atTop, ∀ p ∈ activePrimeWindow d.P₀ (w Y) (z Y),
      p.Prime ∧ lambda Y ^ 12 < (p : ℝ) ∧
        (p : ℝ) ≤ (N Y : ℝ) ^ ((lambda Y ^ 4)⁻¹) ∧ p.Coprime (Q Y) := by
  filter_upwards [D_le_w_eventually] with Y hD p hp
  obtain ⟨hprime, hactive, hpw, hpz⟩ := (mem_activePrimeWindow d.P₀ (w Y) p (z Y)).mp hp
  refine ⟨hprime, Nat.lt_of_floor_lt hpw, ?_, ?_⟩
  · exact (by exact_mod_cast hpz : (p : ℝ) ≤ (⌊z Y⌋₊ : ℝ)).trans
      (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) _))
  · exact (dilationCRTModulus_coprime_large_prime hprime (hD.trans_lt hpw)).symm

#print axioms Q_le_N_rpow_eventually
#print axioms dimension_le_eventually
#print axioms T_le_N_eventually
#print axioms primes_in_model_window_eventually

end
end LambertDigits.Resonance.Geometry.Converse.ExponentialParameters
