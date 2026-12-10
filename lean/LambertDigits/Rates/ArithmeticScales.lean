import LambertDigits.Rates.RateLimits
import LambertDigits.Normality.Divergence.ExponentialGeometry
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.KernelCollection

/-!
# Actual arithmetic scales at the optimized cutoff

Only the dilation cutoff and the later bottom-band width are changed.
The coefficient datum, its active prime set, and the actual reciprocal
mass retain their original definitions.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Topology Classical

namespace LambertDigits.Rates.Arithmetic

variable {a : ℕ}

abbrev lambda (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) : ℝ := d.activeScale Y
abbrev nu (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) : ℝ := activeNu d Y
abbrev D (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) : ℕ := optimizedDilation d Y
def N (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) : ℕ := D d Y * Y
abbrev ell (d : LambertDigits.Normality.Divergence.MStarDataDiv a) := d.wordLengthNat
abbrev J (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B : ℕ) := d.truncationLengthNat B
def Q (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) : ℕ := dilationCRTModulus (D d Y)
def w (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) : ℕ := ⌊lambda d Y ^ (12 : ℕ)⌋₊
def z (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) : ℝ :=
  (N d Y : ℝ) ^ ((lambda d Y ^ (4 : ℕ))⁻¹)
def primes (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) : Finset ℕ :=
  activePrimeWindow d.P₀ (w d Y) (z d Y)
def mu (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) : ℝ :=
  ∑ p ∈ primes d Y, (p : ℝ)⁻¹
def L0 (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (K : ℝ) (Y : ℕ) : ℕ :=
  optimizedBottomLength d K Y

theorem lambda_tendsto (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    Tendsto (lambda d) atTop atTop :=
  d.activeScale_tendsto.comp tendsto_natCast_atTop_atTop

theorem nu_tendsto (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    Tendsto (nu d) atTop atTop :=
  (activeNu_tendsto d).comp tendsto_natCast_atTop_atTop

theorem D_pos (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) : 0 < D d Y :=
  optimizedDilation_pos d Y

theorem D_tendsto (d : LambertDigits.Normality.Divergence.MStarDataDiv a) : Tendsto (D d) atTop atTop :=
  (optimizedDilation_tendsto d).comp tendsto_natCast_atTop_atTop

theorem Y_le_N (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) : Y ≤ N d Y := by
  simpa only [N, Nat.succ_eq_add_one, Nat.zero_add, one_mul] using
    Nat.mul_le_mul_right Y (Nat.succ_le_of_lt (D_pos d Y))

theorem N_tendsto (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    Tendsto (fun Y => (N d Y : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (fun Y => ?_) tendsto_natCast_atTop_atTop
  exact_mod_cast Y_le_N d Y

theorem Q_pos (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) : 0 < Q d Y :=
  dilationCRTModulus_pos _

theorem D_le_quarter_lambda_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, (D d Y : ℝ) ≤ lambda d Y / 4 := by
  have hsmall := dilationPower_div_tendsto_zero.comp (nu_tendsto d)
  filter_upwards [hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    (nu_tendsto d).eventually_ge_atTop (2 * Real.log 4)] with Y hsmall hν
  have hn := activeNu_pos d (Y : ℝ)
  have hp : (nu d Y) ^ dilationExponent ≤ nu d Y / 2 := by
    have h := (div_le_iff₀ hn).mp hsmall
    linarith
  calc
    (D d Y : ℝ) ≤ Real.exp ((nu d Y) ^ dilationExponent) := optimizedDilation_le_exp d Y
    _ ≤ Real.exp (nu d Y - Real.log 4) := Real.exp_le_exp.mpr (by linarith)
    _ = lambda d Y / 4 := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      rw [show nu d Y = Real.log (lambda d Y) from rfl, Real.exp_log (d.activeScale_pos _)]

theorem D_le_lambda_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, (D d Y : ℝ) ≤ lambda d Y := by
  filter_upwards [D_le_quarter_lambda_eventually d] with Y hY
  have hp := d.activeScale_pos (Y : ℝ)
  linarith

theorem D_le_w_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, D d Y ≤ w d Y := by
  filter_upwards [D_le_lambda_eventually d] with Y hY
  apply Nat.le_floor
  apply hY.trans
  have h1 : 1 ≤ lambda d Y := by linarith [d.activeScale_ge_two (Y : ℝ)]
  simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : (1 : ℕ) ≤ 12)

theorem exceptional_primes_small_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, ∀ p ∈ d.S₀, p ≤ D d Y := by
  filter_upwards [(D_tendsto d).eventually_ge_atTop (d.S₀.sup id)] with Y hY
  intro p hp
  exact (Finset.le_sup (f := id) hp).trans hY

theorem Q_exp_loglog_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, (Q d Y : ℝ) ≤ Real.exp (8 * profileTailLogLog Y ^ (2 : ℕ)) := by
  filter_upwards [(D_tendsto d).eventually_ge_atTop 2, D_le_lambda_eventually d,
    d.eventually_activeScale_nat_le_loglog] with Y hD hDmass hmass
  have hlog := log_dilationCRTModulus_le hD
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg (D d Y)) (hDmass.trans hmass) 2
  have hq : (0 : ℝ) < Q d Y := Nat.cast_pos.mpr (Q_pos d Y)
  change Real.log (Q d Y : ℝ) ≤ 2 * (D d Y : ℝ) ^ 2 at hlog
  rw [← Real.exp_log hq]
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem Q_le_Y_rpow_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y in atTop, (Q d Y : ℝ) ≤ (Y : ℝ) ^ ε := by
  have hsmall : Tendsto (fun Y : ℕ =>
      8 * profileTailLogLog Y ^ (2 : ℕ) / Real.log (Y : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using
      (profileTailLogLog_pow_div_log_tendsto_zero 2).const_mul (8 : ℝ)
  filter_upwards [Q_exp_loglog_eventually d, hsmall.eventually_le_const hε,
    eventually_gt_atTop (1 : ℕ)] with Y hQ hsmall hY
  have hy : (1 : ℝ) < Y := by exact_mod_cast hY
  have hlog := Real.log_pos hy
  have h := (div_le_iff₀ hlog).mp hsmall
  calc
    (Q d Y : ℝ) ≤ Real.exp (8 * profileTailLogLog Y ^ (2 : ℕ)) := hQ
    _ ≤ Real.exp (Real.log (Y : ℝ) * ε) := Real.exp_le_exp.mpr (by linarith)
    _ = (Y : ℝ) ^ ε := (Real.rpow_def_of_pos (by linarith) ε).symm

theorem Q_le_N_rpow_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y in atTop, (Q d Y : ℝ) ≤ (N d Y : ℝ) ^ ε := by
  filter_upwards [Q_le_Y_rpow_eventually d hε] with Y hY
  apply hY.trans
  exact Real.rpow_le_rpow (Nat.cast_nonneg Y) (by exact_mod_cast Y_le_N d Y) hε.le

theorem Q_div_N_tendsto_zero (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    Tendsto (fun Y => (Q d Y : ℝ) / (N d Y : ℝ)) atTop (𝓝 0) := by
  exact exp_loglog_polynomial_modulus_ratio_tendsto_zero (D d) (Q d) 8 2
    (Eventually.of_forall (fun Y => Nat.succ_le_of_lt (D_pos d Y)))
    (Q_exp_loglog_eventually d)

theorem two_Q_le_N_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, 2 * Q d Y ≤ N d Y := by
  filter_upwards [(Q_div_N_tendsto_zero d).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 2), eventually_gt_atTop (0 : ℕ)] with Y hY hpos
  have hn : (0 : ℝ) < N d Y := Nat.cast_pos.mpr (hpos.trans_le (Y_le_N d Y))
  have h := (div_le_iff₀ hn).mp hY
  exact_mod_cast (show (2 : ℝ) * Q d Y ≤ N d Y by linarith)

end LambertDigits.Rates.Arithmetic
