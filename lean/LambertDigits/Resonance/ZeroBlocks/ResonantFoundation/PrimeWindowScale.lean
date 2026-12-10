import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.CubicRegularityScale

/-!
# Literal prime windows, product cutoffs, and linear logarithmic shifts

The prime window uses floor(N^(1/u)), the product cutoff is N^theta,
and the shift window is ceil(A lambda)+1. Their elementary scale relations
are conclusions about these definitions, with no hidden asymptotic input.
-/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable section

def primeWindowCutoff (u : ℝ) (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (1 / u)⌋₊

def coreProductCutoff (θ : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ θ

def linearLogarithmicWindow (A : ℝ) (N : ℕ) : ℕ := ⌈A * farTailLogScale N⌉₊ + 1

theorem primeWindowCutoff_le (u : ℝ) (N : ℕ) :
    (primeWindowCutoff u N : ℝ) ≤ (N : ℝ) ^ (1 / u) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem primeWindowCutoff_tendsto_atTop {u : ℝ} (hu : 0 < u) :
    Tendsto (primeWindowCutoff u) atTop atTop := by
  have hp := (tendsto_rpow_atTop (one_div_pos.mpr hu)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  apply tendsto_atTop.2
  intro K
  filter_upwards [hp.eventually_ge_atTop (K : ℝ)] with N hN
  exact Nat.le_floor hN

theorem farTailLogScale_pow_div_rpow_tendsto_zero (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (farTailLogScale N) ^ k / (N : ℝ) ^ ε) atTop (𝓝 0) := by
  have hh := (isLittleO_log_rpow_rpow_atTop ((k : ℕ) : ℝ) hε).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  simp only [Real.rpow_natCast, Function.comp_apply] at hh
  have hlim := hh.const_mul ((2 : ℝ) ^ k)
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N => by
    exact div_nonneg (pow_nonneg (farTailLogScale_nonneg N) _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))) _ hlim
  filter_upwards [exp_farTailLogScale_le_two_log_eventually] with N hN
  have hscale : farTailLogScale N ≤ 2 * Real.log (N : ℝ) := by
    linarith [Real.add_one_le_exp (farTailLogScale N)]
  have hp := pow_le_pow_left₀ (farTailLogScale_nonneg N) hscale k
  have hb := div_le_div_of_nonneg_right hp (Real.rpow_nonneg (Nat.cast_nonneg N) ε)
  simpa only [mul_pow, mul_div_assoc, Function.comp_apply] using hb

theorem cubicSmallCutoff_div_rpow_tendsto_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (cubicSmallCutoff N : ℝ) / (N : ℝ) ^ ε) atTop (𝓝 0) := by
  have hlim := (farTailLogScale_pow_div_rpow_tendsto_zero 3 hε).const_mul 2
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) _ hlim
  filter_upwards [farTailLogScale_tendsto_atTop.eventually_ge_atTop 1] with N hN
  have hb := div_le_div_of_nonneg_right (cubic_cutoff_scale_bounds hN).1
    (Real.rpow_nonneg (Nat.cast_nonneg N) ε)
  simpa only [cubicSmallCutoff, mul_div_assoc] using hb

theorem cubicSmallCutoff_le_primeWindowCutoff_eventually {u : ℝ} (hu : 0 < u) :
    ∀ᶠ N in atTop, cubicSmallCutoff N ≤ primeWindowCutoff u N := by
  have hh := (cubicSmallCutoff_div_rpow_tendsto_zero (one_div_pos.mpr hu)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hh, eventually_ge_atTop 1] with N hn hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact Nat.le_floor ((div_lt_one (Real.rpow_pos_of_pos hNr _)).mp hn).le

theorem primeWindowCutoff_le_nat {u : ℝ} (hu : 1 ≤ u) {N : ℕ} (hN : 1 ≤ N) :
    primeWindowCutoff u N ≤ N := by
  apply Nat.floor_le_of_le
  have hu0 : 0 < u := by linarith
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc
    _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNr
      ((div_le_one hu0).mpr hu)
    _ = _ := Real.rpow_one _

theorem coreProductCutoff_pos (θ : ℝ) {N : ℕ} (hN : 0 < N) :
    0 < coreProductCutoff θ N := Real.rpow_pos_of_pos (by exact_mod_cast hN) _

theorem coreProductCutoff_tendsto_atTop {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (coreProductCutoff θ) atTop atTop :=
  (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop

theorem linearLogarithmicWindow_le {A : ℝ} (hA : 0 ≤ A) {N : ℕ}
    (hN : 1 ≤ farTailLogScale N) :
    (linearLogarithmicWindow A N : ℝ) ≤ (A + 2) * farTailLogScale N := by
  have hh := (Nat.ceil_lt_add_one (mul_nonneg hA (farTailLogScale_nonneg N))).le
  unfold linearLogarithmicWindow
  push_cast
  nlinarith

theorem linearLogarithmicWindow_linear_eventually {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ N in atTop, (linearLogarithmicWindow A N : ℝ) ≤ (A + 2) * farTailLogScale N := by
  filter_upwards [farTailLogScale_tendsto_atTop.eventually_ge_atTop 1] with N hN
  exact linearLogarithmicWindow_le hA hN

theorem linearLogarithmicWindow_le_nat_eventually {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ N in atTop, linearLogarithmicWindow A N ≤ N :=
  linear_window_le_nat_eventually _ (linearLogarithmicWindow_linear_eventually hA)

theorem linearLogarithmicWindow_le_cubicSmallCutoff_eventually {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ N in atTop, linearLogarithmicWindow A N ≤ cubicSmallCutoff N := by
  filter_upwards [farTailLogScale_tendsto_atTop.eventually_ge_atTop (A + 2)] with N hN
  have hx1 : 1 ≤ farTailLogScale N := by linarith
  have hb := linearLogarithmicWindow_le hA hx1
  have hpow : (farTailLogScale N) ^ 2 ≤ (farTailLogScale N) ^ 3 :=
    pow_le_pow_right₀ hx1 (by decide)
  have hmul := mul_le_mul_of_nonneg_right hN (farTailLogScale_nonneg N)
  have hlin : (A + 2) * farTailLogScale N ≤ (farTailLogScale N) ^ 3 := by nlinarith
  have hreal := hb.trans (hlin.trans (Nat.le_ceil _))
  exact_mod_cast hreal

theorem logarithmicTailCutoff_le_linearLogarithmicWindow {A b : ℝ}
    (hA : 3 / Real.log b ≤ A) (N : ℕ) :
    logarithmicTailCutoff b N ≤ linearLogarithmicWindow A N := by
  have hh : (3 / Real.log b) * farTailLogScale N ≤ A * farTailLogScale N :=
    mul_le_mul_of_nonneg_right hA (farTailLogScale_nonneg N)
  exact (Nat.ceil_mono hh).trans (Nat.le_add_right _ 1)

theorem linearLogarithmicWindow_modulus_geometry_eventually {A u : ℝ} (hA : 0 ≤ A) (hu : 0 < u) :
    ∀ᶠ N in atTop, 2 * cubicPrimeModulus N ≤ N ∧
      linearLogarithmicWindow A N ≤ cubicSmallCutoff N ∧
      cubicSmallCutoff N ≤ primeWindowCutoff u N ∧ linearLogarithmicWindow A N ≤ N := by
  have hQ := (cubicPrimeModulus_div_rpow_tendsto_zero (show (0 : ℝ) < 1 by norm_num)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hQ, linearLogarithmicWindow_le_cubicSmallCutoff_eventually hA,
    cubicSmallCutoff_le_primeWindowCutoff_eventually hu,
    linearLogarithmicWindow_le_nat_eventually hA, eventually_ge_atTop 1] with N hqn hJT hTz hJN hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Real.rpow_one] at hqn
  have hh := (div_lt_iff₀ hNr).mp hqn
  have hqreal : (2 : ℝ) * cubicPrimeModulus N ≤ N := by linarith
  exact ⟨by exact_mod_cast hqreal, hJT, hTz, hJN⟩

end
end LambertDigits.Digits.Foundation.Resonant
