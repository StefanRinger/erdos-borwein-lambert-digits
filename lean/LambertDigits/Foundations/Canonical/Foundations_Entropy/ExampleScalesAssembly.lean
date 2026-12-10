

import LambertDigits.Arithmetic.Model.ModelAssumptions
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ExampleArithmeticAssembly
import LambertDigits.Foundations.Canonical.Foundations_Entropy.PoissonExampleAssembly

section ExampleScales_000

/-!
# The Poisson mean of the literal real prime window

The original window excludes the possible prime value ceil(lambda^12).
The difference is controlled by at most one extra summand;
the two windows are explicitly kept distinct.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Topology

namespace LambertDigits.Foundations.Entropy.ExampleParameters

theorem legacy_window_subset {Y : ℝ} (hY : 0 < Y) :
    LambertDigits.Arithmetic.Model.PaperParameter.meanPrimes Y ⊆ primeWindowSet Y := by
  intro p hp
  obtain ⟨hupper, hpP⟩ := mem_filter.mp hp
  have hpFloor := Nat.le_of_mem_primesLE hupper
  rw [LambertDigits.Arithmetic.Model.PaperParameter.window_upper_eq_mean_upper_bound hY] at hpFloor
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by exact Nat.lt_succ_of_le hpFloor),
    Nat.prime_of_mem_primesLE hupper, ?_⟩
  exact (Nat.le_ceil (lambda Y ^ 12)).trans_lt (by exact_mod_cast hpP)

theorem window_subset_insert {Y : ℝ} (hY : 0 < Y) :
    primeWindowSet Y ⊆ insert (LambertDigits.Arithmetic.Model.PaperParameter.P Y)
      (LambertDigits.Arithmetic.Model.PaperParameter.meanPrimes Y) := by
  intro p hp
  obtain ⟨hupper, hprime, hlower⟩ := mem_filter.mp hp
  by_cases he : p = LambertDigits.Arithmetic.Model.PaperParameter.P Y
  · exact mem_insert.mpr (Or.inl he)
  · apply mem_insert.mpr
    right
    apply mem_filter.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨?_, hprime⟩, ?_⟩
    · rw [LambertDigits.Arithmetic.Model.PaperParameter.window_upper_eq_mean_upper_bound hY]
      exact Nat.le_of_lt_succ (mem_range.mp hupper)
    · have hP : LambertDigits.Arithmetic.Model.PaperParameter.P Y ≤ p := Nat.ceil_le.mpr hlower.le
      omega

private theorem nat_inv_le_one (p : ℕ) : (p : ℝ)⁻¹ ≤ 1 := by
  by_cases hp : p = 0
  · simp [hp]
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
    simpa only [one_div_one, one_div, inv_one] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp1)

/-- The difference between the two actual finite prime sums is
nonnegative and at most one. -/
theorem mu_comparison {Y : ℝ} (hY : 0 < Y) :
    LambertDigits.Arithmetic.Model.PaperParameter.poissonMean Y ≤ mu Y ∧
      mu Y ≤ LambertDigits.Arithmetic.Model.PaperParameter.poissonMean Y + 1 := by
  have hnonneg (p : ℕ) : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  constructor
  · exact sum_le_sum_of_subset_of_nonneg (legacy_window_subset hY)
      (fun p _ _ => hnonneg p)
  · have hsub := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹)
      (window_subset_insert hY) (fun p _ _ => hnonneg p)
    have hsum :
        (∑ p ∈ insert (LambertDigits.Arithmetic.Model.PaperParameter.P Y)
          (LambertDigits.Arithmetic.Model.PaperParameter.meanPrimes Y), (p : ℝ)⁻¹) ≤
          LambertDigits.Arithmetic.Model.PaperParameter.poissonMean Y + 1 := by
      by_cases hp : LambertDigits.Arithmetic.Model.PaperParameter.P Y ∈ LambertDigits.Arithmetic.Model.PaperParameter.meanPrimes Y
      · rw [insert_eq_of_mem hp]
        change LambertDigits.Arithmetic.Model.PaperParameter.poissonMean Y ≤ _
        linarith
      · rw [sum_insert hp]
        have hi := nat_inv_le_one (LambertDigits.Arithmetic.Model.PaperParameter.P Y)
        change (LambertDigits.Arithmetic.Model.PaperParameter.P Y : ℝ)⁻¹ +
          LambertDigits.Arithmetic.Model.PaperParameter.poissonMean Y ≤ _
        linarith
    exact hsub.trans hsum

/-- The paper relation mu=lambda+O(nu), with the explicit constant 21 here. -/
theorem mu_distance :
    ∀ᶠ Y : ℝ in atTop, |mu Y - lambda Y| ≤ 21 * nu Y := by
  filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.eventually_poisson_mean_distance,
    nu_tendsto.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)] with Y hold hnu hY
  have hm := mu_comparison hY
  have ha := abs_le.mp hold
  apply abs_le.mpr
  constructor <;> linarith

theorem mu_div_lambda_tendsto :
    Tendsto (fun Y => mu Y / lambda Y) atTop (𝓝 1) := by
  have hdiff : Tendsto (fun Y => mu Y / lambda Y -
      LambertDigits.Arithmetic.Model.PaperParameter.poissonMean Y / lambda Y) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (tendsto_inv_atTop_zero.comp lambda_tendsto)
    · filter_upwards [eventually_gt_atTop (0 : ℝ), lambda_tendsto.eventually_gt_atTop 0]
        with Y hY hlam
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right (mu_comparison hY).1 hlam.le)
    · filter_upwards [eventually_gt_atTop (0 : ℝ), lambda_tendsto.eventually_gt_atTop 0]
        with Y hY hlam
      have h := div_le_div_of_nonneg_right (mu_comparison hY).2 hlam.le
      rw [add_div, one_div] at h
      simp only [Function.comp_def]
      linarith
  simpa only [sub_add_cancel, zero_add] using
    hdiff.add LambertDigits.Arithmetic.Model.PaperParameter.poisson_mean_div_lambda_tendsto

theorem mu_tendsto : Tendsto mu atTop atTop := by
  apply tendsto_atTop_mono' atTop _ LambertDigits.Arithmetic.Model.PaperParameter.poisson_mean_tendsto
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  exact (mu_comparison hY).1

#print axioms mu_comparison
#print axioms mu_distance
#print axioms mu_div_lambda_tendsto

end LambertDigits.Foundations.Entropy.ExampleParameters
end
end ExampleScales_000

section ExampleScales_001

/-!
# The actual bit rate of the Poisson pivots

All quotients use the rounded paper parameters. The logarithmic
corrections, central window width, and roundings are tracked as
vanishing errors. This does not yet construct the complete example
instance of the framework.
-/

noncomputable section
open Real Filter
open scoped Classical Topology

namespace LambertDigits.Foundations.Entropy

/-- Rounding an eventually nonnegative numerator up does not change
a rate whose denominator tends to infinity. -/
theorem natCeil_rate {f g : ℝ → ℝ} {c : ℝ}
    (hg : Tendsto g atTop atTop)
    (hf : Tendsto (fun Y => f Y / g Y) atTop (𝓝 c))
    (hf0 : ∀ᶠ Y in atTop, 0 ≤ f Y) :
    Tendsto (fun Y => (⌈f Y⌉₊ : ℝ) / g Y) atTop (𝓝 c) := by
  have herr : Tendsto (fun Y => ((⌈f Y⌉₊ : ℝ) - f Y) / g Y) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (tendsto_inv_atTop_zero.comp hg)
    · filter_upwards [hg.eventually_gt_atTop 0] with Y hY
      exact div_nonneg (sub_nonneg.mpr (Nat.le_ceil _)) hY.le
    · filter_upwards [hg.eventually_gt_atTop 0, hf0] with Y hY hfY
      have hc := Nat.ceil_lt_add_one hfY
      have he : (⌈f Y⌉₊ : ℝ) - f Y ≤ 1 := by linarith
      simpa only [one_div, Function.comp_def] using div_le_div_of_nonneg_right he hY.le
  have h := herr.add hf
  simp only [zero_add] at h
  exact h.congr' (Eventually.of_forall fun Y => by ring)

namespace ExampleParameters

theorem log_mu_div_nu_tendsto :
    Tendsto (fun Y => log (mu Y) / nu Y) atTop (𝓝 1) := by
  have hlog : Tendsto (fun Y => log (mu Y / lambda Y)) atTop (𝓝 0) := by
    simpa only [log_one, Function.comp_def] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
        mu_div_lambda_tendsto
  have h := (hlog.mul (tendsto_inv_atTop_zero.comp nu_tendsto)).add_const 1
  simp only [zero_mul, zero_add] at h
  apply h.congr'
  filter_upwards [mu_tendsto.eventually_gt_atTop 0,
    lambda_tendsto.eventually_gt_atTop 0, nu_tendsto.eventually_gt_atTop 0]
    with Y hm hl hn
  rw [log_div hm.ne' hl.ne']
  change (log (mu Y) - nu Y) * (nu Y)⁻¹ + 1 = log (mu Y) / nu Y
  field_simp [hn.ne']
  <;> ring

theorem log_nu_div_nu_tendsto :
    Tendsto (fun Y => log (nu Y) / nu Y) atTop (𝓝 0) := by
  simpa only [pow_one, one_mul, add_zero, Function.comp_def] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp nu_tendsto

theorem L0_div_nu_tendsto :
    Tendsto (fun Y => (L0 Y : ℝ) / nu Y) atTop (𝓝 0) := by
  apply natCeil_rate nu_tendsto
  · have h := (tendsto_rpow_neg_atTop
      (by norm_num : (0 : ℝ) < 1 / 10)).comp nu_tendsto
    apply h.congr'
    filter_upwards [nu_tendsto.eventually_gt_atTop 0] with Y hn
    simp only [Function.comp_def]
    rw [show -(1 / 10 : ℝ) = 9 / 10 - 1 by norm_num,
      Real.rpow_sub_one hn.ne']
  · filter_upwards [nu_tendsto.eventually_gt_atTop 0] with Y hn
    exact Real.rpow_nonneg hn.le _

theorem log_pivot_width_div_nu_tendsto :
    Tendsto (fun Y => logb 2 (nu Y * sqrt (mu Y)) / nu Y)
      atTop (𝓝 (1 / (2 * log 2))) := by
  have h := (log_nu_div_nu_tendsto.add (log_mu_div_nu_tendsto.div_const 2)).div_const (log 2)
  have hlim : (0 + 1 / 2 : ℝ) / log 2 = 1 / (2 * log 2) := by ring
  rw [hlim] at h
  apply h.congr'
  filter_upwards [nu_tendsto.eventually_gt_atTop 0,
    mu_tendsto.eventually_gt_atTop 0] with Y hn hm
  rw [Real.logb, log_mul hn.ne' (sqrt_pos.mpr hm).ne', log_sqrt hm.le]
  ring

theorem k_div_nu_tendsto :
    Tendsto (fun Y => (k Y (mu Y) : ℝ) / nu Y)
      atTop (𝓝 (1 / (2 * log 2))) := by
  have hceil : Tendsto (fun Y => (⌈logb 2 (nu Y * sqrt (mu Y))⌉₊ : ℝ) / nu Y)
      atTop (𝓝 (1 / (2 * log 2))) := by
    apply natCeil_rate nu_tendsto log_pivot_width_div_nu_tendsto
    filter_upwards [nu_tendsto.eventually_ge_atTop 1,
      mu_tendsto.eventually_ge_atTop 1] with Y hn hm
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hs : 1 ≤ sqrt (mu Y) := by
      simpa only [sqrt_one] using Real.sqrt_le_sqrt hm
    nlinarith
  simpa only [k, Nat.cast_add, add_div, add_zero] using hceil.add L0_div_nu_tendsto

theorem pivot_gain_div_nu_tendsto :
    Tendsto (fun Y => logb 2 (sqrt (mu Y) / 6) / nu Y)
      atTop (𝓝 (1 / (2 * log 2))) := by
  have hc : Tendsto (fun Y => log (6 : ℝ) / nu Y) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp nu_tendsto).const_mul (log (6 : ℝ))
  have h := ((log_mu_div_nu_tendsto.div_const 2).sub hc).div_const (log 2)
  have hlim : (1 / 2 - 0 : ℝ) / log 2 = 1 / (2 * log 2) := by ring
  rw [hlim] at h
  apply h.congr'
  filter_upwards [mu_tendsto.eventually_gt_atTop 0] with Y hm
  rw [Real.logb, log_div (sqrt_pos.mpr hm).ne' (by norm_num : (6 : ℝ) ≠ 0),
    log_sqrt hm.le]
  ring

/-- A retained pivot asymptotically gives exactly one bit per k positions. -/
theorem pivot_gain_div_k_tendsto :
    Tendsto (fun Y => logb 2 (sqrt (mu Y) / 6) / (k Y (mu Y) : ℝ))
      atTop (𝓝 1) := by
  have hc : (1 / (2 * log 2) : ℝ) ≠ 0 := by positivity
  have h := pivot_gain_div_nu_tendsto.div k_div_nu_tendsto hc
  rw [div_self hc] at h
  apply h.congr'
  filter_upwards [nu_tendsto.eventually_gt_atTop 0] with Y hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

theorem L0_div_k_tendsto :
    Tendsto (fun Y => (L0 Y : ℝ) / (k Y (mu Y) : ℝ)) atTop (𝓝 0) := by
  have hc : (1 / (2 * log 2) : ℝ) ≠ 0 := by positivity
  have h := L0_div_nu_tendsto.div k_div_nu_tendsto hc
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [nu_tendsto.eventually_gt_atTop 0] with Y hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

#print axioms k_div_nu_tendsto
#print axioms pivot_gain_div_k_tendsto
#print axioms L0_div_k_tendsto

end ExampleParameters
end LambertDigits.Foundations.Entropy
end
end ExampleScales_001

section ExampleScales_002

/-! # Rounded block count and explicit pivot geometry of the example -/

noncomputable section
open Real Filter
open scoped Classical Topology

namespace LambertDigits.Foundations.Entropy

/-- The loss from the two boundaries and the last incomplete block
is bounded finitely, before taking any limit. -/
theorem full_blocks_rate_bounds {H k L ell : ℕ}
    (hell : 0 < ell) (hKL : 0 < k + L) (hHL : H + L ≤ ell) :
    0 ≤ 1 - (fullBlocks H k L ell : ℝ) * (k + L : ℕ) / ell ∧
      1 - (fullBlocks H k L ell : ℝ) * (k + L : ℕ) / ell ≤
        ((H + L + k + L : ℕ) : ℝ) / ell := by
  let q := ell - L - H
  let b := fullBlocks H k L ell
  have hq : q + H + L = ell := by dsimp only [q]; omega
  have hlo : b * (k + L) ≤ ell := by
    have h := Nat.div_mul_le_self q (k + L)
    change b * (k + L) ≤ q at h
    omega
  have hhi : ell ≤ b * (k + L) + (H + L + k + L) := by
    have hmod := Nat.mod_lt q hKL
    have heq := Nat.mod_add_div q (k + L)
    change q % (k + L) + (k + L) * b = q at heq
    rw [mul_comm (k + L) b] at heq
    omega
  have helr : (0 : ℝ) < ell := by exact_mod_cast hell
  have hlr : (b : ℝ) * (k + L : ℕ) ≤ (ell : ℝ) := by exact_mod_cast hlo
  have hur : (ell : ℝ) ≤ (b : ℝ) * (k + L : ℕ) + (H + L + k + L : ℕ) := by
    exact_mod_cast hhi
  constructor
  · exact sub_nonneg.mpr ((div_le_one helr).mpr hlr)
  · rw [sub_le_iff_le_add, ← add_div]
    exact (one_le_div helr).mpr (by linarith)

namespace ExampleParameters

theorem nu_div_ell_tendsto :
    Tendsto (fun Y => nu Y / (ell Y : ℝ)) atTop (𝓝 0) := by
  have h := (LambertDigits.Arithmetic.Model.PaperParameter.nu_div_lambda_tendsto.mul
    (tendsto_inv_atTop_zero.comp lambda_tendsto)).div
    LambertDigits.Arithmetic.Model.PaperParameter.ell_div_lambda_sq_tendsto (by norm_num : (1 : ℝ) ≠ 0)
  simp only [mul_zero, zero_div] at h
  apply h.congr'
  filter_upwards [lambda_tendsto.eventually_gt_atTop 0,
    ell_tendsto.eventually_ge_atTop 1] with Y hlam hell
  have hel0 : (ell Y : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hell)
  change ((nu Y / lambda Y) * (lambda Y)⁻¹) /
    ((ell Y : ℝ) / lambda Y ^ 2) = nu Y / (ell Y : ℝ)
  field_simp [hlam.ne']

theorem k_div_ell_tendsto :
    Tendsto (fun Y => (k Y (mu Y) : ℝ) / ell Y) atTop (𝓝 0) := by
  have h := k_div_nu_tendsto.mul nu_div_ell_tendsto
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [nu_tendsto.eventually_gt_atTop 0] with Y hnu
  exact div_mul_div_cancel₀ hnu.ne'

theorem L0_div_ell_tendsto :
    Tendsto (fun Y => (L0 Y : ℝ) / ell Y) atTop (𝓝 0) := by
  have h := L0_div_nu_tendsto.mul nu_div_ell_tendsto
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [nu_tendsto.eventually_gt_atTop 0] with Y hnu
  exact div_mul_div_cancel₀ hnu.ne'

def blockCount (Y : ℝ) : ℕ := fullBlocks (H0 Y) (k Y (mu Y)) (L0 Y) (ell Y)

theorem boundaries_fit :
    ∀ᶠ Y : ℝ in atTop, H0 Y + L0 Y ≤ ell Y := by
  have hrate : Tendsto (fun Y => ((H0 Y + L0 Y : ℕ) : ℝ) / ell Y) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, add_div, add_zero] using H0_div_ell_tendsto.add L0_div_ell_tendsto
  filter_upwards [hrate.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    ell_tendsto.eventually_gt_atTop 0] with Y hr hell
  have helr : (0 : ℝ) < ell Y := by exact_mod_cast hell
  have hb := (div_lt_one helr).mp hr
  exact_mod_cast hb.le

theorem block_count_width_div_ell_tendsto :
    Tendsto (fun Y => (blockCount Y : ℝ) * ((k Y (mu Y) + L0 Y : ℕ) : ℝ) / ell Y)
      atTop (𝓝 1) := by
  have herr : Tendsto (fun Y => ((H0 Y + L0 Y + k Y (mu Y) + L0 Y : ℕ) : ℝ) / ell Y)
      atTop (𝓝 0) := by
    simpa only [Nat.cast_add, add_div, add_zero] using
      ((H0_div_ell_tendsto.add L0_div_ell_tendsto).add k_div_ell_tendsto).add L0_div_ell_tendsto
  have hd : Tendsto (fun Y => 1 - (blockCount Y : ℝ) *
      ((k Y (mu Y) + L0 Y : ℕ) : ℝ) / ell Y) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ herr
    · filter_upwards [boundaries_fit, ell_tendsto.eventually_gt_atTop 0,
        L0_tendsto.eventually_gt_atTop 0] with Y hH he hL
      exact (full_blocks_rate_bounds he (by omega) hH).1
    · filter_upwards [boundaries_fit, ell_tendsto.eventually_gt_atTop 0,
        L0_tendsto.eventually_gt_atTop 0] with Y hH he hL
      exact (full_blocks_rate_bounds he (by omega) hH).2
  simpa only [sub_zero, sub_sub_cancel] using hd.const_sub 1

theorem k_div_block_width_tendsto :
    Tendsto (fun Y => (k Y (mu Y) : ℝ) / ((k Y (mu Y) + L0 Y : ℕ) : ℝ))
      atTop (𝓝 1) := by
  have h := (L0_div_k_tendsto.const_add 1).inv₀ (by norm_num : (1 + 0 : ℝ) ≠ 0)
  simp only [add_zero, inv_one] at h
  apply h.congr'
  filter_upwards [L0_tendsto.eventually_gt_atTop 0] with Y hL
  have hk : (0 : ℝ) < k Y (mu Y) := by
    have hkn : 0 < k Y (mu Y) := by unfold k; omega
    exact_mod_cast hkn
  push_cast
  field_simp [hk.ne']

/-- The actual rounded-down number of complete blocks
asymptotically loses no positions. -/
theorem block_count_k_div_ell_tendsto :
    Tendsto (fun Y => (blockCount Y : ℝ) * (k Y (mu Y) : ℝ) / ell Y)
      atTop (𝓝 1) := by
  have h := block_count_width_div_ell_tendsto.mul k_div_block_width_tendsto
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [L0_tendsto.eventually_gt_atTop 0] with Y hL
  have hp : (0 : ℝ) < ((k Y (mu Y) + L0 Y : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < k Y (mu Y) + L0 Y by omega)
  field_simp [hp.ne']
  <;> ring

theorem pivot_numerics_eventually :
    ∀ᶠ Y : ℝ in atTop,
      binaryWeight (L0 Y) + 2 * (2 * nu Y * sqrt (mu Y)) *
        binaryWeight (k Y (mu Y)) < 1 ∧
      2 * (2 * nu Y * sqrt (mu Y)) * binaryWeight (H0 Y) < 1 / 2 := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 2,
    mu_tendsto.eventually_gt_atTop 0, nu_tendsto.eventually_gt_atTop 0,
    L0_tendsto.eventually_ge_atTop 3,
    mu_div_lambda_tendsto.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))]
    with Y hlam hmu hnu hL hratio
  refine ⟨poisson_k_paper_numerics hmu hnu hL, ?_⟩
  have hnl : nu Y ≤ lambda Y := by
    have h := log_le_sub_one_of_pos (by linarith : 0 < lambda Y)
    change nu Y ≤ lambda Y - 1 at h
    linarith
  have hml : mu Y ≤ lambda Y ^ 2 := by
    have h := (div_lt_iff₀ (by linarith : 0 < lambda Y)).mp hratio
    nlinarith
  exact poisson_h0_paper_numerics (by linarith) hnl hml

#print axioms full_blocks_rate_bounds
#print axioms block_count_k_div_ell_tendsto
#print axioms pivot_numerics_eventually

end ExampleParameters
end LambertDigits.Foundations.Entropy
end
end ExampleScales_002

section ExampleScales_003

/-!
# The final gain calculation for the binary example

The averaged lower candidate count is multiplied by the actual Poisson
centrality rate and the established bit gain per pivot. Each individual
Poisson marginal on the arbitrary joint source suffices. The four concrete
asymptotic factors are then combined.
This does not yet construct a complete arithmetic framework instance.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Topology

namespace LambertDigits.Foundations.Entropy

/-- The mean gain under the actual common sources. Only the individual
Poisson marginals and a mean lower bound for the fixed candidate sets enter. -/
theorem poisson_pivot_gain_mean {I : Type} {Ω : Type*}
    [Fintype I] [DecidableEq I] {Q : ℕ} (hQ : 0 < Q)
    (p : Fin Q → Ω → ℝ) (hs : ∀ s, HasSum (p s) 1)
    (Z : Fin Q → Ω → I → ℕ) (K : Fin Q → Finset I)
    {μ ν C : ℝ} (hμ : 36 ≤ μ) (hν : 1 ≤ ν)
    (hZ : ∀ s, ∀ i ∈ K s, ∀ n,
      LambertDigits.Digits.Foundation.EntropyTransfer.weightedPushforward (p s) (fun ω => Z s ω i) n =
        LambertDigits.Digits.Foundation.PoissonCells.poissonWeight μ n)
    (hK : C ≤ (∑ s : Fin Q, ((K s).card : ℝ)) / (Q : ℝ)) :
    C * (1 - 1 / ν ^ 2) * logb 2 (sqrt μ / 6) ≤
      (∑ s : Fin Q, ∑' ω, p s ω *
        poissonPivotGain μ (retainedCount μ ν (K s) (Z s ω))) / (Q : ℝ) := by
  have hν0 : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  have hretain : 0 ≤ 1 - 1 / ν ^ 2 := by
    apply sub_nonneg.mpr
    apply (div_le_one (pow_pos hν0 2)).mpr
    nlinarith
  have hbit : 0 ≤ logb 2 (sqrt μ / 6) := by
    simpa only [poissonPivotGain, logb, Nat.cast_one, one_mul] using
      poisson_pivot_gain_nonneg hμ 1
  calc
    _ ≤ ((∑ s : Fin Q, ((K s).card : ℝ)) / (Q : ℝ)) *
        (1 - 1 / ν ^ 2) * logb 2 (sqrt μ / 6) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hretain) hbit
    _ = (∑ s : Fin Q, ((K s).card : ℝ) * (1 - 1 / ν ^ 2) *
        logb 2 (sqrt μ / 6)) / (Q : ℝ) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _
        (le_of_lt (by exact_mod_cast hQ : (0 : ℝ) < Q))
      apply Finset.sum_le_sum
      intro s _
      simpa only [logb] using
        poisson_pivot_gain_expectation (p s) (hs s) (Z s) hμ hν0 (K s) (hZ s)

namespace ExampleParameters

/-- Exactly the four factors of the paper: rough coverage, centrality,
complete block coverage, and actual bit yield per k positions. -/
def gainAssemblyFactor (Y : ℝ) : ℝ :=
  (1 - 1 / ((L0 Y : ℝ) * Roughness.rho (frameworkPrimes (D Y)))) *
    (1 - 1 / nu Y ^ 2) *
    ((blockCount Y : ℝ) * (k Y (mu Y) : ℝ) / ell Y) *
    (logb 2 (sqrt (mu Y) / 6) / (k Y (mu Y) : ℝ))

theorem central_loss_tendsto :
    Tendsto (fun Y => 1 / nu Y ^ 2) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp nu_tendsto).pow 2
  simpa only [Function.comp_def, one_div, inv_pow,
    zero_pow (by decide : (2 : ℕ) ≠ 0)] using h

/-- The actual candidate/Poisson/block/bit-rate product tends to one. -/
theorem gain_assembly_factor_tendsto :
    Tendsto gainAssemblyFactor atTop (𝓝 1) := by
  unfold gainAssemblyFactor
  have h := (((roughness_exception_tendsto.const_sub 1).mul
    (central_loss_tendsto.const_sub 1)).mul block_count_k_div_ell_tendsto).mul
      pivot_gain_div_k_tendsto
  simpa only [sub_zero, one_mul] using h

/-- The explicit error accepted by the frame vanishes. Its sign is not
assumed; the frame only requires convergence to zero. -/
theorem gain_assembly_error_tendsto :
    Tendsto (fun Y => 1 - gainAssemblyFactor Y) atTop (𝓝 0) := by
  simpa only [sub_self] using gain_assembly_factor_tendsto.const_sub 1

end ExampleParameters
end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.poisson_pivot_gain_mean
#print axioms LambertDigits.Foundations.Entropy.poisson_pivot_gain_mean
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.ExampleParameters.gain_assembly_factor_tendsto
#print axioms LambertDigits.Foundations.Entropy.ExampleParameters.gain_assembly_factor_tendsto
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.ExampleParameters.gain_assembly_error_tendsto
#print axioms LambertDigits.Foundations.Entropy.ExampleParameters.gain_assembly_error_tendsto
end
end ExampleScales_003

section ExampleScales_004

/-! # The actual framework modulus divides the previously checked auxiliary modulus

The modulus definitions are kept distinct. The quadratic divisibility
reserve gives the required divisibility; the size conditions
then follow monotonically from the existing limits.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Topology

namespace LambertDigits.Foundations.Entropy

theorem product_distinct_prime_divisor_dvd (P : Finset ℕ) {Q : ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hdvd : ∀ p ∈ P, p ∣ Q) :
    (∏ p ∈ P, p) ∣ Q := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hpP ih =>
    rw [prod_insert hpP]
    have hp : p.Prime := hprime p (mem_insert_self p P)
    have hP : ∀ q ∈ P, q.Prime := fun q hq => hprime q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ P, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (Nat.coprime_primes hp (hP q hq)).mpr
      intro he
      exact hpP (he.symm ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (mem_insert_self p P))
      (ih hP (fun q hq => hdvd q (mem_insert_of_mem hq)))

theorem framework_modulus_dvd_of_square_reserve {D Q : ℕ} (hD : 1 ≤ D)
    (hreserve : ∀ d : ℕ, 0 < d → d ≤ D ^ 2 → d ∣ Q) :
    frameworkModulus D ∣ Q := by
  have hL : LambertDigits.Arithmetic.Model.divisorModulus D ∣ Q := by
    apply LambertDigits.Arithmetic.Model.divisor_modulus_dvd
    intro d hd
    obtain ⟨hd0, hdD⟩ := mem_Icc.mp hd
    exact hreserve d hd0 (by nlinarith)
  have hprime : ∀ p ∈ frameworkPrimes D, p.Prime := framework_primes_prime D
  have hpdiv (p : ℕ) (hp : p ∈ frameworkPrimes D) : p ∣ Q / LambertDigits.Arithmetic.Model.divisorModulus D := by
    have hpP := hprime p hp
    have hpD : p ≤ D := by
      have hh := mem_range.mp (mem_filter.mp hp).1
      omega
    have hpQ : p ∣ Q := hreserve p hpP.pos (by nlinarith)
    have hLp : LambertDigits.Arithmetic.Model.divisorModulus D ∣ Q / p := by
      apply LambertDigits.Arithmetic.Model.divisor_modulus_dvd
      intro d hd
      obtain ⟨hd0, hdD⟩ := mem_Icc.mp hd
      apply (Nat.dvd_div_iff_mul_dvd hpQ).mpr
      exact hreserve (p * d) (Nat.mul_pos hpP.pos hd0) (by nlinarith)
    apply (Nat.dvd_div_iff_mul_dvd hL).mpr
    simpa only [mul_comm] using (Nat.dvd_div_iff_mul_dvd hpQ).mp hLp
  have hprod := product_distinct_prime_divisor_dvd (frameworkPrimes D) hprime hpdiv
  change LambertDigits.Arithmetic.Model.divisorModulus D * (∏ p ∈ frameworkPrimes D, p) ∣ Q
  exact (Nat.dvd_div_iff_mul_dvd hL).mp hprod

namespace ExampleParameters

theorem framework_modulus_dvd_parameter {Y : ℝ} (hlam : 1 ≤ lambda Y) (hnu : 1 ≤ nu Y) :
    frameworkModulus (D Y) ∣ LambertDigits.Arithmetic.Model.PaperParameter.Q Y :=
  framework_modulus_dvd_of_square_reserve
    (Nat.succ_le_of_lt (LambertDigits.Arithmetic.Model.PaperParameter.D_pos Y))
    (fun _ hd hbound => LambertDigits.Arithmetic.Model.PaperParameter.dvd_Q_of_le_D_sq hlam hnu hd hbound)

theorem framework_modulus_le_parameter {Y : ℝ} (hlam : 1 ≤ lambda Y) (hnu : 1 ≤ nu Y) :
    frameworkModulus (D Y) ≤ LambertDigits.Arithmetic.Model.PaperParameter.Q Y :=
  Nat.le_of_dvd (LambertDigits.Arithmetic.Model.PaperParameter.Q_pos Y) (framework_modulus_dvd_parameter hlam hnu)

/-- The actual modulus satisfies the sieve modulus side condition. -/
theorem framework_modulus_le_n_rpow (a : ℝ) (ha : 0 < a) :
    ∀ᶠ Y : ℝ in atTop, (frameworkModulus (D Y) : ℝ) ≤ N Y ^ a := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.eventually_Q_le_N_rpow a ha] with Y hlam hnu hQ
  have hsmall : (frameworkModulus (D Y) : ℝ) ≤ LambertDigits.Arithmetic.Model.PaperParameter.Q Y := by
    exact_mod_cast framework_modulus_le_parameter hlam hnu
  exact hsmall.trans hQ

theorem framework_modulus_div_n_tendsto :
    Tendsto (fun Y => (frameworkModulus (D Y) : ℝ) / N Y) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ LambertDigits.Arithmetic.Model.PaperParameter.Q_div_N_tendsto
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact div_nonneg (Nat.cast_nonneg _) (LambertDigits.Arithmetic.Model.PaperParameter.N_pos hY).le
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
      eventually_gt_atTop (0 : ℝ)] with Y hlam hnu hY
    exact div_le_div_of_nonneg_right (by exact_mod_cast framework_modulus_le_parameter hlam hnu)
      (LambertDigits.Arithmetic.Model.PaperParameter.N_pos hY).le

/-- Exactly the vanishing position error in the framework hypotheses. -/
theorem framework_modulus_plus_d_div_n_tendsto :
    Tendsto (fun Y => ((frameworkModulus (D Y) : ℝ) + D Y) / N Y) atTop (𝓝 0) := by
  simpa only [add_div, add_zero] using
    framework_modulus_div_n_tendsto.add LambertDigits.Arithmetic.Model.PaperParameter.D_div_N_tendsto

end ExampleParameters

#print axioms framework_modulus_dvd_of_square_reserve
#print axioms ExampleParameters.framework_modulus_plus_d_div_n_tendsto

end LambertDigits.Foundations.Entropy
end
end ExampleScales_004
