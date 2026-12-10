import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The uniform analytic error calculation in the appendix to Lemma

This module concerns only the stated
three-term error majorant. It establishes neither the sieve lemma
nor the other large-ξ side conditions of its application.

The real scale thresholds are independent of ξ as long as
2 ≤ ξ ≤ 2 log log N. Both variable powers are explicitly defined
as real powers.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Arithmetic.Model

/-- The full majorant from the proof of the independent model. -/
def modelErrorAppendix (N ξ : ℝ) : ℝ :=
  2 * Real.exp (-(ξ ^ 3)) +
    3 * Real.rpow N (-1 / 8) * Real.rpow (2 * Real.log N) (2 * ξ ^ 3 + 1) +
      2 * ξ ^ 6 / (ξ ^ 12 - 1)

theorem model_error_four_div_six_le {ξ : ℝ} (hξ : 2 ≤ ξ) :
    4 / ξ ^ 6 ≤ 1 / ξ ^ 4 := by
  have hξ0 : 0 < ξ := by linarith
  have hs : 4 ≤ ξ ^ 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hs (pow_nonneg hξ0.le 4)
  apply (div_le_div_iff₀ (pow_pos hξ0 6) (pow_pos hξ0 4)).mpr
  nlinarith

/-- The first appendix term needs only ξ≥2 for this calculation. -/
theorem model_error_first_term_le {ξ : ℝ} (hξ : 2 ≤ ξ) :
    2 * Real.exp (-(ξ ^ 3)) ≤ 1 / ξ ^ 4 := by
  have hξ0 : 0 < ξ := by linarith
  have he := Real.pow_div_factorial_le_exp (ξ ^ 3) (pow_nonneg hξ0.le 3) 2
  norm_num [← pow_mul] at he
  have hs : 4 ≤ ξ ^ 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hs (pow_nonneg hξ0.le 4)
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hξ0 4)).mpr
  nlinarith

/-- The denominator of the third term is positive in the range used. -/
theorem model_error_third_term_le {ξ : ℝ} (hξ : 2 ≤ ξ) :
    2 * ξ ^ 6 / (ξ ^ 12 - 1) ≤ 1 / ξ ^ 4 := by
  have hξ0 : 0 < ξ := by linarith
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hξ 12
  norm_num at hp
  have hden : ξ ^ 12 / 2 ≤ ξ ^ 12 - 1 := by linarith
  calc
    2 * ξ ^ 6 / (ξ ^ 12 - 1) ≤ 2 * ξ ^ 6 / (ξ ^ 12 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 4 / ξ ^ 6 := by
      field_simp [hξ0.ne']
      ring
    _ ≤ 1 / ξ ^ 4 := model_error_four_div_six_le hξ

/-- The variable logarithm exponent has a majorant independent of ξ
    whenever ξ≤2 log u. -/
theorem model_error_log_exponent_le {u ξ : ℝ} (hu : 0 < u)
    (hlog : 1 ≤ Real.log u) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 2 * Real.log u) :
    (2 * ξ ^ 3 + 1) * Real.log (2 * u) ≤ 34 * Real.log u ^ 4 := by
  have hL0 : 0 ≤ Real.log u := by linarith
  have hpow := pow_le_pow_left₀ hξ0 hξ 3
  have hLpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog 3
  norm_num at hLpow
  have hcoef : 2 * ξ ^ 3 + 1 ≤ 17 * Real.log u ^ 3 := by nlinarith
  have hlog2 : Real.log (2 : ℝ) ≤ Real.log u := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hprod : Real.log (2 * u) ≤ 2 * Real.log u := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hu.ne']
    linarith
  calc
    _ ≤ (2 * ξ ^ 3 + 1) * (2 * Real.log u) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ (17 * Real.log u ^ 3) * (2 * Real.log u) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = _ := by ring

/-- A finite upper bound for the middle appendix term. -/
theorem model_error_middle_term_le_exp {N ξ : ℝ} (hN : 0 < N)
    (hu : 0 < Real.log N) (hlog : 1 ≤ Real.log (Real.log N))
    (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 2 * Real.log (Real.log N))
    (hdom : 34 * Real.log (Real.log N) ^ 4 ≤ Real.log N / 16) :
    3 * Real.rpow N (-1 / 8) * Real.rpow (2 * Real.log N) (2 * ξ ^ 3 + 1) ≤
      3 * Real.exp (-(Real.log N / 16)) := by
  have hh := model_error_log_exponent_le hu hlog hξ0 hξ
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_def_of_pos hN,
    Real.rpow_def_of_pos (by positivity : 0 < 2 * Real.log N),
    mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  nlinarith

theorem model_error_log_quarter_tendsto :
    Tendsto (fun u : ℝ => Real.log u ^ 4 / u) atTop (𝓝 0) := by
  simpa only [one_mul, add_zero] using
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero

theorem model_error_polynomial_exp_tendsto :
    Tendsto (fun u : ℝ => 48 * u ^ 4 * Real.exp (-(u / 16))) atTop (𝓝 0) := by
  have hscale : Tendsto (fun u : ℝ => u / 16) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 16) tendsto_id
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hscale
  have hm := h.const_mul (48 * (16 : ℝ) ^ 4)
  simp only [mul_zero] at hm
  exact hm.congr (fun u => by dsimp only [Function.comp_def]; ring)

/-- A single N threshold applies to all allowed ξ growing with N. -/
theorem model_error_middle_term_uniform :
    ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ ξ : ℝ,
      2 ≤ ξ → ξ ≤ 2 * Real.log (Real.log N) →
        3 * Real.rpow N (-1 / 8) * Real.rpow (2 * Real.log N) (2 * ξ ^ 3 + 1) ≤
          1 / ξ ^ 4 := by
  have hsmall := (model_error_log_quarter_tendsto.comp Real.tendsto_log_atTop).eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 544))
  have htail := (model_error_polynomial_exp_tendsto.comp Real.tendsto_log_atTop).eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hready : ∀ᶠ N : ℝ in atTop, ∀ ξ : ℝ,
      2 ≤ ξ → ξ ≤ 2 * Real.log (Real.log N) →
        3 * Real.rpow N (-1 / 8) * Real.rpow (2 * Real.log N) (2 * ξ ^ 3 + 1) ≤
          1 / ξ ^ 4 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      Real.tendsto_log_atTop.eventually_gt_atTop 0,
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
      hsmall, htail] with N hN hu hlog hsmallN htailN
    dsimp only [Function.comp_def] at hlog hsmallN htailN
    intro ξ hξ hξup
    have hξ0 : 0 < ξ := by linarith
    have hsmall' := (div_le_iff₀ hu).mp hsmallN
    have hdom : 34 * Real.log (Real.log N) ^ 4 ≤ Real.log N / 16 := by
      nlinarith
    have hξu : ξ ≤ 2 * Real.log N :=
      hξup.trans (mul_le_mul_of_nonneg_left (Real.log_le_self hu.le) (by norm_num))
    have hpow := pow_le_pow_left₀ hξ0.le hξu 4
    have hpow' : ξ ^ 4 ≤ 16 * Real.log N ^ 4 := by nlinarith
    have hweighted := mul_le_mul_of_nonneg_right hpow'
      (by positivity : 0 ≤ 3 * Real.exp (-(Real.log N / 16)))
    calc
      _ ≤ 3 * Real.exp (-(Real.log N / 16)) :=
        model_error_middle_term_le_exp hN hu hlog hξ0.le hξup hdom
      _ ≤ 1 / ξ ^ 4 := by
        apply (le_div_iff₀ (pow_pos hξ0 4)).mpr
        nlinarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hready
  exact ⟨max 2 N₁, le_max_left _ _, fun N hN => hN₁ N ((le_max_right _ _).trans hN)⟩

/-- The purely analytic majorant is uniformly at most 3/ξ⁴.
    This theorem makes no assertion about validity of the sieve model. -/
theorem model_error_uniform_threshold :
    ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ ξ : ℝ,
      2 ≤ ξ → ξ ≤ 2 * Real.log (Real.log N) →
        modelErrorAppendix N ξ ≤ 3 / ξ ^ 4 := by
  obtain ⟨N₀, hN₀, hmitte⟩ := model_error_middle_term_uniform
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN ξ hξ hξup
  have h1 := model_error_first_term_le hξ
  have h2 := hmitte N hN ξ hξ hξup
  have h3 := model_error_third_term_le hξ
  unfold modelErrorAppendix
  calc
    _ ≤ 1 / ξ ^ 4 + 1 / ξ ^ 4 + 1 / ξ ^ 4 := add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

/-- The literal constant 4 of Lemma follows immediately.
-/
theorem model_error_uniform_threshold_four :
    ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ ξ : ℝ,
      2 ≤ ξ → ξ ≤ 2 * Real.log (Real.log N) →
        modelErrorAppendix N ξ ≤ 4 / ξ ^ 4 := by
  obtain ⟨N₀, hN₀, hbound⟩ := model_error_uniform_threshold
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN ξ hξ hξup
  exact (hbound N hN ξ hξ hξup).trans
    (div_le_div_of_nonneg_right (by norm_num) (by positivity))

/-- The uniform two-parameter theorem may be applied along arbitrary
    admissible real scales. The concrete choice ξ=λ(Y) is a specialization
    of this theorem, not an additional model assumption. -/
theorem model_error_scales_threshold (N ξ : ℝ → ℝ)
    (hN : Tendsto N atTop atTop) (hξ : Tendsto ξ atTop atTop)
    (hober : ∀ᶠ Y : ℝ in atTop, ξ Y ≤ 2 * Real.log (Real.log (N Y))) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      modelErrorAppendix (N Y) (ξ Y) ≤ 3 / (ξ Y) ^ 4 := by
  obtain ⟨N₀, _, hbound⟩ := model_error_uniform_threshold
  have hready : ∀ᶠ Y : ℝ in atTop,
      modelErrorAppendix (N Y) (ξ Y) ≤ 3 / (ξ Y) ^ 4 := by
    filter_upwards [hN.eventually_ge_atTop N₀, hξ.eventually_ge_atTop 2, hober]
      with Y hNY hξY hrelation
    exact hbound (N Y) hNY (ξ Y) hξY hrelation
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp hready
  exact ⟨max 1 Y₁, le_max_left _ _, fun Y hY => hY₁ Y ((le_max_right _ _).trans hY)⟩

#print axioms model_error_first_term_le
#print axioms model_error_third_term_le
#print axioms model_error_middle_term_uniform
#print axioms model_error_uniform_threshold
#print axioms model_error_uniform_threshold_four
#print axioms model_error_scales_threshold

end LambertDigits.Arithmetic.Model
