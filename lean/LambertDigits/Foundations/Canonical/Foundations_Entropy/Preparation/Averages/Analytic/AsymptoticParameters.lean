import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.ProgressionSample
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform large-cutoff parameters

The finite variance estimates require several inequalities involving the length
of a progression. Their common threshold depends on the fixed modulus and
cutoffs, but not on the residue class or the shift. This file supplies that
quantifier order for Proposition.
-/

open Filter Real
open scoped Topology

namespace LambertDigits.Averages

/-- A binary exponent covering the whole interval `[1,3N]`.
-/
noncomputable def binaryCutoff (N : ℝ) : ℕ := ⌈log (3 * N) / log 2⌉₊

/-- The binary cutoff dominates `3N`, including the harmless nonpositive range. -/
theorem le_two_pow_binaryCutoff (N : ℝ) : 3 * N ≤ (2 : ℝ) ^ binaryCutoff N := by
  apply le_pow_of_log_le (by norm_num)
  exact (div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mp (Nat.le_ceil _)

/-- Real powers of exponent less than one are negligible compared with `N`. -/
theorem tendsto_rpow_div_self {a : ℝ} (ha : a < 1) :
    Tendsto (fun N : ℝ => N ^ a / N) atTop (𝓝 0) := by
  apply (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  rw [neg_sub, rpow_sub hN, rpow_one]

/-- Logarithmic powers at the upper endpoint `3N` are negligible compared with `N`. -/
theorem tendsto_log_three_mul_pow_div (k : ℕ) :
    Tendsto (fun N : ℝ => log (3 * N) ^ k / N) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℝ => 3 * N) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 3)).mpr tendsto_id
  convert (tendsto_pow_log_div_mul_add_atTop (1 / 3) 0 k (by norm_num)).comp ht using 1
  funext N
  congr 1
  ring

/-- A convenient continuous majorant for the square of the binary cutoff. -/
theorem tendsto_binaryCutoff_majorant :
    Tendsto (fun N : ℝ => (log (3 * N) / log 2 + 1) ^ 2 / N) atTop (𝓝 0) := by
  have h₂ := (tendsto_log_three_mul_pow_div 2).div_const (log 2 ^ 2)
  have h₁ := (tendsto_log_three_mul_pow_div 1).const_mul (2 / log 2)
  have h₀ : Tendsto (fun N : ℝ => 1 / N) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  convert (h₂.add h₁).add h₀ using 1
  · funext N
    simp only [pow_one]
    ring
  · simp

/-- The square of the integer binary cutoff is `o(N)`.
-/
theorem tendsto_binaryCutoff_sq_div :
    Tendsto (fun N : ℝ => (binaryCutoff N : ℝ) ^ 2 / N) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ tendsto_binaryCutoff_majorant
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
    have hlog : 0 ≤ log (3 * N) / log 2 :=
      div_nonneg (log_nonneg (by linarith)) (log_nonneg (by norm_num))
    have hceil : (binaryCutoff N : ℝ) ≤ log (3 * N) / log 2 + 1 :=
      (Nat.ceil_lt_add_one hlog).le
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hceil 2) (by linarith)

/-- The `3/4` moment error is negligible at the progression scale. -/
theorem tendsto_three_mul_rpow_div :
    Tendsto (fun N : ℝ => (3 * N) ^ (3 / 4 : ℝ) / N) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_div_self (a := (3 / 4 : ℝ)) (by norm_num)).const_mul
    ((3 : ℝ) ^ (3 / 4 : ℝ))
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
  rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hN]
  ring

/-- The prime cutoff lies below the square root of every admissible length,
with a threshold independent of the residue class.
-/
theorem eventually_primeCutoff_le_sqrt {L : ℕ} (hL : 0 < L) {u : ℝ} (hu : 10 ≤ u) :
    ∀ᶠ N : ℝ in atTop, ∀ J : ℝ, N / (2 * L) ≤ J → N ^ (1 / u) ≤ sqrt J := by
  have h2L : (0 : ℝ) < 2 * L := by positivity
  have hexp : 2 / u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have ht := (tendsto_rpow_div_self hexp).const_mul (2 * L : ℝ)
  simp only [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with N hN hsmall
  intro J hJ
  apply le_sqrt_of_sq_le
  have hsmall' : 2 * L * N ^ (2 / u) < N := by
    apply (div_lt_one hN).mp
    simpa only [mul_div_assoc] using hsmall
  have hpow : (N ^ (1 / u)) ^ 2 = N ^ (2 / u) := by
    rw [← rpow_mul_natCast hN.le]
    congr 1
    norm_num
    ring
  rw [hpow]
  exact ((lt_div_iff₀ h2L).mpr (by nlinarith)).le.trans hJ

/-- Four large prime factors cannot fit below `3N` for large `N`, uniformly
for every progression length at least `N/(2L)`.
-/
theorem eventually_three_mul_lt_sq_length {L : ℕ} (hL : 0 < L) :
    ∀ᶠ N : ℝ in atTop, ∀ J : ℝ, N / (2 * L) ≤ J → 3 * N < J ^ 2 := by
  have h2L : (0 : ℝ) < 2 * L := by positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_gt_atTop (12 * (L : ℝ) ^ 2)] with N hN hlarge
  intro J hJ
  have hsq : 3 * N < (N / (2 * L)) ^ 2 := by
    rw [div_pow]
    apply (lt_div_iff₀ (sq_pos_of_pos h2L)).mpr
    nlinarith
  exact hsq.trans_le (pow_le_pow_left₀ (by positivity) hJ 2)

/-- The higher-prime-power error is eventually at most one, with a common
threshold for all admissible progression lengths.
-/
theorem eventually_higherPower_error_le {L : ℕ} (hL : 0 < L) :
    ∀ᶠ N : ℝ in atTop, ∀ J : ℝ, N / (2 * L) ≤ J →
      (3 * N) ^ (3 / 4 : ℝ) / J ≤ 1 := by
  have h2L : (0 : ℝ) < 2 * L := by positivity
  have ht := tendsto_three_mul_rpow_div.const_mul (2 * L : ℝ)
  simp only [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with N hN hsmall
  intro J hJ
  have hJpos : 0 < J := (div_pos hN h2L).trans_le hJ
  apply (div_le_one hJpos).mpr
  have hsmall' : 2 * L * (3 * N) ^ (3 / 4 : ℝ) < N := by
    apply (div_lt_one hN).mp
    simpa only [mul_div_assoc] using hsmall
  exact ((lt_div_iff₀ h2L).mpr (by nlinarith)).le.trans hJ

/-- The valuation rounding error is eventually at most one, for every length
above the common progression lower bound.
-/
theorem eventually_valuation_error_le {L : ℕ} (hL : 0 < L) (D : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ J : ℝ, N / (2 * L) ≤ J →
      ((D : ℝ) + 4 * D ^ 2) * (binaryCutoff N : ℝ) ^ 2 / J ≤ 1 := by
  have h2L : (0 : ℝ) < 2 * L := by positivity
  have ht := tendsto_binaryCutoff_sq_div.const_mul
    (2 * L * ((D : ℝ) + 4 * D ^ 2))
  simp only [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with N hN hsmall
  intro J hJ
  have hJpos : 0 < J := (div_pos hN h2L).trans_le hJ
  apply (div_le_one hJpos).mpr
  have hsmall' : 2 * L * (((D : ℝ) + 4 * D ^ 2) *
      (binaryCutoff N : ℝ) ^ 2) < N := by
    apply (div_lt_one hN).mp
    simpa only [mul_div_assoc, mul_assoc] using hsmall
  exact ((lt_div_iff₀ h2L).mpr (by nlinarith)).le.trans hJ

/-- All large-`N` hypotheses of the finite variance theorem hold at one common
threshold, uniformly over every length at least `N/(2L)`.
-/
theorem eventually_variance_parameters {L : ℕ} (hL : 0 < L) (D : ℕ)
    {u : ℝ} (hu : 10 ≤ u) :
    ∀ᶠ N : ℝ in atTop, 2 * (L : ℝ) ≤ N ∧ 2 ≤ N ∧
      ∀ J : ℝ, N / (2 * L) ≤ J →
        2 ≤ N ^ (1 / u) ∧ N ^ (1 / u) ≤ sqrt J ∧ 3 * N < J ^ 2 ∧
          (3 * N) ^ (3 / 4 : ℝ) / J ≤ 1 ∧
          ((D : ℝ) + 4 * D ^ 2) * (binaryCutoff N : ℝ) ^ 2 / J ≤ 1 ∧
          3 * N ≤ (2 : ℝ) ^ binaryCutoff N := by
  have hy := (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / u)).eventually
    (eventually_ge_atTop (2 : ℝ))
  filter_upwards [eventually_ge_atTop (2 * (L : ℝ)), eventually_ge_atTop (2 : ℝ), hy,
    eventually_primeCutoff_le_sqrt hL hu, eventually_three_mul_lt_sq_length hL,
    eventually_higherPower_error_le hL, eventually_valuation_error_le hL D]
    with N hNL hN hy hband hlarge hpower hval
  exact ⟨hNL, hN, fun J hJ =>
    ⟨hy, hband J hJ, hlarge J hJ, hpower J hJ, hval J hJ, le_two_pow_binaryCutoff N⟩⟩

/-- The shifts in Proposition stay positive and below `3N`, uniformly in
the residue and in every `1 ≤ r ≤ sqrt N/10`.
-/
theorem progression_shift_bounds {N : ℝ} {L : ℕ} (hL : 0 < L) (hN : 2 ≤ N)
    (s r : ℤ) (hr : 1 ≤ r) (hrN : (r : ℝ) ≤ sqrt N / 10)
    {k : ℤ} (hk : k ∈ progressionIndices N L s) :
    0 < (L : ℤ) * k + s + r ∧ (((L : ℤ) * k + s + r).natAbs : ℝ) ≤ 3 * N := by
  have hk' := (mem_progressionIndices_iff hL s k).mp hk
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hsqrt : sqrt N ≤ N := (sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
  have hpos : (0 : ℝ) < (L : ℝ) * k + s + r := by linarith [hk'.1]
  have hbound : (L : ℝ) * k + s + r ≤ 3 * N := by linarith [hk'.2]
  refine ⟨by exact_mod_cast hpos, ?_⟩
  rw [Nat.cast_natAbs]
  push_cast
  rwa [abs_of_pos hpos]

end LambertDigits.Averages
