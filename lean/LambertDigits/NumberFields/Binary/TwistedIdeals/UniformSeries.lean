import LambertDigits.NumberFields.Binary.TwistedIdeals.AbelCutoff
import LambertDigits.NumberFields.Binary.TwistedIdeals.ZeroMainTerm
import LambertDigits.NumberFields.Binary.TwistedIdeals.LinearMajorant

/-! # A uniform logarithmic upper bound for the actual twisted ideal series -/
noncomputable section
open LambertDigits.Applications.Classical Finset
open scoped Classical
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Qualitative bound: the actual L-series is at most
`C_K(1+log q)` throughout `1<s≤2`, uniformly in the quadratic character.
The fixed linear ideal-counting majorant sharpens the divisor-function bound.
-/
theorem twistedCoefficient_LSeries_uniform_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ q : ℕ, ∀ hq : NeZero q,
      ∀ χ : DirichletCharacter ℂ q, χ.IsQuadratic → χ ≠ 1 →
      (¬ Nonempty (quadraticCharacterField q χ →ₐ[ℚ] K)) →
      ∀ s : ℝ, 1 < s → s ≤ 2 →
      ‖LSeries (twistedCoefficient K χ) s‖ ≤ B * (1 + Real.log q) := by
  obtain ⟨D, hD, hlin⟩ := twistedCoefficient_prefix_linear_bound K
  obtain ⟨C, hC, htail⟩ := twistedIdealPrefix_uniform_bound K
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  let B := 2 * (D * d + C * (1 + d) + 1)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [mul_nonneg hD hd.le, mul_nonneg hC (by linarith : 0 ≤ 1 + d)]
  refine ⟨B, hB, ?_⟩
  intro q hq χ hχ hnon hnot s hs hs2
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hq1
  have hX : (1 : ℝ) ≤ (q : ℝ) ^ Module.finrank ℚ K := one_le_pow₀ hq1
  have hX0 : (0 : ℝ) < (q : ℝ) ^ Module.finrank ℚ K := pow_pos hq0 _
  have hrpow : ((q : ℝ) ^ Module.finrank ℚ K) ^ (idealBoundaryExponent K - 1) = (q : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast_mul hq0.le]
    have he : (Module.finrank ℚ K : ℝ) * (idealBoundaryExponent K - 1) = -1 := by
      unfold idealBoundaryExponent
      have hdn : (Module.finrank ℚ K : ℝ) ≠ 0 := hd.ne'
      field_simp [hdn]
      <;> ring
    rw [he, Real.rpow_neg_one]
  have hrden : 1 - idealBoundaryExponent K = d⁻¹ := by unfold idealBoundaryExponent d; ring
  have hb := LSeries_norm_le_cutoff (twistedCoefficient K χ) hD hC
    (pow_nonneg hq0.le _) hq0.le (idealBoundaryExponent_nonneg K) (idealBoundaryExponent_lt_one K)
    hX hs hs2 (hlin q χ) (fun N hN => by
      rw [twistedCoefficient_prefix K χ hχ, Complex.norm_real, Real.norm_eq_abs]
      exact htail q hq χ hχ hnon hnot N hN)
    (twistedCoefficient_LSeriesSummable K χ hχ hs)
  rw [hrpow, hrden, div_self hX0.ne', mul_inv_cancel₀ hq0.ne', one_div, inv_inv, Real.log_pow] at hb
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  apply hb.trans
  change 2 * (D * (d * Real.log (q : ℝ)) + C * (1 + d)) ≤
    (2 * (D * d + C * (1 + d) + 1)) * (1 + Real.log (q : ℝ))
  nlinarith [mul_nonneg hD hd.le,
    mul_nonneg (mul_nonneg hC (by linarith : 0 ≤ 1 + d)) hlog]

theorem twistedRealSeries_uniform_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ q : ℕ, ∀ hq : NeZero q,
      ∀ χ : DirichletCharacter ℂ q, χ.IsQuadratic → χ ≠ 1 →
      (¬ Nonempty (quadraticCharacterField q χ →ₐ[ℚ] K)) →
      ∀ s : ℝ, 1 < s → s ≤ 2 →
      twistedRealSeries K χ s ≤ B * (1 + Real.log q) := by
  obtain ⟨B, hB, h⟩ := twistedCoefficient_LSeries_uniform_bound K
  refine ⟨B, hB, ?_⟩
  intro q hq χ hχ hnon hnot s hs hs2
  have hh := h q hq χ hχ hnon hnot s hs hs2
  rwa [← twistedRealSeries_eq_LSeries K χ hχ s, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (twistedRealSeries_pos K χ hχ hs)] at hh

end LambertDigits.NumberFields.Binary.TwistedIdeals
