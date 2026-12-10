import LambertDigits.NumberFields.Binary.TwistedIdeals.ClassWeightedSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The uniform error for the actual weighted count in each ideal class -/
noncomputable section
open Finset NumberField Module
open scoped Classical nonZeroDivisors
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]

/-- The actual codimension-one lattice exponent. -/
def idealBoundaryExponent : ℝ := 1 - (finrank ℚ K : ℝ)⁻¹

theorem idealBoundaryExponent_nonneg : 0 ≤ idealBoundaryExponent K := by
  have hd : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hd)

theorem idealBoundaryExponent_lt_one : idealBoundaryExponent K < 1 := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  exact sub_lt_self _ (inv_pos.mpr hd)

variable (J : (Ideal (𝓞 K))⁰)

/-- The actual radius whose norm cutoff is the ideal norm times N. -/
def idealNormRadius (N : ℕ) : ℝ :=
  ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) * N) ^ ((finrank ℚ K : ℝ)⁻¹)

theorem idealNormRadius_pos {N : ℕ} (hN : 0 < N) : 0 < idealNormRadius K J N := by
  apply Real.rpow_pos_of_pos
  exact mul_pos (by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors J) (by exact_mod_cast hN)

theorem idealNormRadius_pow (N : ℕ) :
    idealNormRadius K J N ^ finrank ℚ K = (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) * N :=
  Real.rpow_inv_natCast_pow (by positivity) (Module.finrank_pos (R := ℚ) (M := K)).ne'

theorem idealNormRadius_boundary_pow (N : ℕ) :
    idealNormRadius K J N ^ (finrank ℚ K - 1) =
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ^ idealBoundaryExponent K * (N : ℝ) ^ idealBoundaryExponent K := by
  have hd : (finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have he : (finrank ℚ K : ℝ)⁻¹ * ((finrank ℚ K - 1 : ℕ) : ℝ) = idealBoundaryExponent K := by
    rw [Nat.cast_sub (Module.finrank_pos (R := ℚ) (M := K)), Nat.cast_one, idealBoundaryExponent]
    field_simp <;> ring
  rw [idealNormRadius, ← Real.rpow_mul_natCast (by positivity), he, Real.mul_rpow (by positivity) (by positivity)]

/-- The genuine linear coefficient after division by the torsion multiplicity. -/
def inverseClassMainCoefficient (q : ℕ) (χ : ZMod q → ℝ) : ℝ :=
  idealConeMainCoefficient K J q χ * Ideal.absNorm (J : Ideal (𝓞 K)) /
    NumberField.Units.torsionOrder K

/-- The complete actual class count satisfies the uniform error
`C_J (q^d + q N^(1−1/d))`, with its genuine linear main term. -/
theorem inverseClassWeightedSum_with_main_term :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 0 < q → ∀ χ : ZMod q → ℝ,
      (∀ z, |χ z| ≤ 1) → ∀ N : ℕ, 0 < N →
      |inverseClassWeightedSum K J q χ N - inverseClassMainCoefficient K J q χ * N| ≤
        C * ((q : ℝ) ^ finrank ℚ K + q * (N : ℝ) ^ idealBoundaryExponent K) := by
  obtain ⟨C, hC, h⟩ := idealConeSum_with_main_term K J
  let b := Ideal.absNorm (J : Ideal (𝓞 K))
  let ω := NumberField.Units.torsionOrder K
  have hω : (0 : ℝ) < ω := by exact_mod_cast NumberField.Units.torsionOrder_pos K
  let B : ℝ := (b : ℝ) ^ idealBoundaryExponent K
  have hB : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  refine ⟨C * (1 + B) / ω, by positivity, ?_⟩
  intro q hq χ hχ N hN
  have he := h q hq χ hχ (idealNormRadius K J N) (idealNormRadius_pos K J hN)
  rw [idealConeSum_eq_torsion_classSum K J q χ N (idealNormRadius_pos K J hN) (idealNormRadius_pow K J N),
    idealNormRadius_pow, idealNormRadius_boundary_pow] at he
  have hm : idealConeMainCoefficient K J q χ * ((b : ℝ) * N) =
      (ω : ℝ) * (inverseClassMainCoefficient K J q χ * N) := by
    dsimp [inverseClassMainCoefficient, b, ω]
    field_simp [NumberField.Units.torsionOrder_ne_zero K] <;> ring
  change |(ω : ℝ) * inverseClassWeightedSum K J q χ N - idealConeMainCoefficient K J q χ * ((b : ℝ) * N)| ≤
    C * ((q : ℝ) ^ finrank ℚ K + q * (B * (N : ℝ) ^ idealBoundaryExponent K)) at he
  rw [hm, ← mul_sub, abs_mul, abs_of_pos hω] at he
  apply (mul_le_mul_iff_of_pos_left hω).mp
  refine he.trans ?_
  have hc : (ω : ℝ) * (C * (1 + B) / ω *
      ((q : ℝ) ^ finrank ℚ K + q * (N : ℝ) ^ idealBoundaryExponent K)) =
      C * (1 + B) * ((q : ℝ) ^ finrank ℚ K + q * (N : ℝ) ^ idealBoundaryExponent K) := by
    field_simp <;> ring
  rw [hc]
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC
  have hqpow : 0 ≤ (q : ℝ) ^ finrank ℚ K := by positivity
  have hnpow : 0 ≤ (N : ℝ) ^ idealBoundaryExponent K := by positivity
  nlinarith [mul_nonneg hB hqpow, mul_nonneg (show (0 : ℝ) ≤ q by positivity) hnpow]

end LambertDigits.NumberFields.Binary.TwistedIdeals
