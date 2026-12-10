import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The elementary cubic maximum of the Vinogradov exponent -/

noncomputable section

namespace LambertDigits.Primes.ShortSums

/-- A coarse absolute constant suffices; no optimization of the maximum is needed. -/
theorem cubic_maximum {η v T c : ℝ}
    (hη : 0 ≤ η) (hv : 0 ≤ v) (hT : 0 < T) (hc : 0 < c) :
    η * v - c * v ^ (3 : ℕ) / T ^ (2 : ℕ) ≤
      (1 + 1 / c) * η ^ (3 / 2 : ℝ) * T := by
  by_cases hz : η = 0
  · subst η
    have hterm : 0 ≤ c * v ^ (3 : ℕ) / T ^ (2 : ℕ) := by positivity
    simpa using neg_nonpos.mpr hterm
  have hηpos : 0 < η := lt_of_le_of_ne hη (Ne.symm hz)
  let B : ℝ := 1 + 1 / c
  have hB : 0 < B := by dsimp [B]; positivity
  have hsqrt : 0 < Real.sqrt η := Real.sqrt_pos.mpr hηpos
  have hηsqrt : η * Real.sqrt η = η ^ (3 / 2 : ℝ) := by
    calc
      _ = η ^ (1 : ℝ) * η ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = η ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hηpos _ _).symm
      _ = _ := by norm_num
  by_cases hsmall : v ≤ B * Real.sqrt η * T
  · have hterm : 0 ≤ c * v ^ (3 : ℕ) / T ^ (2 : ℕ) := by positivity
    calc
      _ ≤ η * v := sub_le_self _ hterm
      _ ≤ η * (B * Real.sqrt η * T) := mul_le_mul_of_nonneg_left hsmall hη
      _ = (1 + 1 / c) * η ^ (3 / 2 : ℝ) * T := by
        rw [← hηsqrt]
        dsimp [B]
        ring
  have hlarge : B * Real.sqrt η * T ≤ v := le_of_lt (lt_of_not_ge hsmall)
  have hBsq : 1 ≤ c * B ^ (2 : ℕ) := by
    have heq : c * B ^ (2 : ℕ) = c + 2 + 1 / c := by
      dsimp [B]
      field_simp
      ring
    rw [heq]
    have hinv : 0 < 1 / c := by positivity
    linarith
  have hsq : (B * Real.sqrt η * T) ^ (2 : ℕ) ≤ v ^ (2 : ℕ) :=
    (sq_le_sq₀ (by positivity) hv).mpr hlarge
  have hcv : η * T ^ (2 : ℕ) ≤ c * v ^ (2 : ℕ) := by
    calc
      _ = 1 * (η * T ^ (2 : ℕ)) := by ring
      _ ≤ (c * B ^ (2 : ℕ)) * (η * T ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_right hBsq (by positivity)
      _ = c * (B * Real.sqrt η * T) ^ (2 : ℕ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hη]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq hc.le
  have hdom : η * v ≤ c * v ^ (3 : ℕ) / T ^ (2 : ℕ) := by
    apply (le_div_iff₀ (sq_pos_of_pos hT)).mpr
    calc
      _ = v * (η * T ^ (2 : ℕ)) := by ring
      _ ≤ v * (c * v ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left hcv hv
      _ = _ := by ring
  have hright : 0 ≤ (1 + 1 / c) * η ^ (3 / 2 : ℝ) * T := by positivity
  linarith

#print axioms cubic_maximum

end LambertDigits.Primes.ShortSums
