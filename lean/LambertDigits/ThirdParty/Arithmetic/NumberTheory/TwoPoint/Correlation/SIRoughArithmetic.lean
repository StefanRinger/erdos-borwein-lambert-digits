/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Numerical terms in the weighted short-interval rough-sum step
-/

namespace LambertDigits.Correlation.Construction

lemma si_rough_fourier_power_ratio {L : ℝ} (hL : 0 < L) :
    L ^ (-49 / 50 : ℝ) * L ^ (-98 / 25 : ℝ) /
        (L ^ (-21 / 20 : ℝ)) ^ (4 : ℕ) = L ^ (-7 / 10 : ℝ) := by
  have hp : (L ^ (-21 / 20 : ℝ)) ^ (4 : ℕ) = L ^ ((-21 / 20 : ℝ) * 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num
  rw [hp, ← Real.rpow_add hL, ← Real.rpow_sub hL]
  norm_num

lemma si_rough_si_power {L : ℝ} (hL : 0 < L) :
    L ^ (-7 / 10 : ℝ) * L ^ (-4 / 5 : ℝ) = L ^ (-3 / 2 : ℝ) := by
  rw [← Real.rpow_add hL]
  norm_num

lemma si_rough_high_left_identity (D N : ℕ) (hD : 0 < D) (hN : 0 < N)
    (r L U V B : ℝ) (hL : 0 < L) :
    (((U * L ^ (-49 / 50 : ℝ)) * (r * D) *
        (B * N * D * L ^ (-4 / 5 : ℝ)) / (L ^ (-21 / 20 : ℝ)) ^ (4 : ℕ)) *
        (V / D * L ^ (-98 / 25 : ℝ))) / ((N : ℝ) * D) =
      r * U * V * B * L ^ (-3 / 2 : ℝ) := by
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hp : L ^ (-21 / 20 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  calc
    _ = r * U * V * B *
        ((L ^ (-49 / 50 : ℝ) * L ^ (-98 / 25 : ℝ) /
          (L ^ (-21 / 20 : ℝ)) ^ (4 : ℕ)) * L ^ (-4 / 5 : ℝ)) := by
      field_simp [hDr, hNr, hp] <;> ring
    _ = _ := by rw [si_rough_fourier_power_ratio hL, si_rough_si_power hL]

lemma si_rough_high_right_identity (D N : ℕ) (hD : 0 < D) (hN : 0 < N)
    (r L U V B : ℝ) (hL : 0 < L) :
    (((U * L ^ (-49 / 50 : ℝ)) * D *
        (r * (B * N * D * L ^ (-4 / 5 : ℝ)) + r ^ 2 * (D : ℝ) ^ 2) /
          (L ^ (-21 / 20 : ℝ)) ^ (4 : ℕ)) *
        (V / D * L ^ (-98 / 25 : ℝ))) / ((N : ℝ) * D) =
      r * U * V * B * L ^ (-3 / 2 : ℝ) +
        U * V * r ^ 2 * ((D : ℝ) / N) * L ^ (-7 / 10 : ℝ) := by
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hp : L ^ (-21 / 20 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  calc
    _ = U * V * (L ^ (-49 / 50 : ℝ) * L ^ (-98 / 25 : ℝ) /
        (L ^ (-21 / 20 : ℝ)) ^ (4 : ℕ)) *
          (r * B * L ^ (-4 / 5 : ℝ) + r ^ 2 * ((D : ℝ) / N)) := by
      field_simp [hDr, hNr, hp] <;> ring
    _ = r * U * V * B * (L ^ (-7 / 10 : ℝ) * L ^ (-4 / 5 : ℝ)) +
        U * V * r ^ 2 * ((D : ℝ) / N) * L ^ (-7 / 10 : ℝ) := by
      rw [si_rough_fourier_power_ratio hL]
      ring
    _ = _ := by rw [si_rough_si_power hL]

/-- Both orientations satisfy the same numerical bound. The final
term is exactly the finite right boundary of the original prefix. -/
lemma si_rough_numerical_budget {L U V B r δ A : ℝ}
    (hL : 1 ≤ L) (hU : 0 ≤ U) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hr : 1 ≤ r) (hrL : r ≤ 3 * L ^ (1 / 100 : ℝ))
    (hδ : δ ≤ L ^ (-21 / 20 : ℝ))
    (hraw : A ≤ 2 * δ + r * L ^ (-21 / 20 : ℝ) +
      r * U * V * B * L ^ (-3 / 2 : ℝ) +
      U * V * r ^ 2 * δ * L ^ (-7 / 10 : ℝ)) :
    A ≤ 3 * (1 + U * V) * (1 + B) * r * L ^ (-21 / 20 : ℝ) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hr0 : 0 ≤ r := by linarith
  have hε : 0 ≤ L ^ (-21 / 20 : ℝ) := Real.rpow_nonneg hLp.le _
  have hsmall : L ^ (-3 / 2 : ℝ) ≤ L ^ (-21 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hend : 2 * δ ≤ 2 * r * L ^ (-21 / 20 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hr hε
    nlinarith
  have hmain := mul_le_mul_of_nonneg_left hsmall
    (show 0 ≤ r * U * V * B by positivity)
  have hrpow : r * L ^ (-7 / 10 : ℝ) ≤ 3 := by
    calc
      _ ≤ (3 * L ^ (1 / 100 : ℝ)) * L ^ (-7 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hrL (Real.rpow_nonneg hLp.le _)
      _ = 3 * L ^ (-69 / 100 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hLp]
        norm_num
      _ ≤ 3 := by
        have hh := Real.rpow_le_one_of_one_le_of_nonpos hL
          (show (-69 / 100 : ℝ) ≤ 0 by norm_num)
        linarith
  have hboundary : U * V * r ^ 2 * δ * L ^ (-7 / 10 : ℝ) ≤
      3 * U * V * r * L ^ (-21 / 20 : ℝ) := by
    calc
      _ ≤ U * V * r ^ 2 * L ^ (-21 / 20 : ℝ) * L ^ (-7 / 10 : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hδ (by positivity)) (Real.rpow_nonneg hLp.le _)
      _ = (U * V * r * L ^ (-21 / 20 : ℝ)) * (r * L ^ (-7 / 10 : ℝ)) := by ring
      _ ≤ (U * V * r * L ^ (-21 / 20 : ℝ)) * 3 :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = _ := by ring
  have hcoef : 3 + U * V * B + 3 * U * V ≤ 3 * (1 + U * V) * (1 + B) := by
    nlinarith [mul_nonneg (mul_nonneg hU hV) hB]
  have hfinal := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hr0 hε)
  nlinarith only [hraw, hend, hmain, hboundary, hfinal]

end LambertDigits.Correlation.Construction
