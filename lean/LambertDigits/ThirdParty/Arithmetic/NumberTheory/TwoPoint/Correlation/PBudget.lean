/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # The uniform numerical centering budget
-/

namespace LambertDigits.Correlation.Construction

lemma p_centering_budget (L : ℝ) (J h ℓ : ℕ)
    (hL : 1 ≤ L) (hJ : 100 * (J : ℝ) ≤ Real.log L)
    (hh : (h : ℝ) ≤ L ^ (1 / 100 : ℝ))
    (hℓ : (ℓ : ℝ) ≤ L ^ (1 / 100 : ℝ)) :
    (ℓ : ℝ) * (2 * (h : ℝ) + 1) * (2 : ℝ) ^ J * Real.exp (J : ℝ) *
        L ^ (-1 / 20 : ℝ) ≤ 3 * Real.exp (-(J : ℝ)) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hone : 1 ≤ L ^ (1 / 100 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hr : 2 * (h : ℝ) + 1 ≤ 3 * L ^ (1 / 100 : ℝ) := by linarith
  have hpow : L ^ (1 / 100 : ℝ) * L ^ (1 / 100 : ℝ) =
      L ^ (1 / 50 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  have hmass : (ℓ : ℝ) * (2 * (h : ℝ) + 1) ≤ 3 * L ^ (1 / 50 : ℝ) := by
    calc
      _ ≤ L ^ (1 / 100 : ℝ) * (3 * L ^ (1 / 100 : ℝ)) :=
        mul_le_mul hℓ hr (by positivity) (Real.rpow_nonneg hLp.le _)
      _ = 3 * (L ^ (1 / 100 : ℝ) * L ^ (1 / 100 : ℝ)) := by ring
      _ = _ := by rw [hpow]
  have htwo : (2 : ℝ) ^ J ≤ Real.exp (J : ℝ) := by
    calc
      _ ≤ (Real.exp 1) ^ J := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) J
      _ = _ := by rw [← Real.exp_nat_mul]; simp
  have hnegative : L ^ (-3 / 100 : ℝ) ≤ Real.exp (-3 * (J : ℝ)) := by
    rw [Real.rpow_def_of_pos hLp]
    exact Real.exp_le_exp.mpr (by linarith)
  have hcombine : L ^ (1 / 50 : ℝ) * L ^ (-1 / 20 : ℝ) =
      L ^ (-3 / 100 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  have hexp : Real.exp (J : ℝ) * Real.exp (J : ℝ) =
      Real.exp (2 * (J : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hfirst := mul_le_mul hmass htwo (by positivity)
    (show 0 ≤ 3 * L ^ (1 / 50 : ℝ) by positivity)
  calc
    _ ≤ (3 * L ^ (1 / 50 : ℝ)) * Real.exp (J : ℝ) * Real.exp (J : ℝ) *
        L ^ (-1 / 20 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfirst (Real.exp_pos _).le)
        (Real.rpow_nonneg hLp.le _)
    _ = 3 * (Real.exp (J : ℝ) * Real.exp (J : ℝ)) *
        (L ^ (1 / 50 : ℝ) * L ^ (-1 / 20 : ℝ)) := by ring
    _ = 3 * Real.exp (2 * (J : ℝ)) * L ^ (-3 / 100 : ℝ) := by
      rw [hexp, hcombine]
    _ ≤ 3 * Real.exp (2 * (J : ℝ)) * Real.exp (-3 * (J : ℝ)) :=
      mul_le_mul_of_nonneg_left hnegative (by positivity)
    _ = 3 * Real.exp (-(J : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      congr 1
      ring

/-- Purely algebraic use of formula (A). Here F is the correlation norm,
G is the normalized graph term, and E is the budget on the left of the
preceding lemma. This statement does not incorporate analytic estimates
or positivity of the normalization into its definitions. -/
lemma p_formulaA_of_budget {F G C B₀ η x E : ℝ}
    (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀)
    (hfinite : F ≤ G + 2 * η + 1 / x + 202 * C * (1 + B₀) * E)
    (hbudget : E ≤ 3 * η) (hcutoff : 1 / x ≤ η) :
    F ≤ G + (3 + 606 * C * (1 + B₀)) * η := by
  have hcost := mul_le_mul_of_nonneg_left hbudget
    (show 0 ≤ 202 * C * (1 + B₀) by positivity)
  nlinarith only [hfinite, hcost, hcutoff]

end LambertDigits.Correlation.Construction
