import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.Parameters

/-!
# Harmonic corner count and bit budget

The loss of at most one block per divisor gives
`Tℓ ≥ W H_D − Dℓ`. With `W=D³` and the exact logarithmic word length, this
provides the lower bound needed for the quantitative entropy deficit.
-/

open Finset Real

namespace LambertDigits.Averages

/-- Harmonic mass indexed by the finite divisor set (the relevant section).
-/
theorem sum_fin_reciprocal_eq_harm (D : ℕ) :
    (∑ d : Fin D, (1 : ℝ) / (d.val + 1)) = harm D := by
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) D,
    harm_eq_harmonic]
  simp [harmonic, one_div]

/-- Rounding a sub-window block count loses at most one block (the relevant section).
-/
theorem blockCount_rounding_lower (W : ℕ) {d ℓ : ℕ} (hd : 0 < d) (hℓ : 0 < ℓ) :
    (W : ℝ) / d - ℓ ≤ (W / (d * ℓ) : ℕ) * (ℓ : ℝ) := by
  have hrem := Nat.mod_lt W (Nat.mul_pos hd hℓ)
  have hdiv := Nat.mod_add_div W (d * ℓ)
  have hround : W < (W / (d * ℓ) + 1) * (d * ℓ) := by nlinarith
  have hround' : (W : ℝ) ≤ ((W / (d * ℓ) : ℕ) + 1) * (d * ℓ : ℝ) := by
    exact_mod_cast hround.le
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : (W : ℝ) / d ≤ ((W / (d * ℓ) : ℕ) + 1) * ℓ := by
    rw [div_le_iff₀ hd']
    nlinarith
  linarith

/-- Exact harmonic lower bound for the total corner word length (the relevant section).
-/
theorem subwindowCornerCount_mul_length_ge (D W : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (W : ℝ) * harm D - D * ℓ ≤ (subwindowCornerCount D W ℓ : ℝ) * ℓ := by
  have h := sum_le_sum (s := (univ : Finset (Fin D)))
    (fun d _ => blockCount_rounding_lower W (Nat.succ_pos d.val) hℓ)
  simp only [Nat.cast_succ] at h
  rw [sum_sub_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have heq : (∑ d : Fin D, (W : ℝ) / (d.val + 1)) = W * harm D := by
    rw [← sum_fin_reciprocal_eq_harm, mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  rw [heq] at h
  rw [subwindowCornerCount_eq_sum, Nat.cast_sum]
  exact h

/-- The exact logarithmic word length covers at least half of `log D` once
`D≥B²` (the relevant section).
-/
theorem half_log_le_subwindowLength_log {B D : ℕ} (hB : 2 ≤ B)
    (hD : B ^ 2 ≤ D) : log D / 2 ≤ (subwindowLength B D : ℝ) * log B := by
  have hℓ : 2 ≤ subwindowLength B D := le_subwindowLength hB hD
  have hDpos : 0 < D := (pow_pos (by omega : 0 < B) 2).trans_le hD
  have hb : 0 ≤ log (B : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ B))
  have h := (subwindowLength_log_bounds hB hDpos).2
  have hℓ' : (2 : ℝ) ≤ subwindowLength B D := by exact_mod_cast hℓ
  nlinarith

/-- The harmonic corner budget dominates `D³ log D / 2` in the large-parameter
range used for Proposition.
-/
theorem subwindowSize_mul_length_ge {B D : ℕ} (hD : 2 ≤ D)
    (hℓ : 1 ≤ subwindowLength B D) (hlog : 1 ≤ log (D : ℝ)) :
    (D : ℝ) ^ 3 * log D / 2 ≤
      (subwindowSize B D : ℝ) * subwindowLength B D := by
  have h := subwindowCornerCount_mul_length_ge D (subwindowWidth D) hℓ
  have hlogD : log (D : ℝ) ≤ harm D :=
    (log_le_log (by exact_mod_cast (by omega : 0 < D)) (by linarith)).trans
      (log_succ_le_harm D)
  have hℓD : (subwindowLength B D : ℝ) ≤ D := by exact_mod_cast subwindowLength_le B D
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hmul : (D : ℝ) * subwindowLength B D ≤ (D : ℝ) ^ 2 := by nlinarith
  have hsquare : (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 3 / 2 := by nlinarith
  have hprod := mul_le_mul_of_nonneg_left hlogD (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ 3)
  have hhalf := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ 3 / 2)
  change (subwindowWidth D : ℝ) * harm D - D * subwindowLength B D ≤
    (subwindowSize B D : ℝ) * subwindowLength B D at h
  simp only [subwindowWidth, Nat.cast_pow] at h
  nlinarith

/-- The total Shannon bit budget of the actual selected corner vector (the relevant section).
-/
noncomputable def subwindowBitBudget (B D : ℕ) : ℝ :=
  (subwindowSize B D : ℝ) * subwindowLength B D * logb 2 B

/-- The selected bit budget is at least `D³ log D log₂B / 2`
(Proposition, quantitative rate).
-/
theorem subwindowBitBudget_ge {B D : ℕ} (hB : 2 ≤ B) (hD : 2 ≤ D)
    (hℓ : 1 ≤ subwindowLength B D) (hlog : 1 ≤ log (D : ℝ)) :
    (D : ℝ) ^ 3 * log D * logb 2 B / 2 ≤ subwindowBitBudget B D := by
  have hb : 0 ≤ logb 2 (B : ℝ) :=
    logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ B))
  calc (D : ℝ) ^ 3 * log D * logb 2 B / 2 =
      ((D : ℝ) ^ 3 * log D / 2) * logb 2 B := by ring
    _ ≤ subwindowBitBudget B D :=
      mul_le_mul_of_nonneg_right (subwindowSize_mul_length_ge hD hℓ hlog) hb

end LambertDigits.Averages
