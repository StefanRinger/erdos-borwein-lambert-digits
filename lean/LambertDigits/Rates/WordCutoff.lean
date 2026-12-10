import LambertDigits.Rates.UniformWords
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The logarithmic word cutoff in the uniform single-word estimate -/

noncomputable section
open Real

namespace LambertDigits.Rates

/-- The first word length whose uniform mass is at most `1/u`. -/
def wordCutoff (B : ℕ) (u : ℝ) : ℕ := ⌈logb B u⌉₊

/-- A useful elementary logarithm bound, including the ceiling slack. -/
theorem logb_add_one_le_self {B : ℕ} (hB : 2 ≤ B) {u : ℝ} (hu : 2 ≤ u) :
    logb B u + 1 ≤ u := by
  have hu0 : 0 < u := by linarith
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hhalf : (1 / 2 : ℝ) ≤ log 2 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hpart := log_le_sub_one_of_pos (div_pos hu0 (by norm_num : (0 : ℝ) < 2))
  rw [log_div hu0.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hpart
  have hsmall : log u ≤ (u - 1) * log 2 := by
    nlinarith [mul_nonneg (show 0 ≤ u - 2 by linarith) (sub_nonneg.mpr hhalf)]
  have hlogB : log 2 ≤ log B := log_le_log (by norm_num) hB2
  have hposB : 0 < log B := hlog2.trans_le hlogB
  have hfinal : log u ≤ (u - 1) * log B :=
    hsmall.trans (mul_le_mul_of_nonneg_left hlogB (by linarith))
  have hdiv := (div_le_iff₀ hposB).2 hfinal
  change log u / log B + 1 ≤ u
  linarith

/-- The cutoff is positive and no larger than the auxiliary scale `u`. -/
theorem wordCutoff_bounds {B : ℕ} (hB : 2 ≤ B) {u : ℝ} (hu : 2 ≤ u) :
    0 < wordCutoff B u ∧ (wordCutoff B u : ℝ) ≤ u := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hlog : 0 < logb B u := logb_pos hB1 (by linarith)
  constructor
  · exact Nat.ceil_pos.mpr hlog
  · exact (Nat.ceil_lt_add_one hlog.le).le.trans (logb_add_one_le_self hB hu)

/-- The cutoff has the promised small reference mass. -/
theorem wordCutoff_mass_le {B : ℕ} (hB : 2 ≤ B) {u : ℝ} (hu : 0 < u) :
    1 / (B : ℝ) ^ wordCutoff B u ≤ 1 / u := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hpow : u ≤ (B : ℝ) ^ wordCutoff B u := by
    have h := (logb_le_iff_le_rpow hB1 hu).1 (Nat.le_ceil (logb B u))
    simpa only [wordCutoff, rpow_natCast] using h
  exact one_div_le_one_div_of_le hu hpow

/-- The cubic entropy scale keeps the cutoff within half a long block. -/
theorem wordCutoff_le_half_block {B ell : ℕ} (hB : 2 ≤ B) {u : ℝ}
    (hu : 2 ≤ u) (hblock : 2 * u ^ 3 ≤ ell) :
    2 * wordCutoff B u ≤ ell := by
  have hcut := (wordCutoff_bounds hB hu).2
  have huu : u ≤ u ^ 3 := by
    nlinarith [mul_nonneg (show 0 ≤ u by linarith) (show 0 ≤ u ^ 2 - 1 by nlinarith)]
  exact_mod_cast (show 2 * (wordCutoff B u : ℝ) ≤ (ell : ℝ) by linarith)

#print axioms wordCutoff_bounds
#print axioms wordCutoff_mass_le
#print axioms wordCutoff_le_half_block

end LambertDigits.Rates
