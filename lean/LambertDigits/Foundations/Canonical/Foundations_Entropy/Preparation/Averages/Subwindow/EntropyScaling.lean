import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.CornerBudget

/-!
# The exact quantitative short-word rate

The lower bound on the logarithmic tomography length absorbs the short-word
boundary term into `C(log log D+r)/log D`. The same coefficient makes the
desired lower bound nonpositive when `r` exceeds the tomography length. Thus
the threshold in `D` is independent of the subsequently chosen word length.
-/

open Real

namespace LambertDigits.Averages

/-- The boundary loss in Lemma has the quantitative scale-local rate
claimed in Theorem.
-/
theorem subwindow_word_boundary_le {B D r : ℕ} (hB : 2 ≤ B) (hBD : B ^ 2 ≤ D)
    (hlog : 0 < log (D : ℝ)) :
    2 * (r : ℝ) ^ 2 * logb 2 B / subwindowLength B D ≤
      (4 * log B * r / log D) * (r * logb 2 B) := by
  have hℓ : (0 : ℝ) < subwindowLength B D := by
    exact_mod_cast (show 0 < subwindowLength B D from
      lt_of_lt_of_le (by decide : 0 < 2) (le_subwindowLength hB hBD))
  have hhalf := half_log_le_subwindowLength_log hB hBD
  have hratio : 2 * (r : ℝ) / subwindowLength B D ≤ 4 * log B * r / log D := by
    rw [div_le_div_iff₀ hℓ hlog]
    have hmul := mul_le_mul_of_nonneg_right hhalf (by positivity : 0 ≤ 4 * (r : ℝ))
    nlinarith only [hmul]
  have hbase : 0 ≤ logb 2 (B : ℝ) :=
    (logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))).le
  calc _ = (2 * (r : ℝ) / subwindowLength B D) * (r * logb 2 B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by positivity)

/-- The single-class deficit, word boundary, and final continuity tolerance
fit into one coefficient chosen before `D,r,f,N`.
-/
theorem subwindow_total_word_loss_le {B D r : ℕ} (hB : 2 ≤ B)
    (hBD : B ^ 2 ≤ D) (hlog : 0 < log (D : ℝ))
    (hloglog : 0 ≤ log (log (D : ℝ))) (hr : 1 ≤ r) {C : ℝ} (hC : 0 ≤ C) :
    (C * log (log D) / log D) * (r * logb 2 B) +
        2 * (r : ℝ) ^ 2 * logb 2 B / subwindowLength B D +
        (r * logb 2 B) / log D ≤
      ((C + 4 * log B + 2) * (log (log D) + r) / log D) * (r * logb 2 B) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hb : 0 ≤ log (B : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ B))
  have hb2 : 0 ≤ logb 2 (B : ℝ) :=
    (logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))).le
  have hcoef : C * log (log (D : ℝ)) + 4 * log B * r + 1 ≤
      (C + 4 * log B + 2) * (log (log D) + r) := by
    nlinarith [mul_nonneg hC (by positivity : 0 ≤ (r : ℝ)), mul_nonneg hb hloglog]
  calc _ ≤ (C * log (log D) / log D) * (r * logb 2 B) +
        (4 * log B * r / log D) * (r * logb 2 B) + (r * logb 2 B) / log D := by
          linarith [subwindow_word_boundary_le (r := r) hB hBD hlog]
    _ = ((C * log (log D) + 4 * log B * r + 1) / log D) * (r * logb 2 B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hcoef hlog.le) (by positivity)

/-- For a word longer than the tomography length, the stated lower bound of
Theorem is already nonpositive. This closes the quantifier order without
making the threshold in `D` depend on `r`.
-/
theorem subwindow_long_word_target_nonpos {B D r : ℕ} (hB : 2 ≤ B)
    (hBD : B ^ 2 ≤ D) (hlog : 0 < log (D : ℝ))
    (hloglog : 0 ≤ log (log (D : ℝ))) (hℓr : subwindowLength B D ≤ r)
    {C : ℝ} (hC : 0 ≤ C) :
    (1 - (C + 4 * log B + 2) * (log (log D) + r) / log D) *
      (r * logb 2 B) ≤ 0 := by
  have hb : 0 ≤ log (B : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ B))
  have hb2 : 0 ≤ logb 2 (B : ℝ) :=
    (logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))).le
  have hhalf := half_log_le_subwindowLength_log hB hBD
  have hlen := mul_le_mul_of_nonneg_right (show (subwindowLength B D : ℝ) ≤ r by
    exact_mod_cast hℓr) hb
  have hnum : log (D : ℝ) ≤ (C + 4 * log B + 2) * (log (log D) + r) := by
    have hCprod := mul_nonneg hC (add_nonneg hloglog (Nat.cast_nonneg r))
    have hblog := mul_nonneg hb hloglog
    have hbr := mul_nonneg hb (Nat.cast_nonneg r)
    nlinarith
  have hratio : 1 ≤ (C + 4 * log B + 2) * (log (log D) + r) / log D := by
    rw [le_div_iff₀ hlog]
    simpa only [one_mul] using hnum
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

end LambertDigits.Averages
