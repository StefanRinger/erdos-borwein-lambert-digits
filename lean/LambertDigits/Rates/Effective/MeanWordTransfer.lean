import LambertDigits.Rates.Effective.MeanWordThreshold
import LambertDigits.Rates.MeanRate
import LambertDigits.Rates.Effective.ArithmeticTests
import LambertDigits.Rates.Effective.CoverageSmallErrors

/-! # Finite mean-budget transfer to all word lengths

`thm:rate`: this is the finite form of the
deterministic word transfer, with its coefficient exposed.
-/

noncomputable section
open Real LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Arithmetic
open scoped Classical

namespace LambertDigits.Rates.Effective
variable {a : ℕ}

/-- A finite mean entropy estimate gives the same explicit coefficient
for every positive word length, at the original start positions. -/
theorem nat_word_rate_of_mean_budget_at (d : MStarDataDiv a) (seq : ℕ → ℕ)
    {B : ℕ} (hB : 2 ≤ B) (hseq : ∀ n, seq n < B) (C : ℝ) (Y : ℕ)
    (hY : 1 ≤ Y) (hnu : wordNuThreshold C ≤ nu d Y)
    (hsmall : 1 / (ell d Y : ℝ) ≤ budgetWeight (nu d Y) ∧
      (ell d Y : ℝ) / Y ≤ budgetWeight (nu d Y))
    (hmean : meanDyadicLetterDeficit seq B (ell d Y) (D d Y) Y ≤
      C * budgetWeight (nu d Y))
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |wordFrequency seq r Y w - 1 / (B : ℝ)^r| ≤
      naturalWordConstant C * wordRate (nu d Y) := by
  let M := wordBudgetConstant C
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM0 : 0 < M := wordBudgetConstant_pos C
  have hnuExp := (wordNuThreshold_ge_exp_one C).trans hnu
  have hnuOne : 1 < nu d Y :=
    (one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le hnuExp
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hell : 0 < ell d Y := by have hh := word_length_ge_two d Y; omega
  obtain ⟨hEs, hW⟩ := word_budget_small_at hnu
  have hW0 : 0 < budgetWeight (nu d Y) :=
    mul_pos (rpow_pos_of_pos (activeNu_pos d (Y : ℝ)) _) (log_pos hnuOne)
  have hE : 0 < M * budgetWeight (nu d Y) := mul_pos hM0 hW0
  have hlo : 2 / (ell d Y : ℝ) ≤ M * budgetWeight (nu d Y) := by
    have h := mul_le_mul_of_nonneg_left hsmall.1 (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_right hM2 hW0.le
    simpa only [mul_one_div] using h.trans h2
  have hYell : 4 * (ell d Y : ℝ) ≤ Y := by
    have hh := (div_le_iff₀ hY0).mp (hsmall.2.trans hW)
    linarith
  have hu := inverseEntropyScale_le_block hE hell hlo
  have hYu : 2 * inverseEntropyScale (M * budgetWeight (nu d Y)) ≤ (Y : ℝ) := by
    linarith
  have hm : meanDyadicLetterDeficit seq B (ell d Y) (D d Y) Y ≤
      M * budgetWeight (nu d Y) :=
    hmean.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hW0.le)
  have hroot : (M * budgetWeight (nu d Y)) ^ (1 / 3 : ℝ) =
      M ^ (1 / 3 : ℝ) * wordRate (nu d Y) := by
    rw [mul_rpow hM0.le hW0.le, wordRate_eq_budget_root hnuOne.le]
  have hWrate : budgetWeight (nu d Y) ≤ wordRate (nu d Y) := by
    rw [wordRate_eq_budget_root hnuOne.le]
    exact self_le_rpow_of_le_one hW0.le (by linarith) (by norm_num)
  have h := uniform_words_of_mean hB hseq (D_pos d Y) hell hE hEs hlo hYell hYu hm r hr w hw
  rw [hroot] at h
  have hbound := hsmall.2.trans hWrate
  apply h.trans
  change 15 * (M ^ (1 / 3 : ℝ) * wordRate (nu d Y)) +
    2 * (ell d Y : ℝ) / Y ≤ (15 * M ^ (1 / 3 : ℝ) + 2) * wordRate (nu d Y)
  calc
    _ = 15 * M ^ (1 / 3 : ℝ) * wordRate (nu d Y) +
        2 * ((ell d Y : ℝ) / Y) := by ring
    _ ≤ 15 * M ^ (1 / 3 : ℝ) * wordRate (nu d Y) +
        2 * wordRate (nu d Y) := by gcongr
    _ = _ := by ring

/-- Every scale past the explicit word threshold has all deterministic
transfer tests, so only the concrete mean estimate remains as input. -/
theorem nat_word_rate_of_mean_mass_at (d : MStarDataDiv a) (seq : ℕ → ℕ)
    {B : ℕ} (hB : 2 ≤ B) (hseq : ∀ n, seq n < B) (C mass : ℝ) (Y : ℕ)
    (hmass : wordMassThreshold d B C mass ≤ lambda d Y)
    (hmean : meanDyadicLetterDeficit seq B (ell d Y) (D d Y) Y ≤
      C * budgetWeight (nu d Y))
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |wordFrequency seq r Y w - 1 / (B : ℝ)^r| ≤
      naturalWordConstant C * wordRate (nu d Y) := by
  have ha : arithmeticMassThreshold d B ≤ lambda d Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hmass)
  have hnu := nu_ge_wordThreshold d B Y C mass hmass
  have hnuExp := (wordNuThreshold_ge_exp_one C).trans hnu
  have hY := (lambda_large_scale d Y (mass_ge_4096 d B Y ha)).1
  exact nat_word_rate_of_mean_budget_at d seq hB hseq C Y (by omega) hnu
    ⟨inverse_ell_le_budget_at d Y hnuExp, wordBoundary_le_budget_of_mass d B Y ha⟩
    hmean r hr w hw

/-- `eq:rate-dyadic` at every natural scale above one explicit mass:
the input mean bound is itself uniform in the mass, not merely eventual.
-/
theorem nat_word_rate_of_mass (d : MStarDataDiv a) (seq : ℕ → ℕ)
    {B : ℕ} (hB : 2 ≤ B) (hseq : ∀ n, seq n < B) (C mass : ℝ)
    (hmean : ∀ Y : ℕ, mass ≤ lambda d Y →
      meanDyadicLetterDeficit seq B (ell d Y) (D d Y) Y ≤
        C * budgetWeight (nu d Y))
    (Y : ℕ) (hmass : wordMassThreshold d B C mass ≤ lambda d Y)
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |wordFrequency seq r Y w - 1 / (B : ℝ)^r| ≤
      naturalWordConstant C * wordRate (nu d Y) :=
  nat_word_rate_of_mean_mass_at d seq hB hseq C mass Y hmass
    (hmean Y ((le_max_left _ _).trans hmass)) r hr w hw

end LambertDigits.Rates.Effective
