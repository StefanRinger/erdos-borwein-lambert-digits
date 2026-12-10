import LambertDigits.Rates.Effective.MeanWordTransfer

/-! # Effective passage from natural to real scales

`thm:rate`, `eq:rate-dyadic`: flooring preserves the literal active
mass, and its single-endpoint error has an explicit common coefficient.
-/

noncomputable section
open Real LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Arithmetic
open scoped Classical

namespace LambertDigits.Rates.Effective
variable {a : ℕ}

/-- Finite rounding cost at a prescribed logarithmic active mass. -/
theorem floor_rounding_le_wordRate_at (P : Set ℕ) {Y : ℝ} (hY : 1 ≤ Y)
    (hnu : exp 1 ≤ log (activeMass P Y)) :
    1 / (⌊Y⌋₊ : ℝ) ≤ 2 * wordRate (log (activeMass P Y)) := by
  have hn : 1 ≤ ⌊Y⌋₊ := (Nat.one_le_floor_iff Y).mpr hY
  have hnR : (1 : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < ⌊Y⌋₊ := by linarith
  have hm := activeMass_nat_le P ⌊Y⌋₊
  rw [activeMass_natFloor] at hm
  have hm0 : 0 < activeMass P Y := by linarith [activeMass_ge_two P Y]
  have hlog := log_le_sub_one_of_pos hm0
  have hnu0 : 0 < log (activeMass P Y) :=
    log_pos (by linarith [activeMass_ge_two P Y])
  have hcomp : 1 / (⌊Y⌋₊ : ℝ) ≤ 2 / log (activeMass P Y) := by
    apply (div_le_div_iff₀ hn0 hnu0).2
    linarith
  exact hcomp.trans (by simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left (inv_le_wordRate hnu) (by norm_num : (0 : ℝ) ≤ 2))

/-- The literal active mass makes the same mass threshold work for
every real scale, with an explicit increase by two in the coefficient. -/
theorem real_word_rate_of_mass (d : MStarDataDiv a) (seq : ℕ → ℕ)
    {B : ℕ} (hB : 2 ≤ B) (hseq : ∀ n, seq n < B) (C mass : ℝ)
    (hmean : ∀ Y : ℕ, mass ≤ lambda d Y →
      meanDyadicLetterDeficit seq B (ell d Y) (D d Y) Y ≤
        C * budgetWeight (nu d Y))
    (Y : ℝ) (hmass : wordMassThreshold d B C mass ≤ activeMass d.P₀ Y)
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |wordFrequency seq r Y w - 1 / (B : ℝ)^r| ≤
      effectiveWordConstant C * wordRate (activeNu d Y) := by
  have hfloor : wordMassThreshold d B C mass ≤ lambda d ⌊Y⌋₊ := by
    change wordMassThreshold d B C mass ≤ activeMass d.P₀ (⌊Y⌋₊ : ℝ)
    rwa [activeMass_natFloor]
  have ha : arithmeticMassThreshold d B ≤ lambda d ⌊Y⌋₊ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hfloor)
  have hfloorLarge := (lambda_large_scale d ⌊Y⌋₊ (mass_ge_4096 d B ⌊Y⌋₊ ha)).1
  have hY : 1 ≤ Y := (Nat.one_le_floor_iff Y).mp (by omega)
  have hnu := nu_ge_wordThreshold d B ⌊Y⌋₊ C mass hfloor
  have hnu' : exp 1 ≤ log (activeMass d.P₀ Y) := by
    have h := (wordNuThreshold_ge_exp_one C).trans hnu
    change exp 1 ≤ log (activeMass d.P₀ (⌊Y⌋₊ : ℝ)) at h
    rwa [activeMass_natFloor] at h
  have hlocal := nat_word_rate_of_mass d seq hB hseq C mass hmean ⌊Y⌋₊ hfloor r hr w hw
  have hnuEq : nu d ⌊Y⌋₊ = activeNu d Y := by
    change log (activeMass d.P₀ (⌊Y⌋₊ : ℝ)) = log (activeMass d.P₀ Y)
    rw [activeMass_natFloor]
  rw [hnuEq] at hlocal
  have hround := floor_rounding_le_wordRate_at d.P₀ hY hnu'
  have ht := (abs_sub_le (wordFrequency seq r Y w)
    (wordFrequency seq r (⌊Y⌋₊ : ℝ) w) (1 / (B : ℝ)^r)).trans
      (add_le_add (wordFrequency_natFloor_abs_le seq r hY w) hlocal)
  change 1 / (⌊Y⌋₊ : ℝ) ≤ 2 * wordRate (activeNu d Y) at hround
  unfold effectiveWordConstant
  nlinarith

end LambertDigits.Rates.Effective
