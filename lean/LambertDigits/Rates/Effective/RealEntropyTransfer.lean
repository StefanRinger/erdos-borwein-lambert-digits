import LambertDigits.Rates.Effective.MeanEntropyTransfer
import LambertDigits.Rates.Effective.RealEntropyExact

/-! # The effective entropy rate at every real scale

`thm:rate`, `eq:rate-deficit`.
The literal active mass and the entire short-word range survive flooring.
-/
noncomputable section
open Real LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Arithmetic
open scoped Classical
namespace LambertDigits.Rates.Effective
variable {a : ℕ}

/-- `eq:rate-deficit`: one explicit coefficient and mass threshold
give the printed entropy estimate at every real scale and every
positive word length satisfying `2*r ≤ ell`.
-/
theorem real_entropy_rate_of_mass (d : MStarDataDiv a) (seq : ℕ → ℕ)
    {B : ℕ} (hB : 2 ≤ B) (hseq : ∀ n, seq n < B) (C mass : ℝ)
    (hmean : ∀ Y : ℕ, mass ≤ lambda d Y →
      meanDyadicLetterDeficit seq B (ell d Y) (D d Y) Y ≤
        C*budgetWeight (nu d Y))
    (Y : ℝ) (hmass : entropyMassThreshold d B C mass ≤ activeMass d.P₀ Y)
    (r : ℕ) (hrr : 0 < r) (hfit : 2*r ≤ optimizedWordLength d Y) :
    entropyDeficit seq B r Y ≤ effectiveEntropyConstant B C*entropyRate (activeNu d Y) := by
  have hfloor : entropyMassThreshold d B C mass ≤ lambda d ⌊Y⌋₊ := by
    change entropyMassThreshold d B C mass ≤ activeMass d.P₀ (⌊Y⌋₊:ℝ)
    rwa [activeMass_natFloor]
  have har : arithmeticMassThreshold d B ≤ lambda d ⌊Y⌋₊ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hfloor)
  have hnat := (lambda_large_scale d ⌊Y⌋₊ (mass_ge_4096 d B ⌊Y⌋₊ har)).1
  have hY1 : 1 ≤ Y := (Nat.one_le_floor_iff Y).mp (by omega)
  have hY : 2 ≤ Y := by
    have hle := Nat.floor_le (show 0 ≤ Y by linarith)
    have hn : (3:ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast hnat
    linarith
  have hE : exp (entropyNuThreshold B C) ≤ lambda d ⌊Y⌋₊ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hfloor)
  have hthreshold : entropyNuThreshold B C ≤ nu d ⌊Y⌋₊ := by
    simpa only [log_exp, nu, activeNu] using log_le_log (exp_pos _) hE
  have hnuExp : exp 1 ≤ nu d ⌊Y⌋₊ :=
    (wordNuThreshold_ge_exp_one C).trans ((le_max_left _ _).trans hthreshold)
  have hnu : 1 ≤ activeNu d Y := by
    have hh := (one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hnuExp
    change 1 ≤ activeNu d (⌊Y⌋₊:ℝ) at hh
    rwa [activeNu_natFloor] at hh
  have hW1 : budgetWeight (activeNu d Y) ≤ 1 := by
    have hh := (entropy_budget_small_at hB hthreshold).2
    change budgetWeight (activeNu d (⌊Y⌋₊:ℝ)) ≤ 1/4 at hh
    rw [activeNu_natFloor] at hh
    linarith
  have hsmall : 1/(⌊Y⌋₊:ℝ) ≤ budgetWeight (activeNu d Y) := by
    have hb := wordBoundary_le_budget_of_mass d B ⌊Y⌋₊ har
    have hell : (1:ℝ) ≤ ell d ⌊Y⌋₊ := by
      exact_mod_cast (show 1 ≤ ell d ⌊Y⌋₊ by have := word_length_ge_two d ⌊Y⌋₊; omega)
    have hh := (div_le_div_of_nonneg_right hell (Nat.cast_nonneg ⌊Y⌋₊)).trans hb
    change 1/(⌊Y⌋₊:ℝ) ≤ budgetWeight (activeNu d (⌊Y⌋₊:ℝ)) at hh
    rwa [activeNu_natFloor] at hh
  have hW0 := budgetWeight_nonneg hnu
  have hr : 1/(⌊Y⌋₊:ℝ) ≤ entropyRate (activeNu d Y) := by
    apply hsmall.trans
    rw [entropyRate_eq_budget_root hnu]
    exact self_le_rpow_of_le_one hW0 hW1 (by norm_num)
  have hs : sqrt (1/(⌊Y⌋₊:ℝ)) ≤ entropyRate (activeNu d Y) := by
    rw [entropyRate_eq_sqrt hnu]
    exact sqrt_le_sqrt hsmall
  have hc : 0 ≤ 2/(log 2*logb 2 (B:ℝ)) := by
    have hh := digit_entropy_pos hB
    have hl := log_pos (by norm_num : (1:ℝ) < 2)
    positivity
  have hfitNat : 2*r ≤ ell d ⌊Y⌋₊ := by rw [ell_natFloor]; exact hfit
  have hn := nat_entropy_rate_of_mean_mass_at d seq hB hseq C mass ⌊Y⌋₊ hfloor
    (hmean _ ((le_max_left _ _).trans hfloor)) r hrr hfitNat
  change entropyDeficit seq B r (⌊Y⌋₊:ℝ) ≤
    naturalEntropyConstant B C*entropyRate (activeNu d (⌊Y⌋₊:ℝ)) at hn
  rw [activeNu_natFloor] at hn
  have he := entropyDeficit_natFloor_le seq hB hseq hrr hY
  have hm := mul_le_mul_of_nonneg_left hs hc
  unfold effectiveEntropyConstant
  nlinarith

#print axioms real_entropy_rate_of_mass
end LambertDigits.Rates.Effective
