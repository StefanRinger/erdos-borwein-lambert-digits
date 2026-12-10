import LambertDigits.Pisot.Rates.ParryConstantsExtraction
import LambertDigits.Pisot.Rates.EffectiveWordRate

/-! # Monotonicity of the Pisot word bounds under rational Parry estimates -/

noncomputable section
open Real LambertDigits.Pisot.Geometry LambertDigits.Normality.Divergence
  LambertDigits.Rates LambertDigits.Rates.Pisot
namespace LambertDigits.Pisot.Rates.Effective

variable {a : ℕ} {β : ℝ}

private theorem step_le {C C' θ θ' K : ℝ} (hC : 1 ≤ C) (hθ : 0 < θ)
    (hC' : C ≤ C') (hθ' : θ ≤ θ') (hu : θ' < 1) :
    pisotStepConstant C θ K ≤ pisotStepConstant C' θ' K := by
  have h := hθ.trans_le hθ'
  have hl : 0 < log (1 / θ') := log_pos ((lt_div_iff₀ h).mpr (by simpa using hu))
  unfold pisotStepConstant
  exact add_le_add le_rfl (div_le_div₀
    (add_nonneg (log_nonneg (hC.trans hC')) zero_le_one)
    (add_le_add (log_le_log (zero_lt_one.trans_le hC) hC') le_rfl) hl
    (log_le_log (one_div_pos.mpr h) (one_div_le_one_div_of_le hθ hθ')))

private theorem balance_le {s s' C₀ : ℝ} (hs : s ≤ s') (hc : 0 ≤ C₀) :
    smallBalanceNuThreshold s C₀ ≤ smallBalanceNuThreshold s' C₀ := by
  have hp := budgetExponent_pos
  unfold smallBalanceNuThreshold inversePowerThreshold
  apply max_le_max le_rfl
  apply rpow_le_rpow (le_max_left _ _) _ (by positivity)
  exact max_le_max le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hc)
    (sq_nonneg _))

private theorem threshold_le {C C' θ θ' K C₀ A B B' : ℝ}
    (hp : 0 ≤ pisotStepConstant C θ K)
    (hs : pisotStepConstant C θ K ≤ pisotStepConstant C' θ' K)
    (h₀ : 0 ≤ C₀) (ha : 0 ≤ A) (hb : 0 ≤ B) (hb' : B ≤ B') :
    pisotWordNuThreshold C θ K C₀ A B ≤ pisotWordNuThreshold C' θ' K C₀ A B' := by
  have hh := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)
  unfold pisotWordNuThreshold
  exact max_le_max le_rfl (max_le_max (add_le_add hh le_rfl)
    (max_le_max (mul_le_mul hh (add_le_add le_rfl hb') (by positivity)
      (mul_nonneg (by norm_num) (hp.trans hs)))
      (max_le_max (balance_le hs h₀) le_rfl)))

/-- The word coefficient for a supplied rational triple of Parry constants. -/
def coefficientFrom (q : ℚ × ℚ × ℚ) (β CE : ℝ) : ℝ :=
  5 * (pisotStepConstant q.2.1 q.2.2 (1 + 1 / log β) * max 2 CE) ^ (1/3 : ℝ) +
    4 + (1 - β⁻¹)⁻¹

/-- The corresponding active-mass threshold on natural scales. -/
def massFrom (q : ℚ × ℚ × ℚ) (d : MStarDataDiv a) (hβ : IsPisot β)
    (grid : ℕ) (CE entropyMass : ℝ) : ℝ :=
  pisotNaturalMassThreshold d q.2.1 q.2.2 (1 + 1 / log β) (max 2 CE)
    (radixEntropyConstant hβ grid) (max 0 (logb 2 (1 / (q.1 : ℝ)))) entropyMass

theorem coefficient_mass_le (d : MStarDataDiv a) (hβ : IsPisot β)
    (grid : ℕ) (CE entropyMass : ℝ) (q : ℚ × ℚ × ℚ)
    (hv : RationalParryConstantsValid β q)
    (h : (q.1 : ℝ) ≤ gibbsConstant hβ ∧ searchedMixingConstant hβ ≤ (q.2.1 : ℝ) ∧
      searchedMixingRate hβ ≤ (q.2.2 : ℝ)) :
    effectiveRadixCoefficient hβ CE ≤ coefficientFrom q β CE ∧
    effectiveRadixMass d hβ grid CE entropyMass ≤ massFrom q d hβ grid CE entropyMass := by
  have hK : 0 < 1 + 1 / log β := by have := log_pos hβ.1; positivity
  have hstep := step_le (K := 1 + 1 / log β) (searchedMixingConstant_ge_one hβ)
    (searchedMixingRate_bounds hβ).1 h.2.1 h.2.2 hv.2.2.2.1
  have hp := pisotStepConstant_pos (searchedMixingConstant_ge_one hβ)
    (searchedMixingRate_bounds hβ).1 (searchedMixingRate_bounds hβ).2 hK
  have h₀ : 0 ≤ max 2 CE := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)
  constructor
  · unfold effectiveRadixCoefficient coefficientFrom
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (mul_nonneg hp.le h₀) (mul_le_mul_of_nonneg_right hstep h₀)
        (by norm_num)) (by norm_num)) le_rfl) le_rfl
  · have hb := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (one_div_pos.mpr (gibbsConstant_pos hβ)) (one_div_le_one_div_of_le hv.1 h.1)
    unfold effectiveRadixMass massFrom pisotNaturalMassThreshold
    exact max_le_max le_rfl (max_le_max le_rfl (exp_le_exp.mpr
      (threshold_le hp.le hstep h₀ (radixEntropyConstant_nonneg hβ grid)
        (le_max_left _ _) (max_le_max le_rfl hb))))

end LambertDigits.Pisot.Rates.Effective
