import LambertDigits.Rates.Effective.LogLogScalars
import LambertDigits.Rates.Pisot.RateTransfer

/-! # The triple-logarithmic Pisot word rate

`thm:rate-pisot`: the logarithmic factor is exactly the power `2/3`.
The active mass and the prefix boundary use the original estimates.
-/

noncomputable section
open Real LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot LambertDigits.Rates.Effective
open scoped Classical

namespace LambertDigits.Pisot.Rates

/-- The full printed rate, including the fourth-logarithm factor. -/
def pisotTripleLogRate (X : ℝ) : ℝ := pisotWordRate (tripleLog X)

/-- A literal logarithmic threshold for the one-half mass comparison. -/
def pisotLogLogNuThreshold (density : ℝ) : ℝ :=
  max (2 * exp (2 / budgetExponent))
    (max (2 * exp 1) (2 * max 0 (-log (density / 2))))

/-- A literal scale threshold for a supplied lower mass estimate.
The requested mass, its additive error, and the starting point all
remain visible inputs. -/
def pisotLogLogScaleThreshold (density error start mass : ℝ) : ℝ :=
  max 3 (max start
    (max (exp (exp ((max 0 mass + 2 * max 0 error + 2) / density)))
      (exp (exp (exp (pisotLogLogNuThreshold density))))))

/-- The explicit coefficient after absorbing the prefix boundary. -/
def pisotLogLogConstant (C : ℝ) : ℝ := (2 : ℝ)^wordExponent * C + 10

theorem pisotLogLogConstant_pos {C : ℝ} (hC : 0 ≤ C) : 0 < pisotLogLogConstant C := by
  unfold pisotLogLogConstant
  positivity

/-- Halving a large logarithmic variable multiplies the corrected word
rate by at most the explicit power `2^gamma`. -/
theorem pisotWordRate_half_le {x : ℝ} (hx : 2 ≤ x) :
    pisotWordRate (x / 2) ≤ (2 : ℝ)^wordExponent * pisotWordRate x := by
  have hx0 : 0 < x := by linarith
  have hhalf : 1 ≤ x / 2 := by linarith
  have hlog := log_le_log (by linarith : 0 < x / 2) (by linarith : x / 2 ≤ x)
  have hpower : (x / 2)^(-wordExponent) = (2 : ℝ)^wordExponent * x^(-wordExponent) := by
    rw [div_rpow hx0.le (by norm_num : (0 : ℝ) ≤ 2)]
    rw [rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
    ring
  unfold pisotWordRate
  calc
    _ ≤ (x / 2)^(-wordExponent) * (log x)^(2/3:ℝ) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow (log_nonneg hhalf) hlog (by norm_num))
        (rpow_nonneg (by linarith) _)
    _ = _ := by rw [hpower]; ring

/-- The explicit threshold supplies both the requested mass and the
comparison of the true prefix rate with the printed triple-log rate. -/
theorem pisot_loglog_mass_and_rate_comparison_at (P : Set ℕ)
    {density error start mass X : ℝ} (hdensity : 0 < density)
    (hX : pisotLogLogScaleThreshold density error start mass ≤ X)
    (hlower : density * log (log X) - error ≤ activeMass P X) :
    mass ≤ activeMass P X ∧
      pisotWordRate (prefixNu P X) ≤ (2 : ℝ)^wordExponent * pisotTripleLogRate X ∧
        5 / sqrt X ≤ 10 * pisotTripleLogRate X := by
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hscale : exp (exp ((max 0 mass + 2 * max 0 error + 2) / density)) ≤ X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have htriple : exp (exp (exp (pisotLogLogNuThreshold density))) ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hLL := (log_log_ge_of_exp_exp_le hscale).1
  have hnum := (div_le_iff₀ hdensity).mp hLL
  have hm0 := le_max_left (0 : ℝ) mass
  have hm := le_max_right (0 : ℝ) mass
  have he0 := le_max_left (0 : ℝ) error
  have he := le_max_right (0 : ℝ) error
  have hmass : mass ≤ activeMass P X := by nlinarith
  have hhalf : (density / 2) * log (log X) ≤ activeMass P X - 1 := by nlinarith
  have hLLexp := (log_log_ge_of_exp_exp_le htriple).1
  have hLL0 : 0 < log (log X) := (exp_pos _).trans_le hLLexp
  have hL := log_le_log (exp_pos (pisotLogLogNuThreshold density)) hLLexp
  rw [log_exp] at hL
  change pisotLogLogNuThreshold density ≤ tripleLog X at hL
  have hLmono : 2 * exp (2 / budgetExponent) ≤ tripleLog X := (le_max_left _ _).trans hL
  have hLexp : 2 * exp 1 ≤ tripleLog X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLshift : 2 * max 0 (-log (density / 2)) ≤ tripleLog X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hdhalf : 0 < density / 2 := half_pos hdensity
  have hlogmass := log_le_log (mul_pos hdhalf hLL0) hhalf
  rw [log_mul hdhalf.ne' hLL0.ne'] at hlogmass
  have hv : tripleLog X / 2 ≤ prefixNu P X := by
    change log (density / 2) + tripleLog X ≤ prefixNu P X at hlogmass
    have hs := le_max_right (0 : ℝ) (-log (density / 2))
    linarith
  have hL2 : 2 ≤ tripleLog X := by
    have hh := one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hmono : exp (2 / budgetExponent) ≤ tripleLog X / 2 := by linarith
  have hrate := (pisotWordRate_antitoneOn hmono (hmono.trans hv) hv).trans (pisotWordRate_half_le hL2)
  have hLpos : 0 < tripleLog X := by linarith
  have hlogX := (log_log_ge_of_exp_exp_le htriple).2
  have hLlog : tripleLog X ≤ log X :=
    (log_le_self hLL0.le).trans (log_le_self hlogX.le)
  have hroot0 : 0 < sqrt X := sqrt_pos.2 hX0
  have hlogsqrt := log_sqrt hX0.le
  have hrootbound := log_le_self (sqrt_nonneg X)
  have hLroot : tripleLog X ≤ 2 * sqrt X := by linarith
  have hfrac : 1 / sqrt X ≤ 2 / tripleLog X := by
    apply (div_le_div_iff₀ hroot0 hLpos).mpr
    simpa using hLroot
  have hinv := inv_le_wordRate (show exp 1 ≤ tripleLog X by
    have hh := exp_pos (1 : ℝ)
    linarith)
  have hbound : 5 / sqrt X ≤ 10 * pisotTripleLogRate X := by
    unfold pisotTripleLogRate
    calc
      _ = 5 * (1 / sqrt X) := by ring
      _ ≤ 5 * (2 / tripleLog X) := mul_le_mul_of_nonneg_left hfrac (by norm_num)
      _ = 10 * (1 / tripleLog X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hinv.trans (wordRate_le_pisotWordRate (show exp 1 ≤ tripleLog X by
          have hh := exp_pos (1 : ℝ)
          linarith))) (by norm_num)
  exact ⟨hmass, hrate, hbound⟩

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.pisotWordRate_half_le
#print axioms LambertDigits.Pisot.Rates.pisot_loglog_mass_and_rate_comparison_at
