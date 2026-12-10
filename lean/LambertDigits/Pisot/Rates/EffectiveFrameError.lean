import LambertDigits.Pisot.Rates.EffectiveAlphabet
import LambertDigits.Pisot.Rates.EffectiveRemainder
import LambertDigits.Rates.Pisot.Arithmetic.FrameBudget

/-! # A literal finite bound for the integrated frame errors -/

noncomputable section
open Finset Real LambertDigits.Normality.Divergence LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Foundations.Entropy LambertDigits.Rates LambertDigits.Rates.Pisot
open LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic
open scoped Classical

namespace LambertDigits.Pisot.Rates
variable {a q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

/-- The finite mass needed by all non-gain frame error terms. -/
def frameErrorMassThreshold (d : MStarDataDiv a) (padding : ℝ)
    (D : StableEigenlinesDecomposition A β) (J : ℕ) : ℝ :=
  max (signedArithmeticMassThreshold d padding) (4*spectralAlphabetCoefficient D J)

/-- `thm:rate-pisot`: the explicit integrated entropy coefficient.
-/
def frameErrorCoefficient (D : StableEigenlinesDecomposition A β) (J : ℕ) (CG : ℝ) : ℝ :=
  CG*logb 2 β+12*(logb 2 β+1)+LambertDigits.Rates.Effective.explicitRemainderConstant+5+
    4*spectralAlphabetCoefficient D J

theorem frameErrorCoefficient_pos (hβ : 1 < β) (D : StableEigenlinesDecomposition A β)
    (J : ℕ) {CG : ℝ} (hCG : 0 < CG) : 0 < frameErrorCoefficient D J CG := by
  have hb : 0 < logb 2 β := logb_pos (by norm_num) hβ
  have hc := spectralAlphabetCoefficient_pos D J
  have hr := LambertDigits.Rates.Effective.explicitRemainderConstant_pos
  unfold frameErrorCoefficient
  positivity

/-- The exponential error is below the budget at every larger arithmetic mass. -/
theorem exp_neg_mass_le_budget_of_mass (d : MStarDataDiv a) (Y : ℕ)
    (hmass : LambertDigits.Rates.Effective.arithmeticMassThreshold d 2 ≤ lambda d Y) :
    exp (-lambda d Y) ≤ budgetWeight (nu d Y) := by
  have hm := d.activeScale_pos (Y : ℝ)
  have he : lambda d Y ≤ exp (lambda d Y) := by linarith [add_one_le_exp (lambda d Y)]
  rw [exp_neg, ←one_div]
  exact (one_div_le_one_div_of_le hm he).trans
    (LambertDigits.Rates.Effective.inv_lambda_le_budget_at d Y
      (LambertDigits.Rates.Effective.nu_ge_exp_one_of_mass d 2 Y hmass))

/-- `thm:rate-pisot`: every non-gain error is bounded at
each scale passing the displayed mass test, with no eventual premise.
-/
theorem frame_error_of_mass (d : MStarDataDiv a) (padding bottom : ℝ)
    (hβ : 1 < β) (D : StableEigenlinesDecomposition A β)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (κ : ℝ) (J : ℕ) (hJ : 0 < J)
    (CG : ℝ) (Y : ℕ)
    (hmass : frameErrorMassThreshold d padding D J ≤ lambda d Y) :
    LambertDigits.Rates.Parry.integratedFrameError
      (multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y)
      (spectralAlphabet D J (multiplicativeEll d padding Y))
      (logb 2 β) (Y : ℝ) (4/lambda d Y^4)
      (LambertDigits.Rates.Effective.explicitRemainderConstant*budgetWeight (nu d Y))
      (3*exp (-lambda d Y)) (CG*budgetWeight (nu d Y)) ≤
      frameErrorCoefficient D J CG*budgetWeight (nu d Y) := by
  have ha := signed_arithmetic_old_tests d padding Y ((le_max_left _ _).trans hmass)
  have hn := LambertDigits.Rates.Effective.nu_ge_exp_one_of_mass d 2 Y ha
  have hn1 : 1 ≤ nu d Y := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hn
  obtain ⟨hcap0, hcap, hexcess⟩ := spectralAlphabet_budget_of_mass d hβ D J Y ha
    ((le_max_right _ _).trans hmass)
  have htv := LambertDigits.Rates.Effective.meanTV_error_le_budget_at d Y hn
  have hpos := LambertDigits.Rates.Effective.sourceBoundary_le_budget_of_mass d 2 Y ha
  have hi := LambertDigits.Rates.Effective.inverse_ell_le_budget_at d Y hn
  have he := exp_neg_mass_le_budget_of_mass d Y ha
  let W := budgetWeight (nu d Y)
  let cap := logb 2 (spectralAlphabet D J (multiplicativeEll d padding Y) : ℝ)/
    multiplicativeEll d padding Y
  have hW : 0 ≤ W := budgetWeight_nonneg hn1
  have hp : LambertDigits.Rates.positionsError
      (multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y) (Y : ℝ) ≤
      8*W := by
    rw [natFrameworkScale_positionsError_eq]
    have hh := mul_le_mul_of_nonneg_left hpos (by norm_num : (0 : ℝ) ≤ 4)
    convert hh using 1 <;> ring
  have hsum : 4/lambda d Y^4+LambertDigits.Rates.positionsError
      (multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y) (Y : ℝ) ≤
      12*W := by
    change 4/lambda d Y^4 ≤ 4*W at htv
    linarith
  have hprod := mul_le_mul hsum hcap hcap0 (show 0 ≤ 12*W by positivity)
  have hrec : 3*exp (-lambda d Y) ≤ 3*W :=
    mul_le_mul_of_nonneg_left he (by norm_num)
  have hflag : 2/(multiplicativeEll d padding Y : ℝ) ≤ 2*W := by
    have hh := mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 2)
    convert hh using 1 <;> ring
  change cap-logb 2 β ≤ (4*spectralAlphabetCoefficient D J)*W at hexcess
  change _ ≤ frameErrorCoefficient D J CG*W
  unfold LambertDigits.Rates.Parry.integratedFrameError
  change (CG*W)*logb 2 β+_*cap+LambertDigits.Rates.Effective.explicitRemainderConstant*W+_+
    2/(multiplicativeEll d padding Y : ℝ)+(cap-logb 2 β) ≤ _
  unfold frameErrorCoefficient
  change _ ≤ (CG*logb 2 β+12*(logb 2 β+1)+LambertDigits.Rates.Effective.explicitRemainderConstant+5+
    4*spectralAlphabetCoefficient D J)*W
  nlinarith only [hprod, hrec, hflag, hexcess]

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.frameErrorCoefficient_pos
#print axioms LambertDigits.Pisot.Rates.exp_neg_mass_le_budget_of_mass
#print axioms LambertDigits.Pisot.Rates.frame_error_of_mass
