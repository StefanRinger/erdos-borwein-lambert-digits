import LambertDigits.Rates.Pisot.Arithmetic.FrameScale
import LambertDigits.Rates.Pisot.Arithmetic.RemainderRate
import LambertDigits.Rates.Pisot.AlphabetScales
import LambertDigits.Rates.Parry.IntegratedFrame

/-! Literal optimized Pisot frame errors, apart from the separately supplied retained gain. -/
noncomputable section
open Finset Filter Real MeasureTheory LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open LambertDigits.Normality.Divergence (MStarDataDiv)
open scoped Classical Topology BigOperators
namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a q : ℕ}

theorem natFrameworkScale_meanRemainderEntropy_eq (d : MStarDataDiv a) (padding bottom : ℝ)
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q→ℝ) (kernel : ℕ→Fin q→ℝ)
    (κ : ℝ) (J : ℕ) (hJ : 0<J) (Y : ℕ) :
    (multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y).meanRemainderEntropy=
      multiplicativeMeanRemainderEntropy d padding Y := rfl

theorem natFrameworkScale_positionsError_eq (d : MStarDataDiv a) (padding bottom : ℝ)
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q→ℝ) (kernel : ℕ→Fin q→ℝ)
    (κ : ℝ) (J : ℕ) (hJ : 0<J) (Y : ℕ) :
    LambertDigits.Rates.positionsError (multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y) (Y:ℝ)=
      4*((LambertDigits.Rates.Arithmetic.Q d Y:ℝ)+(LambertDigits.Rates.Arithmetic.D d Y:ℝ))/(LambertDigits.Rates.Arithmetic.N d Y:ℝ) := by
  simp only [LambertDigits.Rates.positionsError,FrameworkScale.N,multiplicativeNatFrameworkScale,
    modulus_eq_active,multiplicativeD,LambertDigits.Rates.Arithmetic.N,Nat.cast_mul,
    framework_modulus_eq_dilation_crt_modulus,LambertDigits.Rates.Arithmetic.Q]

/-- The exponentially small actual M3 error fits the same optimized budget. -/
theorem exp_neg_mass_le_budget_eventually (d : MStarDataDiv a) :
    ∀ᶠ Y in atTop, exp (-LambertDigits.Rates.Arithmetic.lambda d Y)≤budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y) := by
  filter_upwards [LambertDigits.Rates.Arithmetic.inv_lambda_le_budget_eventually d] with Y hb
  have hm := d.activeScale_pos (Y:ℝ)
  have he : LambertDigits.Rates.Arithmetic.lambda d Y≤exp (LambertDigits.Rates.Arithmetic.lambda d Y) := by
    linarith [add_one_le_exp (LambertDigits.Rates.Arithmetic.lambda d Y)]
  rw [exp_neg,←one_div]
  exact (one_div_le_one_div_of_le hm he).trans hb

/-- All actual non-gain errors in F1 have the corrected quantitative budget. -/
theorem natFrameworkScale_error_budget (d : MStarDataDiv a) (padding bottom : ℝ)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q→ℝ) (kernel : ℕ→Fin q→ℝ) (κ : ℝ) (J : ℕ) (hJ : 0<J)
    {CG : ℝ} (hCG : 0<CG) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y in atTop,
      LambertDigits.Rates.Parry.integratedFrameError
        (multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y)
        (quantitativeMatrixAlphabetK hA J (multiplicativeEll d padding Y))
        (logb 2 β) (Y:ℝ) (4/LambertDigits.Rates.Arithmetic.lambda d Y^4)
        (LambertDigits.Rates.Arithmetic.remainderRateConstant 104*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y))
        (3*exp (-LambertDigits.Rates.Arithmetic.lambda d Y))
        (CG*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y))≤C*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y) := by
  obtain ⟨CK,hCK,hK⟩ := quantitativeMatrixAlphabetK_budget_eventually d hA J hJ
  have hh : 0<logb 2 β := logb_pos (by norm_num) hA.1
  let CW := LambertDigits.Rates.Arithmetic.remainderRateConstant 104
  have hCW : 0<CW := LambertDigits.Rates.Arithmetic.remainderRateConstant_pos (by norm_num)
  let C := CG*logb 2 β+12*(logb 2 β+1)+CW+5+CK
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  have hKsmall := ((budgetWeight_tendsto_zero.comp (LambertDigits.Rates.Arithmetic.nu_tendsto d)).const_mul CK).eventually_le_const
    (by norm_num : CK*0<(1:ℝ))
  filter_upwards [hK,hKsmall,LambertDigits.Rates.Arithmetic.meanTV_error_le_budget_eventually d,
    LambertDigits.Rates.Arithmetic.sourceBoundary_le_budget_eventually d,
    LambertDigits.Rates.Arithmetic.inverse_ell_le_budget_eventually d,
    exp_neg_mass_le_budget_eventually d,
    (LambertDigits.Rates.Arithmetic.nu_tendsto d).eventually_ge_atTop 1]
      with Y hK hKs htv hpos hi he hnu
  let W := budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y)
  let cap := logb 2 (quantitativeMatrixAlphabetK hA J (multiplicativeEll d padding Y):ℝ)/
    multiplicativeEll d padding Y
  have hW : 0≤W := budgetWeight_nonneg hnu
  change CK*W≤1 at hKs
  have hc : cap≤logb 2 β+1 := by
    have hh:=hK.2
    change cap-logb 2 β≤CK*W at hh
    linarith [hh]
  have hp0 : 0≤LambertDigits.Rates.positionsError
      (multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y) (Y:ℝ) := by
    rw [natFrameworkScale_positionsError_eq]
    positivity
  have hp : LambertDigits.Rates.positionsError
      (multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y) (Y:ℝ)≤8*W := by
    rw [natFrameworkScale_positionsError_eq]
    have hp := mul_le_mul_of_nonneg_left hpos (by norm_num : (0:ℝ)≤4)
    convert hp using 1 <;> ring
  have hsum : 4/LambertDigits.Rates.Arithmetic.lambda d Y^4+
      LambertDigits.Rates.positionsError (multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y) (Y:ℝ)≤12*W := by
    change 4/LambertDigits.Rates.Arithmetic.lambda d Y^4≤4*W at htv
    linarith
  have hprod := mul_le_mul hsum hc (show 0≤cap by
    have h := hK.1
    change 0≤cap-logb 2 β at h
    linarith) (show 0≤12*W by positivity)
  have hrec : 3*exp (-LambertDigits.Rates.Arithmetic.lambda d Y)≤3*W := by
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  have hflag : 2/(multiplicativeEll d padding Y:ℝ)≤2*W := by
    have h := mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ)≤2)
    convert h using 1 <;> ring
  have hk := hK.2
  change cap-logb 2 β≤CK*W at hk
  change _≤C*W
  unfold LambertDigits.Rates.Parry.integratedFrameError
  change (CG*W)*logb 2 β+_ *cap+CW*W+_+2/(multiplicativeEll d padding Y:ℝ)+(cap-logb 2 β)≤C*W
  dsimp only [C]
  nlinarith only [hprod,hrec,hflag,hk]

end LambertDigits.Rates.Pisot.Arithmetic
