import LambertDigits.Rates.Pisot.AlphabetRate
import LambertDigits.Rates.BasicRates
import LambertDigits.Rates.MertensGlobal

/-! The finite matrix-alphabet bound on the actual retained arithmetic length. -/
noncomputable section
open Filter Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot
variable {a q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

/-- The new explicit majorant also supplies the traditional qualitative M2 interface. -/
theorem quantitativeMatrixAlphabetK_rate (hA : IsPisotMatrix A β) (J : ℕ) :
    Tendsto (fun r : ℕ=>logb 2 (quantitativeMatrixAlphabetK hA J r:ℝ)/(r:ℝ))
      atTop (𝓝 (logb 2 β)) :=
  cubeAlphabetBound_rate
    (alphabetGrowthConstant_pos (Classical.choice hA.exists_spectralData).toStableEigenlinesDecomposition J) hA.1 q

/-- A finite elementary logarithmic bound for the true retained length. -/
theorem retained_log_ratio_le_inv_mass (d : MStarDataDiv a) (Y : ℕ) :
    log ((LambertDigits.Rates.Arithmetic.ell d Y:ℝ)+1)/(LambertDigits.Rates.Arithmetic.ell d Y:ℝ)≤
      4/LambertDigits.Rates.Arithmetic.lambda d Y := by
  have hm := d.activeScale_ge_two (Y:ℝ)
  change 2≤LambertDigits.Rates.Arithmetic.lambda d Y at hm
  have hmp : 0<LambertDigits.Rates.Arithmetic.lambda d Y := by linarith
  have hfloor := Nat.lt_floor_add_one (LambertDigits.Rates.Arithmetic.lambda d Y^2)
  change LambertDigits.Rates.Arithmetic.lambda d Y^2<(LambertDigits.Rates.Arithmetic.ell d Y:ℝ)+1 at hfloor
  have hfloor' : (LambertDigits.Rates.Arithmetic.ell d Y:ℝ)≤LambertDigits.Rates.Arithmetic.lambda d Y^2 :=
    Nat.floor_le (sq_nonneg _)
  have he : 0<(LambertDigits.Rates.Arithmetic.ell d Y:ℝ) :=
    hmp.trans_le (LambertDigits.Rates.Arithmetic.lambda_le_ell d Y)
  have hsqrt : sqrt ((LambertDigits.Rates.Arithmetic.ell d Y:ℝ)+1)≤2*LambertDigits.Rates.Arithmetic.lambda d Y := by
    apply (sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [sq_nonneg (LambertDigits.Rates.Arithmetic.lambda d Y)]
  have hlog := (LambertDigits.Rates.log_le_sqrt (by positivity : 0<(LambertDigits.Rates.Arithmetic.ell d Y:ℝ)+1)).trans hsqrt
  apply (div_le_div_iff₀ he hmp).mpr
  have hh := mul_le_mul_of_nonneg_right hlog hmp.le
  nlinarith [sq_nonneg (LambertDigits.Rates.Arithmetic.lambda d Y-2)]

/-- Actual matrix alphabet excess at the corrected quantitative budget scale. -/
theorem quantitativeMatrixAlphabetK_budget_eventually (d : MStarDataDiv a)
    (hA : IsPisotMatrix A β) (J : ℕ) (hJ : 0<J) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y in atTop,
      0≤logb 2 (quantitativeMatrixAlphabetK hA J (LambertDigits.Rates.Arithmetic.ell d Y):ℝ)/
        (LambertDigits.Rates.Arithmetic.ell d Y:ℝ)-logb 2 β ∧
      logb 2 (quantitativeMatrixAlphabetK hA J (LambertDigits.Rates.Arithmetic.ell d Y):ℝ)/
        (LambertDigits.Rates.Arithmetic.ell d Y:ℝ)-logb 2 β≤C*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y) := by
  obtain ⟨_,_,C,hC,hbound⟩ := quantitativeMatrixAlphabetK_spec hA J hJ
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [LambertDigits.Rates.Arithmetic.inv_lambda_le_budget_eventually d,
    d.wordLengthNat_tendsto.eventually_ge_atTop 1] with Y hb hl
  obtain ⟨h0,hbnd⟩ := hbound (LambertDigits.Rates.Arithmetic.ell d Y) hl
  have hh := mul_le_mul_of_nonneg_left (retained_log_ratio_le_inv_mass d Y) hC.le
  have hw := mul_le_mul_of_nonneg_left hb (show 0≤4*C by positivity)
  refine ⟨h0,?_⟩
  calc
    _ ≤ C*log ((LambertDigits.Rates.Arithmetic.ell d Y:ℝ)+1)/(LambertDigits.Rates.Arithmetic.ell d Y:ℝ) := hbnd
    _ ≤ C*(4/LambertDigits.Rates.Arithmetic.lambda d Y) := by simpa only [mul_div_assoc] using hh
    _ ≤ _ := by convert hw using 1 <;> ring

end LambertDigits.Rates.Pisot
