import LambertDigits.Arithmetic.Model.KernelBound

/-! # The finite exponential comparison at an arbitrary phase intensity -/
noncomputable section
open Real
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the elementary
exponential step for a phase intensity β, including β=0.  This generalizes
the existing intensity-one comparison without changing the kernel contract. -/
theorem phaseVoidExponentialLowerBound {β kap alpha theta : ℝ}
    (hβ : 0 ≤ β) (ht0 : 0 ≤ theta) (ht4 : theta ≤ 1 / 4)
    (hk : kap ≤ β + theta) (ha : 1 - theta ≤ alpha)
    (hh : LambertDigits.Arithmetic.Model.binaryEntropy alpha ≤ theta) :
    Real.exp (-β) - (2 * β + 4) * theta ≤
      Real.exp (-(kap + LambertDigits.Arithmetic.Model.binaryEntropy alpha) / alpha) := by
  have hap : 0 < alpha := by linarith
  have hL : 0 ≤ β + (2 * β + 4) * theta := by positivity
  have hmul := mul_le_mul_of_nonneg_left ha hL
  have hquad : 2 * theta ^ 2 ≤ theta := by nlinarith
  have hscaledQuad := mul_le_mul_of_nonneg_left hquad (by linarith : 0 ≤ β + 2)
  have hratio : (kap + LambertDigits.Arithmetic.Model.binaryEntropy alpha) / alpha ≤
      β + (2 * β + 4) * theta := by
    apply (div_le_iff₀ hap).mpr
    nlinarith
  have hmon : Real.exp (-(β + (2 * β + 4) * theta)) ≤
      Real.exp (-(kap + LambertDigits.Arithmetic.Model.binaryEntropy alpha) / alpha) := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_div] using neg_le_neg hratio
  have htangent := Real.add_one_le_exp (-(2 * β + 4) * theta)
  have hepos : 0 ≤ Real.exp (-β) := (Real.exp_pos _).le
  have heone : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hscaled := mul_le_mul_of_nonneg_left htangent hepos
  have hlast : Real.exp (-β) - (2 * β + 4) * theta ≤
      Real.exp (-β) * (1 - (2 * β + 4) * theta) := by
    have hnon := mul_nonneg (sub_nonneg.mpr heone)
      (mul_nonneg (by linarith : 0 ≤ 2 * β + 4) ht0)
    nlinarith
  calc
    _ ≤ Real.exp (-β) * (1 - (2 * β + 4) * theta) := hlast
    _ ≤ Real.exp (-β) * Real.exp (-(2 * β + 4) * theta) := by nlinarith
    _ = Real.exp (-(β + (2 * β + 4) * theta)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := hmon

end LambertDigits.Additive
#print axioms LambertDigits.Additive.phaseVoidExponentialLowerBound
