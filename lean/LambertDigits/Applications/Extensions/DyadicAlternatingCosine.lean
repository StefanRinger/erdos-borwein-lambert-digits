import LambertDigits.Applications.Extensions.DyadicAlternatingKernel

/-! Real parts of the exact complex dyadic kernel. -/
noncomputable section
open scoped BigOperators
open Finset
namespace LambertDigits.Applications.Extensions

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the dyadic root
written with its actual real angle. -/
theorem dyadicFourierRootRealAngle (j u : ℕ) :
    dyadicFourierRoot j u = Complex.exp
      (Complex.I * ((2 * Real.pi * (u : ℝ) / (2 : ℝ) ^ j : ℝ) : ℂ)) := by
  unfold dyadicFourierRoot
  congr 1
  push_cast
  ring

/-- Paper: prop:carry-phase-d4 (Proposition D.2), unit norm. -/
theorem dyadicFourierRootNorm (j u : ℕ) : ‖dyadicFourierRoot j u‖ = 1 := by
  rw [dyadicFourierRootRealAngle]
  exact Complex.norm_exp_I_mul_ofReal _

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the literal
linear small-angle estimate with no reduction of the original mark. -/
theorem dyadicFourierRootDistanceLe (j u : ℕ) :
    ‖1 - dyadicFourierRoot j u‖ ≤ 2 * Real.pi * (u : ℝ) / (2 : ℝ) ^ j := by
  rw [norm_sub_rev, dyadicFourierRootRealAngle]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le
    (x := 2 * Real.pi * (u : ℝ) / (2 : ℝ) ^ j)
  have hnonneg : 0 ≤ 2 * Real.pi * (u : ℝ) / (2 : ℝ) ^ j := by positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using h

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the actual
paired Fourier bound. It holds for every column and is used in the tail. -/
theorem dyadicAlternatingNormLe (R j u : ℕ) (hR : 1 ≤ R) :
    ‖alternatingComplexMean R (dyadicFourierRoot j u)‖ ≤
      Real.pi * (u : ℝ) / (2 : ℝ) ^ j := by
  calc
    _ ≤ ‖1 - dyadicFourierRoot j u‖ / 2 :=
      alternatingComplexMeanNormLe R hR _ (dyadicFourierRootNorm j u)
    _ ≤ (2 * Real.pi * (u : ℝ) / (2 : ℝ) ^ j) / 2 :=
      div_le_div_of_nonneg_right (dyadicFourierRootDistanceLe j u) (by norm_num)
    _ = _ := by ring

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the real
alternating cosine kernel, with the original dyadic angle. -/
def dyadicAlternatingCosine (R j u : ℕ) : ℝ :=
  (∑ k ∈ range (2 ^ R), (-1 : ℝ) ^ k *
    Real.cos (2 * Real.pi * (k : ℝ) * (u : ℝ) / (2 : ℝ) ^ j)) /
      (2 : ℝ) ^ R

/-- Paper: prop:carry-phase-d4 (Proposition D.2), powers of the
dyadic root have exactly the real angle in the Fourier formula. -/
theorem dyadicFourierRootPower (j u k : ℕ) :
    dyadicFourierRoot j u ^ k = Complex.exp
      (((2 * Real.pi * (k : ℝ) * (u : ℝ) / (2 : ℝ) ^ j : ℝ) : ℂ) *
        Complex.I) := by
  rw [dyadicFourierRootRealAngle, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the real
kernel is the real part of the proved complex geometric mean. -/
theorem dyadicAlternatingCosineEqReal (R j u : ℕ) :
    dyadicAlternatingCosine R j u =
      (alternatingComplexMean R (dyadicFourierRoot j u)).re := by
  unfold dyadicAlternatingCosine alternatingComplexMean
  have hcast : (2 : ℂ) ^ R = ((2 : ℝ) ^ R : ℝ) := by push_cast; rfl
  rw [hcast, Complex.div_ofReal_re, Complex.re_sum]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [show -dyadicFourierRoot j u = (-1 : ℂ) * dyadicFourierRoot j u by ring,
    mul_pow, dyadicFourierRootPower]
  have hpow : (-1 : ℂ) ^ k = ((-1 : ℝ) ^ k : ℝ) := by push_cast; rfl
  rw [hpow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.exp_ofReal_mul_I_re]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), exact first
real Fourier column for every odd original mark. -/
theorem dyadicAlternatingCosineFirst (R u : ℕ) (hu : Odd u) :
    dyadicAlternatingCosine R 1 u = 1 := by
  rw [dyadicAlternatingCosineEqReal, dyadicAlternatingFirst R u hu]
  rfl

/-- Paper: prop:carry-phase-d4 (Proposition D.2), finite real
orthogonality over all columns 2 through R. -/
theorem dyadicAlternatingCosineMiddle (R j u : ℕ) (hj : 2 ≤ j) (hjR : j ≤ R)
    (hu : Odd u) : dyadicAlternatingCosine R j u = 0 := by
  rw [dyadicAlternatingCosineEqReal, dyadicAlternatingMiddle R j u hj hjR hu]
  rfl

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the
quantitative real tail estimate, uniform in the averaging length. -/
theorem dyadicAlternatingCosineAbsLe (R j u : ℕ) (hR : 1 ≤ R) :
    |dyadicAlternatingCosine R j u| ≤ Real.pi * (u : ℝ) / (2 : ℝ) ^ j := by
  rw [dyadicAlternatingCosineEqReal]
  exact (Complex.abs_re_le_norm _).trans (dyadicAlternatingNormLe R j u hR)

end LambertDigits.Applications.Extensions
