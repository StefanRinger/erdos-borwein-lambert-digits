import LambertDigits.Foundations.Analytic.ComplexMatrixMoment
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.MatrixSpectralTail

noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- The spectral radius of the actual complex matrix operator, in real coordinates. -/
def complexMatrixSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) : ℝ :=
  (spectralRadius ℂ (matrixOperator A)).toReal

/-- Paper: as:norm, the complex spectral power is bounded by the exact unnormalized Hilbert--Schmidt moment.
-/
theorem complexMatrixSpectralPower {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (k : ℕ) (hk : 0 < k) :
    complexMatrixSpectralRadius A ^ (2*k) ≤ matrixHilbertSchmidtSq (A ^ k) := by
  let T := matrixOperator A
  have hp := (spectrum.spectralRadius_pow_le (𝕜 := ℂ) T k (by omega)).trans
    (spectralRadius_le_nnnorm (𝕜 := ℂ) (T ^ k))
  have hr : complexMatrixSpectralRadius A ^ k ≤ ‖T ^ k‖ := by
    have ht := ENNReal.toReal_mono (by exact ENNReal.coe_ne_top) hp
    simpa only [complexMatrixSpectralRadius, ENNReal.toReal_pow, ENNReal.coe_toReal,
      coe_nnnorm] using ht
  have hm := hr.trans (complexMatrixOperatorPowerNorm A k)
  have hn : 0 ≤ complexMatrixSpectralRadius A ^ k := pow_nonneg ENNReal.toReal_nonneg _
  have hs := (sq_le_sq₀ hn (Real.sqrt_nonneg _)).mpr hm
  rw [Real.sq_sqrt (complexMatrixHilbertSchmidtNonnegative _)] at hs
  simpa only [Nat.mul_comm 2 k, pow_mul] using hs

/-- Paper: as:norm, Markov for the actual complex moment gives exactly the printed exceptional fraction exp(-2k), without a self-adjointness assumption on H.
-/
theorem finiteLawComplexMatrixSpectralTail {V Ω : Type*}
    [Fintype V] [DecidableEq V] [Fintype Ω]
    (μ : FiniteLaw Ω) (A : Ω → Matrix V V ℂ) (k : ℕ) (hk : 0 < k)
    (B : ℝ) (hB : 0 < B)
    (hmoment : μ.average (fun x => matrixHilbertSchmidtSq (A x ^ k)) ≤ B ^ (2*k)) :
    μ.probability (fun x => Real.exp 1 * B < complexMatrixSpectralRadius (A x)) ≤
      Real.exp (-(2*k : ℕ)) := by
  have hden : 0 < (Real.exp 1 * B) ^ (2*k) := pow_pos (mul_pos (Real.exp_pos _) hB) _
  calc
    _ ≤ μ.average (fun x => matrixHilbertSchmidtSq (A x ^ k) / (Real.exp 1 * B) ^ (2*k)) := by
      apply μ.average_mono
      intro x
      by_cases hx : Real.exp 1 * B < complexMatrixSpectralRadius (A x)
      · rw [ite_eq_left hx]
        apply (one_le_div hden).mpr
        exact (pow_le_pow_left₀ (by positivity) hx.le _).trans
          (complexMatrixSpectralPower (A x) k hk)
      · rw [ite_eq_right hx]
        exact div_nonneg (complexMatrixHilbertSchmidtNonnegative _) hden.le
    _ = μ.average (fun x => matrixHilbertSchmidtSq (A x ^ k)) / (Real.exp 1 * B) ^ (2*k) := by
      simp only [div_eq_mul_inv, μ.average_mul_const]
    _ ≤ B ^ (2*k) / (Real.exp 1 * B) ^ (2*k) :=
      div_le_div_of_nonneg_right hmoment hden.le
    _ = ((Real.exp 1) ^ (2*k))⁻¹ := by
      rw [mul_pow]
      field_simp
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      simp

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.complexMatrixSpectralPower
#print axioms LambertDigits.Foundations.Analytic.finiteLawComplexMatrixSpectralTail
