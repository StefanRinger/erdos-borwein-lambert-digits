import LambertDigits.Partial.GaussianUnitSeriesTails
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Positive local factors and their logarithmic Gaussian tails -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Partial

/-- Paper: eq:gaussian-unit-mass (Equation G.6), all exact local
factors are at least one, because the zero-th summand equals one.
-/
theorem gaussianUnitLocalSeriesGeOne {p d : ℕ} (hp : 2 ≤ p) (hd : 0 < d) :
    1 ≤ gaussianUnitLocalSeries p d := by
  have h := (gaussianUnitLocalSeriesSummable hp hd).le_tsum 0
    (fun k _ => by positivity)
  simpa only [Nat.pow_zero, Nat.sub_self, Nat.mul_zero, pow_zero,
    gaussianUnitLocalSeries] using h

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the finite ramified
factor is a lower bound for the actual convergent local series.
-/
theorem gaussianUnitTwoCutLeSeries :
    (gaussianUnitTwoCut : ℝ) ≤ gaussianUnitLocalSeries 2 1 := by
  have h := (gaussianUnitLocalSeriesSummable (by decide : 2 ≤ (2:ℕ))
    (by decide : 0 < (1:ℕ))).sum_le_tsum (range 5) (fun k _ => by positivity)
  norm_num [Finset.sum_range_succ, gaussianUnitTwoCut, gaussianUnitLocalSeries] at h ⊢
  exact h

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the finite inert
factor is a lower bound for its actual convergent local series.
-/
theorem gaussianUnitOddCutLeSeries {p : ℕ} (hp : 2 ≤ p) :
    (gaussianUnitOddCut p : ℝ) ≤ gaussianUnitLocalSeries p 2 := by
  have h := (gaussianUnitLocalSeriesSummable hp
    (by decide : 0 < (2:ℕ))).sum_le_tsum (range 3) (fun k _ => by positivity)
  norm_num [Finset.sum_range_succ, gaussianUnitOddCut, gaussianUnitLocalSeries, inv_pow] at h ⊢
  exact h

/-- Paper: eq:gaussian-unit-mass (Equation G.6), each inert Euler
factor has logarithm between zero and the exact majorant 2/p^4.
-/
theorem gaussianUnitOddLogBound {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ Real.log (gaussianUnitLocalSeries p 2) ∧
      Real.log (gaussianUnitLocalSeries p 2) ≤ 2 / (p : ℝ)^4 := by
  have hge := gaussianUnitLocalSeriesGeOne hp (by decide : 0 < (2:ℕ))
  have hpos : 0 < gaussianUnitLocalSeries p 2 := lt_of_lt_of_le zero_lt_one hge
  refine ⟨Real.log_nonneg hge, ?_⟩
  have htail := gaussianUnitLocalSeriesTail hp (by decide : 0 < (2:ℕ)) 1
  norm_num [Finset.sum_range_succ, inv_pow] at htail
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hinv : (p : ℝ)⁻¹ ≤ 1/2 := by
    simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<2) hpR
  have hden : 0 < 1-(p : ℝ)⁻¹ := by linarith
  have hpow : 0 ≤ ((p : ℝ)^4)⁻¹ := by positivity
  have hfactor : ((p : ℝ)^4)⁻¹ / (1-(p : ℝ)⁻¹) ≤ 2 / (p : ℝ)^4 := by
    apply (div_le_iff₀ hden).mpr
    rw [div_eq_mul_inv]
    nlinarith
  have hlog := Real.log_le_sub_one_of_pos hpos
  linarith

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the accumulated
odd-prime logarithmic correction is controlled without changing any local factor.
-/
theorem gaussianUnitFiniteOddLogBound (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    ∑ p ∈ P, Real.log (gaussianUnitLocalSeries p 2) ≤
      ∑ p ∈ P, 2 / (p : ℝ)^4 := by
  exact Finset.sum_le_sum (fun p hp => (gaussianUnitOddLogBound (hP p hp)).2)

end LambertDigits.Partial
#print axioms LambertDigits.Partial.gaussianUnitLocalSeriesGeOne
#print axioms LambertDigits.Partial.gaussianUnitTwoCutLeSeries
#print axioms LambertDigits.Partial.gaussianUnitOddCutLeSeries
#print axioms LambertDigits.Partial.gaussianUnitOddLogBound
#print axioms LambertDigits.Partial.gaussianUnitFiniteOddLogBound
