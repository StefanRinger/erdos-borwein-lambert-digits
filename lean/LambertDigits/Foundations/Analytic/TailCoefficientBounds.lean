import LambertDigits.Normality.Divergence.Growth
import LambertDigits.Normality.Divergence.ActiveMoment
import LambertDigits.Profiles.Adaptive.WindowTailGrowth

/-! Pointwise coefficient bounds from growth and factor-count comparisons. -/
noncomputable section
open Finset LambertDigits.Normality.Divergence LambertDigits.Profiles.Adaptive
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: tail:eta, the specified fractional moment,
with the original exceptional growth constant retained.
-/
theorem activeCoefficientTailBound {a : ℕ} (d : MStarDataDiv a) (n : ℕ) :
    |(d.coeff n : ℝ)| ^ d.tailExponent ≤
      d.growthConstant ^ d.tailExponent * (2 : ℝ) ^ ArithmeticFunction.cardFactors n := by
  have hK0 : 0 ≤ d.K := (by norm_num : (0 : ℝ) ≤ 2).trans d.two_le_K
  have h := Real.rpow_le_rpow (abs_nonneg _) (d.exponentialBound n)
    d.tailExponent_pos.le
  rw [Real.mul_rpow d.growthConstant_pos.le (pow_nonneg hK0 _),
    d.growth_rpow_tailExponent] at h
  have hc : ArithmeticFunction.cardFactors n =
      ∑ p ∈ n.factorization.support, n.factorization p := by
    simp only [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum]
  rw [hc]
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 2) _)
    (Real.rpow_nonneg d.growthConstant_pos.le _))

/-- Paper: tail:eta, both literal bounds for the whole
multiplicative class, at every positive integer.
-/
theorem activeCoefficientTailBounds {a : ℕ} (d : MStarDataDiv a) :
    0 < d.tailExponent ∧ d.tailExponent ≤ 1 ∧
      ∀ n : ℕ, 0 < n →
        |(d.coeff n : ℝ)| ^ d.tailExponent ≤
            d.growthConstant ^ d.tailExponent * (2 : ℝ) ^ ArithmeticFunction.cardFactors n ∧
        |(d.coeff n : ℝ)| ≤ d.growthConstant * (n : ℝ) ^ ⌈d.K⌉₊ :=
  ⟨d.tailExponent_pos, d.tailExponent_le_one,
    fun n hn => ⟨activeCoefficientTailBound d n, d.polynomialBound hn⟩⟩

/-- Paper: tail:eta, both literal bounds for every
additive-class coefficient, with eta_0 exactly one.
-/
theorem additiveCoefficientTailBounds {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ k : ℕ, |(ψ k : ℝ)| ≤ C * (2 : ℝ) ^ k)
    {n : ℕ} (hn : 0 < n) :
    |(ψ (f n) : ℝ)| ^ (1 : ℝ) ≤
        C ^ (1 : ℝ) * (2 : ℝ) ^ ArithmeticFunction.cardFactors n ∧
      |(ψ (f n) : ℝ)| ≤ C * (n : ℝ) ^ (1 : ℕ) := by
  have hfΩ : f n ≤ ArithmeticFunction.cardFactors n := by
    rcases hf with rfl | rfl
    · exact distinctFactorsLeFactors n
    · exact le_rfl
  constructor
  · simpa only [Real.rpow_one] using (hψ (f n)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hfΩ) hC)
  · simpa only [pow_one] using profileCoefficientLinearBound hf hC hψ hn.ne'

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.activeCoefficientTailBound
#print axioms LambertDigits.Foundations.Analytic.activeCoefficientTailBounds
#print axioms LambertDigits.Foundations.Analytic.additiveCoefficientTailBounds
