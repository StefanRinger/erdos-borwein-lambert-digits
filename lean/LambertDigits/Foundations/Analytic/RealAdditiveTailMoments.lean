import LambertDigits.Foundations.Analytic.RealResidueMoments
import LambertDigits.Profiles.Adaptive.WindowTailGrowth

/-! Real-source tail moments for the complete additive coefficient
class: either factor counter and arbitrary psi of exponential growth.
No profile regularity is imposed, and the moment exponent is exactly one. -/
noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Normality.Divergence LambertDigits.Profiles.Adaptive
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: tail:eta, the full additive class has
the polynomial growth required by the corresponding statement, with eta_0 exactly one.
-/
theorem realAdditiveCoefficientPolynomialGrowth {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ k : ℕ, |(ψ k : ℝ)| ≤ C * (2 : ℝ) ^ k) :
    ∃ T : ℝ, 0 ≤ T ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |(ψ (f n) : ℝ)| ≤ T * ((n : ℝ) + 1) ^ e := by
  refine ⟨C, hC, 1, ?_⟩
  intro n hn
  simpa only [pow_one] using
    (profileCoefficientLinearBound hf hC hψ hn.ne').trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hC)

/-- Paper: lem:tail (Lemma F.5), the complete additive prefix
moment for every real endpoint X, including arbitrary signed psi. -/
theorem realAdditivePrefixCoefficientMoment {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ k : ℕ, |(ψ k : ℝ)| ≤ C * (2 : ℝ) ^ k)
    (X : ℝ) (hX : 1 ≤ X) :
    (∑ n ∈ Ioc 0 ⌊X⌋₊, |(ψ (f n) : ℝ)|) ≤
      C * factorCountMeanConstant * X * (Real.log (2 * X)) ^ 2 := by
  have hfloor : 1 ≤ ⌊X⌋₊ := (Nat.one_le_floor_iff X).mpr hX
  have hfloorR : (1 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hfloor
  have hfloorX := Nat.floor_le (zero_le_one.trans hX)
  have hlog0 : 0 ≤ Real.log (2 * (⌊X⌋₊ : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hlogle : Real.log (2 * (⌊X⌋₊ : ℝ)) ≤ Real.log (2 * X) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlogsquare := pow_le_pow_left₀ hlog0 hlogle 2
  have hK0 := factorCountMeanConstantPos.le
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, C * (2 : ℝ) ^ f n :=
      sum_le_sum (fun n _ => hψ (f n))
    _ = C * ∑ n ∈ Ioc 0 ⌊X⌋₊, (2 : ℝ) ^ f n := (mul_sum _ _ _).symm
    _ ≤ C * (factorCountMeanConstant * (⌊X⌋₊ : ℝ) *
        (Real.log (2 * (⌊X⌋₊ : ℝ))) ^ 2) :=
      mul_le_mul_of_nonneg_left (hf.prefixExponentialMomentBound ⌊X⌋₊ hfloor) hC
    _ = C * factorCountMeanConstant * (⌊X⌋₊ : ℝ) *
        (Real.log (2 * (⌊X⌋₊ : ℝ))) ^ 2 := by ring
    _ ≤ C * factorCountMeanConstant * X *
        (Real.log (2 * (⌊X⌋₊ : ℝ))) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left hfloorX (mul_nonneg hC hK0)
    _ ≤ _ := mul_le_mul_of_nonneg_left hlogsquare (by positivity)

/-- Paper: lem:tail (Lemma F.5), every signed shift |j|≤N of the
actual ceiling read has the additive moment bound on the original real
residue mixture. Eta is one; the constant is independent of N,Q,e,j. -/
theorem realAdditiveResidueIntegerMomentBound {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ k : ℕ, |(ψ k : ℝ)| ≤ C * (2 : ℝ) ^ k)
    {N : ℝ} {Q : ℕ} (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    {e : ℕ} (he : 0 < e) :
    integerLocalShiftMomentBound
      (Pisot.entropySampleInBits (realResidueMixtureSample N Q hQ hN))
      (fun k => (ψ (f k) : ℝ)) (fun ω => ceilIndex e ω.2) 1
      ((8 * C * factorCountMeanConstant) * (e : ℝ) *
        (Real.log (8 * N)) ^ 2) N := by
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hprefix := realAdditivePrefixCoefficientMoment hf hC hψ (4 * N) (by linarith)
  have hh := realResidueIntegerMomentOfPrefix hQ hN he
    (fun k => (ψ (f k) : ℝ)) (η := 1) (by norm_num)
    (M := C * factorCountMeanConstant * (Real.log (8 * N)) ^ 2)
    (by simpa only [Real.rpow_one, show 2 * (4 * N) = 8 * N by ring,
      show C * factorCountMeanConstant * (4 * N) * (Real.log (8 * N)) ^ 2 =
        4 * N * (C * factorCountMeanConstant * (Real.log (8 * N)) ^ 2) by ring]
      using hprefix)
  convert hh using 1 <;> ring

end LambertDigits.Foundations.Analytic
