import LambertDigits.Foundations.Analytic.RealCommonTailProbability
import LambertDigits.Foundations.Analytic.RealAdditiveTailMoments
import LambertDigits.Foundations.Analytic.RealTailScales
import LambertDigits.Foundations.Analytic.RealAdditiveCutoff
import LambertDigits.Normality.Divergence.Growth

/-! Full the corresponding statement absolute exceptional probabilities at all real scales.
The two coefficient classes retain their different literal exponents.
-/
noncomputable section
open Finset Filter Real LambertDigits.Normality.Divergence LambertDigits.Profiles.Adaptive
open scoped Classical Topology BigOperators
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:tail (Lemma F.5), the original real active sample
satisfies the literal common absolute exceptional bound 1/nu.
No positive active density or natural-source replacement is assumed. -/
theorem realActiveCommonTailProbability {a B : ℕ} (data : MStarDataDiv a)
    (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = data.coeff n) :
    ∀ᶠ Y : ℝ in atTop,
      realAverageAPBadProbability (data.activeSampleSize Y)
        (LambertDigits.Foundations.Entropy.frameworkModulus (data.activeDilation Y))
        (fun _ n => realCommonAbsoluteTailEvent (fun k => (g k : ℝ)) B
          (data.activeDilation Y) ⌊data.activeScale Y ^ (2 : ℕ)⌋₊
          ⌈4 * data.activeScale Y / (data.tailExponent * log (B : ℝ))⌉₊ n) ≤
        1 / data.activeNu Y := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  obtain ⟨C,hC,hmoment⟩ := realActiveResidueIntegerMomentBound data hg
  obtain ⟨T,hT,e,hgrowth⟩ := polynomialGrowth (show IsMStarDiv a g from ⟨data,hg⟩)
  have hgrowth' : ∃ T : ℝ, 0 ≤ T ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |(g n : ℝ)| ≤ T * ((n : ℝ)+1)^e := by
    refine ⟨T,hT.le,e,?_⟩
    intro n hn
    exact (hgrowth n hn).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) e) hT.le)
  obtain ⟨K,hK,error,herror0,herror,hfinite⟩ :=
    realCommonAbsoluteTailProbabilityBound (fun k => (g k : ℝ))
      hB1 data.tailExponent_pos data.tailExponent_le_one hgrowth'
  filter_upwards [realActiveSampleAdmissible data,
    realActiveTailTruncationAdmissible data hB data.tailExponent_pos,
    realActiveTailScaleRate data hB data.tailExponent_pos
      (mul_nonneg hK.le hC.le) error herror] with Y hN hcut hrate
  have hq := LambertDigits.Foundations.Entropy.framework_modulus_pos (data.activeDilation Y)
  exact (hfinite hq hN (data.activeDilation Y) ⌊data.activeScale Y ^ (2 : ℕ)⌋₊
    ⌈4 * data.activeScale Y / (data.tailExponent * log (B : ℝ))⌉₊
    C (exp (activeMass data.P₀ (4 * data.activeSampleSize Y) / 2))
    hC.le (exp_pos _).le hcut (fun d hd => hmoment hq hN hd)).trans hrate

/-- Paper: lem:tail (Lemma F.5), the whole additive class at every
real output scale. Psi is arbitrary and signed, f is omega or Omega,
and the paper tail exponent is exactly one. -/
theorem realAdditiveCommonTailProbability {B : ℕ} (hB : 2 ≤ B)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {ψ : ℕ → ℤ} {C : ℝ}
    (hC : 0 ≤ C) (hψ : ∀ k : ℕ, |(ψ k : ℝ)| ≤ C * (2 : ℝ)^k) :
    ∀ᶠ Y : ℝ in atTop,
      realAverageAPBadProbability (LambertDigits.Arithmetic.Model.PaperParameter.N Y)
        (LambertDigits.Foundations.Entropy.frameworkModulus (LambertDigits.Arithmetic.Model.PaperParameter.D Y))
        (fun _ n => realCommonAbsoluteTailEvent (fun k => (ψ (f k) : ℝ)) B
          (LambertDigits.Arithmetic.Model.PaperParameter.D Y) (LambertDigits.Arithmetic.Model.PaperParameter.ell Y)
          ⌈4 * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y / log (B : ℝ)⌉₊ n) ≤
        1 / LambertDigits.Arithmetic.Model.PaperParameter.nu Y := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  obtain ⟨K,hK,error,herror0,herror,hfinite⟩ :=
    realCommonAbsoluteTailProbabilityBound (fun k => (ψ (f k) : ℝ))
      hB1 (by norm_num : (0 : ℝ) < 1) le_rfl
      (realAdditiveCoefficientPolynomialGrowth hf hC hψ)
  let C0 := 8 * C * factorCountMeanConstant
  have hC0 : 0 ≤ C0 := mul_nonneg (mul_nonneg (by norm_num) hC)
    factorCountMeanConstantPos.le
  filter_upwards [realAdditiveSampleAdmissible,
    realAdditiveTailTruncationAdmissible hB,
    realAdditiveTailScaleRate hB (mul_nonneg hK.le hC0) error herror]
    with Y hN hcut hrate
  have hq := LambertDigits.Foundations.Entropy.framework_modulus_pos (LambertDigits.Arithmetic.Model.PaperParameter.D Y)
  have hh := hfinite hq hN (LambertDigits.Arithmetic.Model.PaperParameter.D Y) (LambertDigits.Arithmetic.Model.PaperParameter.ell Y)
    ⌈4 * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y / log (B : ℝ)⌉₊
    C0 (log (8 * LambertDigits.Arithmetic.Model.PaperParameter.N Y)^2) hC0 (sq_nonneg _) hcut
    (fun d hd => realAdditiveResidueIntegerMomentBound hf hC hψ hq hN hd)
  simp only [Real.rpow_one] at hh
  exact hh.trans hrate

end LambertDigits.Foundations.Analytic
