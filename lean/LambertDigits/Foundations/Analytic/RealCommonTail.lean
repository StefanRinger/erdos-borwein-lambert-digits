import LambertDigits.Foundations.Analytic.RealTailProbabilityClasses
import LambertDigits.Foundations.Analytic.RealSignedTailBridge

/-! Literal real-source the corresponding statement, including its common exceptional set and
the strict signed conclusion for every retained dilation.
-/
noncomputable section
open Finset Filter Real LambertDigits.Normality.Divergence LambertDigits.Profiles.Adaptive LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:tail (Lemma F.5), complete active multiplicative case.
The probability uses the actual real source N = D Y and the same common
absolute-tail event supplies every strict signed remainder bound. -/
theorem realActiveCommonTail {a B : ℕ} (data : MStarDataDiv a)
    (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = data.coeff n) :
    ∀ᶠ Y : ℝ in atTop,
      let D := data.activeDilation Y
      let ell := ⌊data.activeScale Y ^ (2 : ℕ)⌋₊
      let H := ⌈4 * data.activeScale Y / (data.tailExponent * log (B : ℝ))⌉₊
      let E := realCommonAbsoluteTailEvent (fun k => (g k : ℝ)) B D ell H
      realAverageAPBadProbability (data.activeSampleSize Y)
        (LambertDigits.Foundations.Entropy.frameworkModulus D) (fun _ n => E n) ≤ 1 / data.activeNu Y ∧
      ∀ n : ℕ, ¬ E n → ∀ d ∈ Ioc (D / 2) D,
        |signedSeriesFarTail g B (ceilIndex d n) (ell + H)| <
          1 / (B : ℝ) ^ ell := by
  filter_upwards [realActiveCommonTailProbability data hB hg] with Y hprob
  refine ⟨hprob, ?_⟩
  intro n hn d hd
  apply realActiveSignedTailGood data hB hg
  exact lt_of_not_ge (fun h => hn ⟨d, hd, by simpa only [Nat.cast_add] using h⟩)

/-- Paper: lem:tail (Lemma F.5), complete additive case, for arbitrary
signed psi with the paper growth bound and f equal to omega or Omega.
The tail exponent is exactly one and all scales remain real. -/
theorem realAdditiveCommonTail {B : ℕ} (hB : 2 ≤ B)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {ψ : ℕ → ℤ} {C : ℝ}
    (hC : 0 ≤ C) (hψ : ∀ k : ℕ, |(ψ k : ℝ)| ≤ C * (2 : ℝ)^k) :
    ∀ᶠ Y : ℝ in atTop,
      let D := LambertDigits.Arithmetic.Model.PaperParameter.D Y
      let ell := LambertDigits.Arithmetic.Model.PaperParameter.ell Y
      let H := ⌈4 * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y / log (B : ℝ)⌉₊
      let E := realCommonAbsoluteTailEvent (fun k => (ψ (f k) : ℝ)) B D ell H
      realAverageAPBadProbability (LambertDigits.Arithmetic.Model.PaperParameter.N Y)
        (LambertDigits.Foundations.Entropy.frameworkModulus D) (fun _ n => E n) ≤ 1 / LambertDigits.Arithmetic.Model.PaperParameter.nu Y ∧
      ∀ n : ℕ, ¬ E n → ∀ d ∈ Ioc (D / 2) D,
        |signedSeriesFarTail (fun k => ψ (f k)) B (ceilIndex d n) (ell + H)| <
          1 / (B : ℝ) ^ ell := by
  filter_upwards [realAdditiveCommonTailProbability hB hf hC hψ] with Y hprob
  refine ⟨hprob, ?_⟩
  intro n hn d hd
  apply realAdditiveSignedTailGood hB hf hC hψ
  exact lt_of_not_ge (fun h => hn ⟨d, hd, by simpa only [Nat.cast_add] using h⟩)

end LambertDigits.Foundations.Analytic
