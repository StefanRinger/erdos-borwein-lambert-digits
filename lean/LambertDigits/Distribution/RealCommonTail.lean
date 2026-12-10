import LambertDigits.Foundations.Analytic.RealCommonTail

/-! Literal real-source the corresponding statement, including its common exceptional set and
the strict signed conclusion for every retained dilation.
-/
noncomputable section
open Finset Filter Real LambertDigits.Normality.Divergence LambertDigits.Profiles.Adaptive LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Foundations.Analytic
open scoped Classical Topology BigOperators
namespace LambertDigits.Distribution

/-- Paper: lem:tail (Lemma F.5), complete literal real-source conclusion.
-/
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
          1 / (B : ℝ) ^ ell :=
  LambertDigits.Foundations.Analytic.realActiveCommonTail data hB hg

/-- Paper: lem:tail (Lemma F.5), complete literal real-source conclusion.
-/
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
          1 / (B : ℝ) ^ ell :=
  LambertDigits.Foundations.Analytic.realAdditiveCommonTail hB hf hC hψ

end LambertDigits.Distribution
