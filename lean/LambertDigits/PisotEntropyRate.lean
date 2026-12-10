import LambertDigits.Rate
import LambertDigits.Rates.Pisot.NormalizedEntropyEndpoint

/-! # Entropy rate of the normalized greedy Pisot expansion

The asymptotic entropy consequence of the quantitative Pisot frame
with optimized parameters. The common algorithmic threshold assertion
is not included.
-/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits

/-- The actual normalized greedy entropy deficit,
in bits, at the stated word length and dyadic reading scale. -/
abbrev dyadicGreedyEntropyDeficit (β x : ℝ) (r : ℕ) (Y : ℝ) : ℝ :=
  Real.logb 2 β - LambertDigits.Foundations.Entropy.empiricalNamesEntropy
    (LambertDigits.Pisot.Geometry.greedyDigit β (LambertDigits.Pisot.Geometry.normalizedValue β x)) r Y / (r : ℝ)

/-- Optimized entropy consequence: the original
normalized greedy expansion has square-root budget entropy rate at every
sufficiently large natural reading scale. No independence, sign, grid,
spectral or entropy hypothesis is left open. Asymptotic portion; the
algorithmic common-threshold assertion is not included. -/
theorem quantitative_multiplicative_pisot_entropy_rate {a : ℕ} {β : ℝ}
    (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β)
    (d : rateCoefficientData a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop,
      dyadicGreedyEntropyDeficit β (LambertDigits.Pisot.Geometry.betaSeries β g)
        (rateWordLength d Y) Y ≤
          C * optimizedEntropyRate (Real.log (rateActiveMass d Y)) := by
  have he : LambertDigits.Pisot.Geometry.betaSeries β g = LambertDigits.Pisot.Geometry.betaSeries β d.coeff := by
    unfold LambertDigits.Pisot.Geometry.betaSeries
    apply tsum_congr
    intro n
    rw [hg n n.pos]
  obtain ⟨C, hC, hbound⟩ :=
    LambertDigits.Rates.Pisot.normalized_digit_entropy_rate d hβ hq
  refine ⟨C, hC, ?_⟩
  simpa only [dyadicGreedyEntropyDeficit, he, optimizedEntropyRate,
    LambertDigits.Rates.Arithmetic.nu, LambertDigits.Rates.activeNu, rateActiveMass,
    rateWordLength, LambertDigits.Rates.Arithmetic.ell, LambertDigits.Normality.Divergence.MStarDataDiv.wordLengthNat,
    LambertDigits.Rates.optimizedWordLength_eq] using hbound

end LambertDigits
#print axioms LambertDigits.quantitative_multiplicative_pisot_entropy_rate
