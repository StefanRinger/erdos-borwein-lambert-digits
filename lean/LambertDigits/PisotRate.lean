import LambertDigits.Rate
import LambertDigits.Rates.Pisot.ScalarWordRate

/-! # Optimized word discrepancy for the greedy Pisot expansion

The reference is the Parry cylinder measure. Every arithmetic, spectral,
finite-type, mixing and entropy input is discharged. The statements assert
the asymptotic rate; the algorithmic common-threshold assertion is not included.
-/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits

/-- Optimized Pisot form: the power
`δ_F/(3(1+δ_F))`, with the additional factor `(log ν)^(2/3)`. -/
abbrev optimizedPisotWordRate (ν : ℝ) : ℝ := LambertDigits.Rates.Pisot.pisotWordRate ν

/-- Literal dyadic frequency in the normalized greedy
expansion of the real number, with the original absolute-value convention. -/
abbrev dyadicGreedyWordFrequency (β x : ℝ) (r : ℕ) (Y : ℝ)
    (w : Fin r → ℕ) : ℝ :=
  LambertDigits.Rates.wordFrequency (LambertDigits.Pisot.Geometry.greedyDigit β (LambertDigits.Pisot.Geometry.normalizedValue β x)) r Y w

/-- Literal occurrences at starts `0,...,N-1`, divided
by `N`, in the normalized greedy expansion. -/
abbrev prefixGreedyWordFrequency (β x : ℝ) (r N : ℕ)
    (w : Fin r → ℕ) : ℝ :=
  LambertDigits.Rates.prefixWordFrequency (LambertDigits.Pisot.Geometry.greedyDigit β (LambertDigits.Pisot.Geometry.normalizedValue β x)) r N w

/-- The actual invariant Parry mass of the word cylinder. -/
abbrev parryReferenceWordMass (β : ℝ) (r : ℕ) (w : Fin r → ℕ) : ℝ :=
  (LambertDigits.Pisot.Geometry.parryMeasure β).real (LambertDigits.Pisot.Geometry.greedyCylinder β r w)

/-- Optimized Pisot form. The absolute
single-word discrepancy is uniform over all positive word lengths, at
every sufficiently large real dyadic scale and every sufficiently long
ordinary prefix. No multiplicative-independence condition is needed.
Asymptotic portion; the algorithmic threshold assertion is not included. -/
theorem quantitative_multiplicative_pisot_word_rate {a : ℕ} {β : ℝ}
    (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β)
    (d : rateCoefficientData a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ Y : ℝ in atTop, ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |dyadicGreedyWordFrequency β (LambertDigits.Pisot.Geometry.betaSeries β g) r Y w -
          parryReferenceWordMass β r w| ≤
          C * optimizedPisotWordRate (Real.log (rateActiveMass d Y))) ∧
      (∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |prefixGreedyWordFrequency β (LambertDigits.Pisot.Geometry.betaSeries β g) r N w -
          parryReferenceWordMass β r w| ≤
          C * optimizedPisotWordRate (Real.log (rateActiveMass d N - 1)) +
            5 / Real.sqrt N) := by
  have he : LambertDigits.Pisot.Geometry.betaSeries β g = LambertDigits.Pisot.Geometry.betaSeries β d.coeff := by
    unfold LambertDigits.Pisot.Geometry.betaSeries
    apply tsum_congr
    intro n
    rw [hg n n.pos]
  obtain ⟨C,hC,hreal,hprefix⟩ :=
    LambertDigits.Rates.Pisot.uniform_normalized_pisot_word_rate d hβ hq
  refine ⟨C,hC,?_,?_⟩
  · simpa only [dyadicGreedyWordFrequency, parryReferenceWordMass, he,
      LambertDigits.Rates.activeNu, rateActiveMass] using hreal
  · simpa only [prefixGreedyWordFrequency, parryReferenceWordMass, he,
      LambertDigits.Rates.prefixNu, rateActiveMass] using hprefix

/-- Optimized Pisot form, in the original
extended coefficient class. The witness exposes the exact active prime
mass and reproduces all positive coefficients of the given series.
Asymptotic portion; the algorithmic threshold assertion is not included. -/
theorem quantitative_extended_multiplicative_pisot_word_rate {a : ℕ} {β : ℝ}
    (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β)
    {g : ℕ → ℤ} (hg : LambertDigits.Normality.Divergence.IsMStarDiv a g) :
    ∃ d : rateCoefficientData a, (∀ n : ℕ, 0 < n → g n = d.coeff n) ∧
      ∃ C : ℝ, 0 < C ∧
        (∀ᶠ Y : ℝ in atTop, ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
          |dyadicGreedyWordFrequency β (LambertDigits.Pisot.Geometry.betaSeries β g) r Y w -
            parryReferenceWordMass β r w| ≤
            C * optimizedPisotWordRate (Real.log (rateActiveMass d Y))) ∧
        (∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
          |prefixGreedyWordFrequency β (LambertDigits.Pisot.Geometry.betaSeries β g) r N w -
            parryReferenceWordMass β r w| ≤
            C * optimizedPisotWordRate (Real.log (rateActiveMass d N - 1)) +
              5 / Real.sqrt N) := by
  obtain ⟨d,hd⟩ := hg
  exact ⟨d,hd,quantitative_multiplicative_pisot_word_rate hβ hq d hd⟩

end LambertDigits
#print axioms LambertDigits.quantitative_multiplicative_pisot_word_rate
#print axioms LambertDigits.quantitative_extended_multiplicative_pisot_word_rate
