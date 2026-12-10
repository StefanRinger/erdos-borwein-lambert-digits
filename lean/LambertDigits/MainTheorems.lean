import LambertDigits.Basic
import LambertDigits.ResonanceVocabulary

/-! # Main theorems of the Lambert-series paper

The complete version of Theorem, including positive frequencies, is in
`FullSupportAndGalois.lean`.
-/

noncomputable section
open Filter MeasureTheory Real
open scoped Classical BigOperators Topology
namespace LambertDigits

/-- Theorem A (thm:main-binary). Both binary Lambert series have positive natural word frequencies, atomless limiting laws and the stated zero-digit certificates. -/
theorem binary_word_frequencies_pos :
    (¬isNormal 2 (lambertValue 2)) ∧
    (¬isNormal 2 binaryPrimeFactorSeries) ∧
    NullSingletonClass divisorBinaryLaw ∧
    NullSingletonClass unmarkedBinaryLaw ∧
    (∀ R v : ℕ, v < 2 ^ R →
      (0 < divisorBinaryLaw.real
          (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)) ∧
        Tendsto (naturalWordFrequency 2 R (lambertValue 2) v)
          atTop (𝓝 (divisorBinaryLaw.real
            (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)))) ∧
        Tendsto (dyadicWordFrequency 2 R (lambertValue 2) v)
          atTop (𝓝 (divisorBinaryLaw.real
            (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R))))) ∧
      (0 < unmarkedBinaryLaw.real (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)) ∧
        Tendsto (naturalWordFrequency 2 R binaryPrimeFactorSeries v) atTop
          (𝓝 (unmarkedBinaryLaw.real (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)))) ∧
        Tendsto (dyadicWordFrequency 2 R binaryPrimeFactorSeries v) atTop
          (𝓝 (unmarkedBinaryLaw.real (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)))))) ∧
    ((50754291 / 10 ^ 8 : ℝ) ≤ divisorZeroProbability ∧
      divisorZeroProbability ≤ (50754579 / 10 ^ 8 : ℝ)) ∧
    ((5140071734829 / 10 ^ 13 : ℝ) ≤ primeFactorZeroProbability ∧
      primeFactorZeroProbability ≤ (5140071734830 / 10 ^ 13 : ℝ)) := by
  exact LambertDigits.Distribution.mainBinary

/-- Theorem B (thm:main-missing). Nonvalues and multiple representations of n+w(n) satisfy the lower bounds and the uniform Poisson(1) laws. -/
theorem additive_shift_poisson_representations {w : ℕ → ℕ} (hw : PrimeUnitAdditive w) :
    ((∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧
      ∀ Y : ℝ, Y₀ ≤ Y → (Real.exp (-1) - ε) * Y ≤ (dyadicNonvalueCount w Y : ℝ)) ∧
    Real.exp (-1) ≤
      lowerNaturalDensity ((positiveImage (additiveShift w))ᶜ) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, 1 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → c * x ≤ (multipleRepresentationCount w x : ℝ))) ∧
    (∀ k : ℕ,
      Tendsto (naturalFrequency (fun m => representationCount w m = k)) atTop
        (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) ∧
      Tendsto (dyadicMean (fun m => if representationCount w m = k then 1 else 0)) atTop
        (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ)))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ,
      |naturalFrequency (fun m => representationCount w m = k) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε ∧
      |dyadicMean (fun m => if representationCount w m = k then 1 else 0) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε) ∧
    (Tendsto (naturalFrequency (fun m => representationCount w m = 0)) atTop
      (𝓝 (Real.exp (-1))) ∧
    Tendsto (naturalFrequency (fun m => representationCount w m = 1)) atTop
      (𝓝 (Real.exp (-1))) ∧
    Tendsto (naturalFrequency (fun m => 2 ≤ representationCount w m)) atTop
      (𝓝 (1 - 2 * Real.exp (-1)))) := by
  exact LambertDigits.Distribution.mainMissing hw

/-- Theorem C (thm:main-multiplicative). Integer-base normality is classified by multiplicative independence, with support and real-scale zero-block bounds and natural resonant laws. -/
theorem multiplicative_normality_and_resonance_core :
    ∀ {a B : ℕ},
  (2 : ℕ) ≤ B →
    ∀ {g : ℕ → ℤ},
      isUniformMultiplicative a g →
        (isNormal B (integerSeries B g) ↔
            isMultiplicativelyIndependent a B) ∧
          Filter.Tendsto (supportProportion g) Filter.atTop (nhds (supportDensity g)) ∧
            (0 : ℝ) < supportDensity g ∧
              supportDensity g ≤ (1 : ℝ) ∧
                (¬isMultiplicativelyIndependent a B →
                  (∀ (ε : ℝ),
                      (0 : ℝ) < ε →
                        ∃ (Lε : ℕ),
                          ∀ (L : ℕ),
                            Lε ≤ L →
                              Real.exp (-(supportDensity g + ε) * (↑L : ℝ)) ≤
                                realLowerDyadicFrequency
                                  (oneSidedZeroBlock B (integerSeries B g) L)) ∧
                    (supportDensity g < Real.log (↑B : ℝ) →
                        ¬isNormal B (integerSeries B g)) ∧
                      ((3 : ℕ) ≤ B → ¬isNormal B (integerSeries B g)) ∧
                        ∃ (c : ℕ) (r : ℕ) (t : ℕ),
                          (2 : ℕ) ≤ c ∧
                            (1 : ℕ) ≤ r ∧
                              (1 : ℕ) ≤ t ∧
                                a = c ^ t ∧
                                  B = c ^ r ∧
                                    ∃ (d : GeneralLocalFactors (c ^ t)),
                                      (∀ (n : ℕ), (0 : ℕ) < n → g n = generalCoefficients d n) ∧ generalNaturalConclusion (r := r) d) := by
  simpa only [realLowerDyadicFrequency, LambertDigits.Resonance.ZeroBlocks.realLowerFrequency_eq] using
    @LambertDigits.Distribution.mainMultiplicative

/-- Theorem D (thm:main-pisot). Multiplicative series are normal in nonintegral Pisot bases, and tame additive series satisfy the active-prime divergence criterion. -/
theorem pisot_series_normality_classification :
    (∀ (β : ℝ), isPisot β → ¬isIntegerBase β →
      (∀ (a : ℕ) (g : ℕ → ℤ), isUniformMultiplicative a g → isBetaNormal β (betaSeries β g)) ∧
      (∀ a : ℕ, 2 ≤ a →
        isBetaNormal β (∑' n : ℕ+, (a : ℝ) ^ ArithmeticFunction.cardDistinctFactors (n : ℕ) / β ^ (n : ℕ)) ∧
        isBetaNormal β
          (∑' n : ℕ+, (a : ℝ) ^ ArithmeticFunction.cardFactors (n : ℕ) / β ^ (n : ℕ))) ∧
      (∀ k : ℕ, 2 ≤ k → isBetaNormal β
        (∑' n : ℕ+, (orderedDivisorCount k (n : ℕ) : ℝ) / β ^ (n : ℕ))) ∧
      isBetaNormal β (lambertValueReal β)) ∧
    (∀ (β : ℝ), isPisot β → ∀ f : ℕ → ℤ,
      (∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n) →
      (∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j → |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ)) →
      (isBetaNormal β (betaSeries β f) ↔
        ¬Summable (fun p : Nat.Primes =>
          if f (p : ℕ) = 0 then (0 : ℝ) else ((p : ℕ) : ℝ)⁻¹))) := by
  exact LambertDigits.Distribution.mainPisot

/-- Theorem E (thm:main-profile). The smooth profile derivative criterion gives normality, the power threshold and every nonconstant integer-valued polynomial example. -/
theorem profile_series_normality_criterion
    {f : ℕ → ℕ} (hf : isFactorCount f) {B : ℕ} (hB : 2 ≤ B) :
    (∀ (φ : ℝ → ℝ) (ψ : ℕ → ℤ) (a G : ℝ), 0 < a → 1 ≤ G →
      (∀ᶠ x : ℝ in atTop, DifferentiableAt ℝ φ x) →
      (∀ᶠ x : ℝ in atTop, 0 < deriv φ x) →
      (∃ X : ℝ, ∀ x x' : ℝ, X ≤ x → X ≤ x' →
        |x - x'| ≤ a * sqrt x → deriv φ x' ≤ G * deriv φ x) →
      integerRealization φ ψ →
      (isNormal B (profileSeries B f ψ) ↔
        Tendsto (fun x : ℝ => deriv φ x * sqrt x) atTop atTop)) ∧
    (∀ (C c : ℝ), 0 < C → ∀ ψ : ℕ → ℤ,
      integerRealization (fun x : ℝ => C * x ^ c) ψ →
      (isNormal B (profileSeries B f ψ) ↔ 1 / 2 < c)) ∧
    (∀ (P : Polynomial ℝ), 0 < P.natDegree → ∀ ψ : ℕ → ℤ,
      (∀ᶠ n : ℕ in atTop, (ψ n : ℝ) = P.eval (n : ℝ)) →
      isNormal B (profileSeries B f ψ)) := by
  exact LambertDigits.Distribution.mainProfile hf hB

end LambertDigits
