import LambertDigits.ApplicationsVocabulary

/-! # Ideal Lambert series in partially active resonances

The full quadratic and pure Galois statements of Corollaries
are in `FullSupportAndGalois.lean`. Their available
restricted versions below display the additional assumptions explicitly.
-/

noncomputable section
open Filter MeasureTheory
open scoped Classical BigOperators NumberField Topology
universe u

namespace LambertDigits

/-- Corollary G.2 (cor:galois-binary-degree-one). A degree-one number
field has E_K(2)=E(2), binary nonnormality, positive natural word frequencies,
and the stated zero-digit enclosure. -/
theorem degree_one_ideal_lambert_binary_laws {K : Type u} [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 1) :
    Nonempty (K ≃+* ℚ) ∧
    idealLambertValue K 2 = lambertValue 2 ∧
    ¬ isNormal 2 (idealLambertValue K 2) ∧
    (Tendsto (naturalWordFrequency 2 1 (idealLambertValue K 2) 0)
        atTop (𝓝 divisorZeroProbability) ∧
      (50754291 : ℝ) / 10 ^ 8 ≤ divisorZeroProbability ∧
      divisorZeroProbability ≤ (50754579 : ℝ) / 10 ^ 8) ∧
    (∀ R v : ℕ, v < 2 ^ R → ∃ p : ℝ, 0 < p ∧
      Tendsto (naturalWordFrequency 2 R (idealLambertValue K 2) v) atTop (𝓝 p)) := by
  exact LambertDigits.Distribution.galoisDegreeOne hdegree

/-- Corollary G.4 (cor:galois-binary). Binary Galois ideal series have
the original counting and circle laws, positive phase and total word
frequencies, explicit Poisson means, and the unconditional missing-height bound. -/
theorem galois_binary_digit_laws (K : Type u) [Field K] [NumberField K]
    [IsGalois ℚ K] (s : ℕ) (hs : 2 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) (r : ℕ) (hr : 1 ≤ r) :
    (∀ R : ℕ, 0 < R →
      JointCountingLaw (galoisBinaryData K s hs hdegree) r R atTop) ∧
    partialAllScaleLaw (galoisBinaryData K s hs hdegree) r ∧
    partialPhaseWordLaw (galoisBinaryData K s hs hdegree) r ∧
    partialWordLaw (galoisBinaryData K s hs hdegree) r ∧
    (∀ ψ : ℕ, ψ < phasePeriod r s → ∀ L v : ℕ, v < (2 ^ r) ^ L →
      0 < galoisBinaryWordMass K s hs hdegree r ψ L v ∧
      Tendsto (phaseWordNaturalFrequency (2 ^ r) (phasePeriod r s) ψ
        (idealLambertValue K ((2 ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 (galoisBinaryWordMass K s hs hdegree r ψ L v))) ∧
    (∀ L v : ℕ, v < (2 ^ r) ^ L →
      0 < (∑ ψ : Fin (phasePeriod r s),
        galoisBinaryWordMass K s hs hdegree r ψ.val L v) / (phasePeriod r s : ℝ) ∧
      Tendsto (wordNaturalFrequency (2 ^ r)
        (idealLambertValue K ((2 ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 ((∑ ψ : Fin (phasePeriod r s),
          galoisBinaryWordMass K s hs hdegree r ψ.val L v) / (phasePeriod r s : ℝ)))) ∧
    ¬ isNormal (2 ^ r) (idealLambertValue K ((2 ^ r : ℕ) : ℝ)) ∧
    (∀ ψ : ℕ, ψ < phasePeriod r s →
      IsProbabilityMeasure (partialCircleMeasure (galoisBinaryData K s hs hdegree) r ψ) ∧
      NullSingletonClass (partialCircleMeasure (galoisBinaryData K s hs hdegree) r ψ) ∧
      circleFourier (partialCircleMeasure (galoisBinaryData K s hs hdegree) r ψ) 1 ≠ 0) ∧
    (∀ (ψ j : ℕ) (z : ℤ), z ≠ 0 → Nat.Coprime z.natAbs 2 →
      partialRate (galoisBinaryData K s hs hdegree) 1 ψ (j, 0, z) =
        Real.toNNReal ((s : ℝ) *
          partialMarkDensity (galoisBinaryData K s hs hdegree) 1 z
            (-((ψ : ℤ) + j + 1)))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      (Real.exp (-1) - ε) * Y ≤ (dyadicCount (galoisBinaryEmptyHeight K) Y : ℝ)) := by
  
  obtain ⟨hjoint, hscale, hphase, hwords⟩ :=
    LambertDigits.Distribution.galoisBinaryNaturalLaws K s hs hdegree r hr
  refine ⟨hjoint, hscale, hphase, hwords, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact LambertDigits.Distribution.galoisBinaryPhaseWordNatural K s hs hdegree r hr
  · exact LambertDigits.Distribution.galoisBinaryWordNatural K s hs hdegree r hr
  · exact LambertDigits.Distribution.galoisBinaryNotNormal K s hs hdegree r hr
  · exact LambertDigits.Distribution.galoisBinaryModelProperties K s hs hdegree r hr
  · exact LambertDigits.Distribution.galoisBinaryPoissonRate K s hs hdegree
  · exact LambertDigits.Distribution.galoisBinaryVoidEveryScale K s hs hdegree

/-- Corollary G.6 (cor:galois-ternary), restricted available version.
A quadratic ideal series has its original positive natural laws when a
fixed quadratic character identifies its actual split primes above a bound. -/
theorem quadratic_ideal_lambert_digit_laws_of_split_character
    (K : Type u) [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 2) {m : ℕ} (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) (hχ : χ.IsQuadratic)
    (bound : ℝ) (hsplit : ∀ p : ℕ, Nat.Prime p → bound < (p : ℝ) →
      (p ∈ completelySplitPrimes K ↔ χ (p : ZMod m) = 1))
    (r : ℕ) (hr : 1 ≤ r) :
    OriginalNaturalLaws (quadraticIdealData K hdegree) r := by
  exact LambertDigits.Distribution.quadraticCharacterOriginalNaturalLaws K hdegree hm χ hχ
    bound hsplit r hr

/-- Corollary G.6 (cor:galois-ternary), available Gaussian specialization.
The Gaussian ideal series has its positive original natural laws and the
strict rational enclosure of the unit-mark density. -/
theorem gaussian_ideal_lambert_digit_laws (r : ℕ) (hr : 1 ≤ r) :
    OriginalNaturalLaws gaussianIdealData r ∧
    (51471917 : ℝ) / 10 ^ 8 < gaussianUnitDensity 1 ∧
    gaussianUnitDensity 1 < (51471918 : ℝ) / 10 ^ 8 := by
  exact ⟨LambertDigits.Distribution.gaussianOriginalNaturalLaws r hr,
    LambertDigits.Distribution.gaussianUnitDensityOneInterval⟩

/-- Corollary G.7 (cor:galois-pure-resonance), restricted available version.
Outside degree two, the actual locally pure Galois ideal series and all
prime-base specializations have their original positive natural laws. -/
theorem pure_galois_lambert_digit_laws_of_degree_ne_two
    (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]
    (hnotTwo : Module.finrank ℚ K ≠ 2) :
    (∀ {c t : ℕ} (d : PartialPureData c t)
      (hdegree : Module.finrank ℚ K + 1 = c ^ t),
      partialFactors d = galoisLocalFactors K c t hdegree →
      ∀ r : ℕ, 0 < r → OriginalNaturalLaws d r) ∧
    (∀ (c t : ℕ) (hc : Nat.Prime c) (ht : 1 ≤ t)
      (hdegree : Module.finrank ℚ K + 1 = c ^ t),
      ∀ r : ℕ, 0 < r → OriginalNaturalLaws (galoisPrimeData K c t hc ht hdegree) r) := by
  constructor
  · intro c t d hdegree hactual r hr
    exact LambertDigits.Distribution.galoisPureNaturalLaws K d hdegree hactual hnotTwo r hr
  · intro c t hc ht hdegree r hr
    exact LambertDigits.Distribution.galoisPrimeNaturalLaws K c t hc ht hdegree hnotTwo r hr

end LambertDigits
