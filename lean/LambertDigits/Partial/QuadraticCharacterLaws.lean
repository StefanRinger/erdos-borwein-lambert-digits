import LambertDigits.Partial.QuadraticIdealData
import LambertDigits.Partial.GaussianModel
import LambertDigits.Partial.OriginalNaturalLaws

/-! # Quadratic original natural laws from a concrete split-prime character

The sole extra arithmetic condition identifies the actual completely
split prime set above a fixed bound with the plus primes of a fixed real
character. It is not a new analytic contract. The general number-field to
character construction remains explicitly open; Q(i) instantiates the
condition with the proved actual split set and the explicit character mod4.
-/

noncomputable section
open Filter Finset LambertDigits.Applications.Classical
open scoped Classical NumberField BigOperators Topology
universe u
namespace LambertDigits.Partial

variable (K : Type u) [Field K] [NumberField K]
  (hdegree : Module.finrank ℚ K = 2)

/-- Paper: cor:galois-ternary (Corollary G.6), the complete
natural laws of the original quadratic ideal Lambert series, under the
explicit actual split-prime/character identification. This arithmetical
condition is separate from the already proved analytic providers.
-/
theorem quadraticCharacterOriginalNaturalLaws
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) (hχ : χ.IsQuadratic)
    (B : ℝ) (hactive : ∀ p : ℕ, p.Prime → B < (p : ℝ) →
      (p ∈ idealCompletelySplitPrimes K ↔ χ (p : ZMod m) = 1))
    (r : ℕ) (hr : 1 ≤ r) :
    OriginalNaturalLaws (quadraticIdealData K hdegree) r := by
  obtain ⟨C_AS, _, hLaw⟩ := halfOriginalNaturalLaws hHalf
  apply hLaw (quadraticIdealData K hdegree) (quadraticIdealDataDensity K hdegree)
    1 (by norm_num) ?_ r (by omega)
  simpa only [quadraticIdealDataActiveSet] using
    negativeCharacterMismatchDominatesLog hTransfer hQuotient
      (idealCompletelySplitPrimes K) hm χ hχ B hactive 1 C_AS

/-- Paper: cor:galois-ternary (Corollary G.6), the single phase
of any actual quadratic data is exactly the unrestricted model mass.
-/
theorem quadraticMeanNaturalWordMass (r L v : ℕ) :
    (∑ ψ : Fin (LambertDigits.Binary.phasePeriod r 1),
      (quadraticIdealData K hdegree).naturalWordMass r ψ.val L v) /
      (LambertDigits.Binary.phasePeriod r 1 : ℝ) =
        (quadraticIdealData K hdegree).naturalWordMass r 0 L v := by
  have hperiod : LambertDigits.Binary.phasePeriod r 1 = 1 := by simp [LambertDigits.Binary.phasePeriod]
  have hzero : ∀ ψ : Fin (LambertDigits.Binary.phasePeriod r 1), ψ.val = 0 := by
    intro ψ
    have hlt : ψ.val < 1 := ψ.isLt.trans_le hperiod.le
    omega
  simp only [hzero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    hperiod, Nat.cast_one, one_mul, div_one]

/-- Paper: cor:galois-ternary (Corollary G.6), the actual quadratic
Lambert value has its natural circle limit at every real scale under the
concrete split-prime/character identification.
-/
theorem quadraticCharacterCircleEveryScale
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) (hχ : χ.IsQuadratic)
    (B : ℝ) (hactive : ∀ p : ℕ, p.Prime → B < (p : ℝ) →
      (p ∈ idealCompletelySplitPrimes K ↔ χ (p : ZMod m) = 1))
    (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (LambertDigits.Binary.phaseEmpirical (3 ^ r) 1 0
      (idealLambertValue K ((3 ^ r : ℕ) : ℝ))) atTop
      (𝓝 ((quadraticIdealData K hdegree).circleLaw r 0)) := by
  have hB : 2 ≤ 3 ^ r := (by norm_num : 2 ≤ (3 : ℕ)).trans
    (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr)
  have hperiod : LambertDigits.Binary.phasePeriod r 1 = 1 := by simp [LambertDigits.Binary.phasePeriod]
  have hh := (quadraticCharacterOriginalNaturalLaws K hdegree hHalf hTransfer hQuotient
    hm χ hχ B hactive r hr).allScale 0 (by rw [hperiod]; decide)
  simpa only [quadraticIdealDataSeries K hdegree _ hB, hperiod] using hh

/-- Paper: cor:galois-ternary (Corollary G.6), every word of the
actual quadratic ideal Lambert value has positive natural frequency under
the concrete split-prime/character identification.
-/
theorem quadraticCharacterWordNatural
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) (hχ : χ.IsQuadratic)
    (B : ℝ) (hactive : ∀ p : ℕ, p.Prime → B < (p : ℝ) →
      (p ∈ idealCompletelySplitPrimes K ↔ χ (p : ZMod m) = 1))
    (r : ℕ) (hr : 1 ≤ r) (L v : ℕ) (hv : v < (3 ^ r) ^ L) :
    0 < (quadraticIdealData K hdegree).naturalWordMass r 0 L v ∧
      Tendsto (LambertDigits.Binary.wordNaturalFrequency (3 ^ r)
        (idealLambertValue K ((3 ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 ((quadraticIdealData K hdegree).naturalWordMass r 0 L v)) := by
  have hB : 2 ≤ 3 ^ r := (by norm_num : 2 ≤ (3 : ℕ)).trans
    (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr)
  have hh := originalPositiveWordNatural (quadraticIdealData K hdegree)
    (quadraticCharacterOriginalNaturalLaws K hdegree hHalf hTransfer hQuotient
      hm χ hχ B hactive r hr) L v hv
  simpa only [quadraticIdealDataSeries K hdegree _ hB,
    quadraticMeanNaturalWordMass K hdegree r L v] using hh

/-- Paper: cor:galois-ternary (Corollary G.6), nonnormality of the
actual quadratic ideal Lambert value under the concrete split-prime/character
identification, in every base 3^r.
-/
theorem quadraticCharacterNotNormal (hdegree : Module.finrank ℚ K = 2)
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) (hχ : χ.IsQuadratic)
    (B : ℝ) (hactive : ∀ p : ℕ, p.Prime → B < (p : ℝ) →
      (p ∈ idealCompletelySplitPrimes K ↔ χ (p : ZMod m) = 1))
    (r : ℕ) (hr : 1 ≤ r) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (3 ^ r)
      (idealLambertValue K ((3 ^ r : ℕ) : ℝ)) := by
  have hB : 2 ≤ 3 ^ r := (by norm_num : 2 ≤ (3 : ℕ)).trans
    (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr)
  simpa only [quadraticIdealDataSeries K hdegree _ hB] using
    (quadraticCharacterOriginalNaturalLaws K hdegree hHalf hTransfer hQuotient
      hm χ hχ B hactive r hr).notNormal

/-- Paper: cor:galois-ternary (Corollary G.6), Q(i) instantiates
the transparent quadratic character adapter with its proved actual
split-prime set. No number-field character assumption remains.
-/
theorem gaussianOriginalNaturalLawsOfCharacter
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    (r : ℕ) (hr : 1 ≤ r) : OriginalNaturalLaws gaussianData r :=
  quadraticCharacterOriginalNaturalLaws GaussianNumberField gaussianNumberField_finrank
    hHalf hTransfer hQuotient (by norm_num : 0 < (4 : ℕ))
    gaussianCharacter gaussianCharacterQuadratic 0
    (fun p hp _ => gaussianSplitPrimeCharacter hp) r hr

end LambertDigits.Partial
