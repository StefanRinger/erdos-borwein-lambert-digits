import LambertDigits.Applications.Extensions.PrimeIndicesBase
import LambertDigits.Applications.Extensions.ThinQuadraticChanges

/-! Corollary including every thin symmetric
difference of the prime-index set. A is an arbitrary natural index set.
-/
noncomputable section
open LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Twist
open scoped BigOperators Classical Topology symmDiff
namespace LambertDigits.Applications.Extensions

/-- Paper: cor:prime-index (Corollary 9.18), the complete U criterion
and field exclusion after an arbitrary thin change of prime indices.
-/
theorem thinPrimeUCriteria {k ε : ℤ} (hp : QuadraticParameters k ε)
    (P A : Set ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0)) :
    (HaarGeneric (torusPowerOrbit (quadraticBeta k ε)
      (primeUSeries k ε A) (pisotDegree (quadraticBeta k ε))) ↔ PrimeReciprocalDivergence P) ∧
    (IsBetaNormal (quadraticBeta k ε) (primeUSeries k ε A) ↔ PrimeReciprocalDivergence P) ∧
    (PrimeReciprocalDivergence P → primeUSeries k ε A ∉
      IntermediateField.adjoin ℚ ({quadraticBeta k ε} : Set ℝ)) := by
  have ht := (thinUIndexHaarTransfer hp A P hthin).trans (primeUSeriesHaarIff hp P hP)
  exact ⟨ht, (LambertDigits.Pisot.Parry.lemma_9_2_ii (quadraticBeta_isPisot hp) _).trans ht,
    fun hd => not_mem_adjoin_of_powerOrbit_haar (quadraticBeta_isPisot hp) (ht.mpr hd)⟩

/-- Paper: cor:prime-index (Corollary 9.18), the corresponding complete
V criterion for both signs and all thin changed natural index sets.
-/
theorem thinPrimeVCriteria {k ε : ℤ} (hp : QuadraticParameters k ε)
    (P A : Set ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0)) :
    (HaarGeneric (torusPowerOrbit (quadraticBeta k ε)
      (primeVSeries k ε A) (pisotDegree (quadraticBeta k ε))) ↔ PrimeReciprocalDivergence P) ∧
    (IsBetaNormal (quadraticBeta k ε) (primeVSeries k ε A) ↔ PrimeReciprocalDivergence P) ∧
    (PrimeReciprocalDivergence P → primeVSeries k ε A ∉
      IntermediateField.adjoin ℚ ({quadraticBeta k ε} : Set ℝ)) := by
  have ht := (thinVIndexHaarTransfer hp A P hthin).trans (primeVSeriesHaarIff hp P hP)
  exact ⟨ht, (LambertDigits.Pisot.Parry.lemma_9_2_ii (quadraticBeta_isPisot hp) _).trans ht,
    fun hd => not_mem_adjoin_of_powerOrbit_haar (quadraticBeta_isPisot hp) (ht.mpr hd)⟩

/-- Paper: cor:prime-index (Corollary 9.18), all Pisot plus kernels,
including integer bases, retain the original prime divergence criterion.
-/
theorem thinPrimePlusCriteria {β : ℝ} (hβ : IsPisot β)
    (P A : Set ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0)) :
    (HaarGeneric (torusPowerOrbit β (primePlusSeries β A) (pisotDegree β)) ↔
      PrimeReciprocalDivergence P) ∧
    (IsBetaNormal β (primePlusSeries β A) ↔ PrimeReciprocalDivergence P) ∧
    (PrimeReciprocalDivergence P → primePlusSeries β A ∉
      IntermediateField.adjoin ℚ ({β} : Set ℝ)) := by
  have ht := (thinPlusIndexHaarTransfer hβ A P hthin).trans (primePlusSeriesHaarIff hβ P hP)
  exact ⟨ht, (LambertDigits.Pisot.Parry.lemma_9_2_ii hβ _).trans ht,
    fun hd => not_mem_adjoin_of_powerOrbit_haar hβ (ht.mpr hd)⟩

/-- Paper: cor:prime-index (Corollary 9.18), the literal Fibonacci and
Lucas sums after every thin change of the complete prime-index set.
-/
theorem thinPrimeFibonacciLucas (A : Set ℕ)
    (hthin : Summable (fun n : ℕ =>
      if n ∈ A ∆ {p : ℕ | p.Prime} then (n : ℝ)⁻¹ else 0)) :
    IsBetaNormal Real.goldenRatio (fibonacciPrimeSeries A) ∧
      IsBetaNormal Real.goldenRatio (lucasPrimeSeries A) ∧
      fibonacciPrimeSeries A ∉ IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) ∧
      lucasPrimeSeries A ∉ IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) := by
  have hp : QuadraticParameters 1 (-1) := Or.inl ⟨rfl, le_rfl⟩
  have hU := thinPrimeUCriteria hp {p : ℕ | p.Prime} A (fun _ h => h) hthin
  have hV := thinPrimeVCriteria hp {p : ℕ | p.Prime} A (fun _ h => h) hthin
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [LambertDigits.NumberFields.Quadratic.quadraticBeta_one_neg_one, primeUSeries_one_neg_one] using
      hU.2.1.mpr primeReciprocalDivergence_all
  · simpa only [LambertDigits.NumberFields.Quadratic.quadraticBeta_one_neg_one, primeVSeries_one_neg_one] using
      hV.2.1.mpr primeReciprocalDivergence_all
  · apply not_mem_sqrt_five_of_not_mem_goldenRatio
    simpa only [LambertDigits.NumberFields.Quadratic.quadraticBeta_one_neg_one, primeUSeries_one_neg_one] using
      hU.2.2 primeReciprocalDivergence_all
  · apply not_mem_sqrt_five_of_not_mem_goldenRatio
    simpa only [LambertDigits.NumberFields.Quadratic.quadraticBeta_one_neg_one, primeVSeries_one_neg_one] using
      hV.2.2 primeReciprocalDivergence_all

/-- Paper: cor:prime-index (Corollary 9.18), the complete literal thin
change conclusion; no primality or eventual oddness is assumed of A.
-/
theorem primeIndicesWithThinChanges :
    (∀ (k ε : ℤ), QuadraticParameters k ε → ∀ P A : Set ℕ,
      (∀ p ∈ P, p.Prime) →
      Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0) →
      (IsBetaNormal (quadraticBeta k ε) (primeUSeries k ε A) ↔ PrimeReciprocalDivergence P) ∧
      (IsBetaNormal (quadraticBeta k ε) (primeVSeries k ε A) ↔ PrimeReciprocalDivergence P) ∧
      (PrimeReciprocalDivergence P →
        primeUSeries k ε A ∉ IntermediateField.adjoin ℚ ({quadraticBeta k ε} : Set ℝ) ∧
        primeVSeries k ε A ∉ IntermediateField.adjoin ℚ ({quadraticBeta k ε} : Set ℝ))) ∧
    (∀ A : Set ℕ,
      Summable (fun n : ℕ => if n ∈ A ∆ {p : ℕ | p.Prime} then (n : ℝ)⁻¹ else 0) →
      IsBetaNormal Real.goldenRatio (fibonacciPrimeSeries A) ∧
      IsBetaNormal Real.goldenRatio (lucasPrimeSeries A) ∧
      fibonacciPrimeSeries A ∉ IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) ∧
      lucasPrimeSeries A ∉ IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ)) ∧
    (∀ (β : ℝ), IsPisot β → ∀ P A : Set ℕ,
      (∀ p ∈ P, p.Prime) →
      Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0) →
      (IsBetaNormal β (primePlusSeries β A) ↔ PrimeReciprocalDivergence P) ∧
      (PrimeReciprocalDivergence P → primePlusSeries β A ∉
        IntermediateField.adjoin ℚ ({β} : Set ℝ))) := by
  refine ⟨?_, thinPrimeFibonacciLucas, ?_⟩
  · intro k ε hp P A hP hthin
    have hU := thinPrimeUCriteria hp P A hP hthin
    have hV := thinPrimeVCriteria hp P A hP hthin
    exact ⟨hU.2.1, hV.2.1, fun hd => ⟨hU.2.2 hd, hV.2.2 hd⟩⟩
  · intro β hβ P A hP hthin
    exact (thinPrimePlusCriteria hβ P A hP hthin).2

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.thinPrimeUCriteria
#print axioms LambertDigits.Applications.Extensions.thinPrimeVCriteria
#print axioms LambertDigits.Applications.Extensions.thinPrimePlusCriteria
#print axioms LambertDigits.Applications.Extensions.thinPrimeFibonacciLucas
#print axioms LambertDigits.Applications.Extensions.primeIndicesWithThinChanges
