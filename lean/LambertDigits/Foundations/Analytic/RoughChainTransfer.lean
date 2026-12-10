import LambertDigits.Profiles.Adaptive.PositiveCandidateChain

/-! The exact original residue source and translated cofactor windows of Lemma.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Foundations.Analytic
open LambertDigits.Foundations.Entropy LambertDigits.Foundations.Entropy.Roughness LambertDigits.Profiles.Adaptive.PositiveCandidates

/-- Paper: lem:chain (Lemma F.8), the literal count of rough cofactor sites
in the consecutive interval `[first, first + K)`, at the original residue `s`. -/
def roughChainCount (D d first K s : ℕ) : ℕ :=
  ((Ico first (first + K)).filter fun j =>
    isRough D (⌈(s : ℝ) / d⌉₊ + j)).card

/-- Paper: lem:chain (Lemma F.8), the exact interval translation to the
already verified actual ceiling-source count. -/
theorem roughChainCountEqCofactor (D d first K s : ℕ) :
    roughChainCount D d first K s = cofactorChainCount D d K first s := by
  symm
  unfold cofactorChainCount roughProgressionCount roughChainCount
  apply Finset.card_bij (fun j _ => first + j)
  · intro j hj
    obtain ⟨hjK, hjR⟩ := mem_filter.mp hj
    have hjlt := mem_range.mp hjK
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    apply (frameRoughIff D _).mp
    simpa only [ceilingIndex, one_mul, Nat.add_assoc] using hjR
  · intro i hi j hj hij
    omega
  · intro j hj
    obtain ⟨hjI, hjR⟩ := mem_filter.mp hj
    obtain ⟨hjlo, hjhi⟩ := mem_Ico.mp hjI
    have hshift : first + (j - first) = j := by omega
    refine ⟨j - first, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, hshift⟩
    have hrough := (frameRoughIff D _).mpr hjR
    simpa only [ceilingIndex, one_mul, Nat.add_assoc, hshift] using hrough

/-- Paper: lem:chain (Lemma F.8), the exact mean over the original
uniform source `s mod L*`, uniformly in the window origin and dilation. -/
theorem actualRoughChainMean {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (first K : ℕ) :
    (∑ s ∈ range (frameworkModulus D), (roughChainCount D d first K s : ℝ)) /
      (frameworkModulus D : ℝ) = (K : ℝ) * rho (framePrimes D) := by
  simpa only [roughChainCountEqCofactor] using actualChainMean hd hdD first K

/-- Paper: lem:chain (Lemma F.8), variance about the same exact
mean for the actual cofactor count in every translated interval. -/
theorem actualRoughChainVariance {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (first K : ℕ) :
    (∑ s ∈ range (frameworkModulus D),
      ((roughChainCount D d first K s : ℝ) - (K : ℝ) * rho (framePrimes D)) ^ 2) /
      (frameworkModulus D : ℝ) ≤ (K : ℝ) * rho (framePrimes D) := by
  simpa only [roughChainCountEqCofactor, cofactorChainCount] using
    actualSourceVariance hd hdD first K

/-- Paper: lem:chain (Lemma F.8), the empty-window probability with
numerator one on the actual original residue sample. -/
theorem actualRoughChainEmpty {D d K : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (hK : 0 < K) (first : ℕ) :
    (((range (frameworkModulus D)).filter fun s =>
      roughChainCount D d first K s = 0).card : ℝ) /
      (frameworkModulus D : ℝ) ≤ 1 / ((K : ℝ) * rho (framePrimes D)) := by
  simpa only [roughChainCountEqCofactor] using actualChainEmptyBound hd hdD first hK

/-- Paper: lem:chain (Lemma F.8), the three-fifths lower tail with
constant seven, transported by the exact ceiling-source law. -/
theorem actualRoughChainSmall {D d K : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (hK : 0 < K) (first : ℕ) :
    (((range (frameworkModulus D)).filter fun s =>
      (roughChainCount D d first K s : ℝ) <
        (3 / 5 : ℝ) * ((K : ℝ) * rho (framePrimes D))).card : ℝ) /
      (frameworkModulus D : ℝ) ≤ 7 / ((K : ℝ) * rho (framePrimes D)) := by
  have hdQ : d ∣ frameworkModulus D :=
    dvd_mul_of_dvd_left (LambertDigits.Arithmetic.Model.dvd_divisor_modulus (mem_Icc.mpr ⟨hd, hdD⟩)) _
  have hmul : d * (frameworkModulus D / d) = frameworkModulus D := Nat.mul_div_cancel' hdQ
  have hpq (p : ℕ) (hp : p ∈ framePrimes D) : p ∣ frameworkModulus D / d :=
    (dvd_prod_of_mem (fun p : ℕ => p) hp).trans (primeProductDvdFrameQuotient hd hdD)
  have hlaw := meanRoughCeilingLaw hd (frameQuotientPositive hd hdD)
    (framePrimes D) (range K) hpq first
    (fun k => if (k : ℝ) < (3 / 5 : ℝ) * ((K : ℝ) * rho (framePrimes D))
      then (1 : ℝ) else 0)
  have heq :
      (((range (frameworkModulus D)).filter fun s =>
        (cofactorChainCount D d K first s : ℝ) <
          (3 / 5 : ℝ) * ((K : ℝ) * rho (framePrimes D))).card : ℝ) /
        (frameworkModulus D : ℝ) =
      (((range (frameworkModulus D / d)).filter fun n =>
        (roughProgressionCount (framePrimes D) (range K) 1 n : ℝ) <
          (3 / 5 : ℝ) * ((K : ℝ) * rho (framePrimes D))).card : ℝ) /
        (frameworkModulus D / d : ℕ) := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    convert hlaw using 1 <;> simp only [hmul, cofactorChainCount]
    congr 1
  simp_rw [roughChainCountEqCofactor]
  rw [heq]
  exact chain_few_positions (frameQuotientPositive hd hdD) (framePrimes D)
    (framePrimesPrime D) (primeProductDvdFrameQuotient hd hdD) hK

/-- Paper: lem:chain (Lemma F.8), all four conclusions for every block
of consecutive positive positions, on the paper's original uniform `s mod L*`. -/
theorem roughChain {D d first K : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (_hfirst : 0 < first) (hK : 0 < K) :
    (∑ s ∈ range (frameworkModulus D), (roughChainCount D d first K s : ℝ)) /
        (frameworkModulus D : ℝ) = (K : ℝ) * rho (framePrimes D) ∧
    (∑ s ∈ range (frameworkModulus D),
        ((roughChainCount D d first K s : ℝ) - (K : ℝ) * rho (framePrimes D)) ^ 2) /
        (frameworkModulus D : ℝ) ≤ (K : ℝ) * rho (framePrimes D) ∧
    (((range (frameworkModulus D)).filter fun s =>
        roughChainCount D d first K s = 0).card : ℝ) /
        (frameworkModulus D : ℝ) ≤ 1 / ((K : ℝ) * rho (framePrimes D)) ∧
    (((range (frameworkModulus D)).filter fun s =>
        (roughChainCount D d first K s : ℝ) <
          (3 / 5 : ℝ) * ((K : ℝ) * rho (framePrimes D))).card : ℝ) /
        (frameworkModulus D : ℝ) ≤ 7 / ((K : ℝ) * rho (framePrimes D)) :=
  ⟨actualRoughChainMean hd hdD first K,
    actualRoughChainVariance hd hdD first K,
    actualRoughChainEmpty hd hdD hK first,
    actualRoughChainSmall hd hdD hK first⟩

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.roughChainCountEqCofactor
#print axioms LambertDigits.Foundations.Analytic.actualRoughChainMean
#print axioms LambertDigits.Foundations.Analytic.actualRoughChainVariance
#print axioms LambertDigits.Foundations.Analytic.actualRoughChainEmpty
#print axioms LambertDigits.Foundations.Analytic.actualRoughChainSmall
#print axioms LambertDigits.Foundations.Analytic.roughChain
