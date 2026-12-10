import LambertDigits.ApplicationsVocabulary

/-! # Applications in Section

Each theorem cites the existing
internal heads and retains every required hypothesis.
-/

noncomputable section
open Filter MeasureTheory
open scoped Classical BigOperators NumberField Topology
universe u

namespace LambertDigits

/-- Corollary 9.1 (cor:EB). The ordinary Lambert series, the two prime-factor
series, the ordered divisor series, and the square-divisor series have the
stated integer-base normality classifications. -/
theorem ordinary_lambert_normal_iff (B : ℕ) (hB : 2 ≤ B) :
    (isNormal B (lambertValue B) ↔ ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r) ∧
    (isNormal B (∑' n : ℕ+,
      (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors (n : ℕ) /
        (B : ℝ) ^ (n : ℕ)) ↔ ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r) ∧
    (isNormal B (∑' n : ℕ+,
      (2 : ℝ) ^ ArithmeticFunction.cardFactors (n : ℕ) /
        (B : ℝ) ^ (n : ℕ)) ↔ ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r) ∧
    (∀ k : ℕ, 2 ≤ k →
      (isNormal B (∑' n : ℕ+, (orderedDivisorCount k (n : ℕ) : ℝ) /
        (B : ℝ) ^ (n : ℕ)) ↔ isMultiplicativelyIndependent k B)) ∧
    (isNormal B (∑' n : ℕ+, (divisorCount ((n : ℕ) ^ 2) : ℝ) /
      (B : ℝ) ^ (n : ℕ)) ↔ ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 3 ^ r) := by
  exact LambertDigits.Distribution.ordinaryLambertClassification B hB

/-- Corollary 9.2 (cor:qlog-dichotomy). For q=B or q=-B, the original
q-logarithm L_q(2) is normal in base B exactly outside the powers of two. -/
theorem signed_q_log_normal_iff (B : ℕ) (hB : 2 ≤ B) (q : ℝ)
    (hq : q = (B : ℝ) ∨ q = -(B : ℝ)) :
    isNormal B (qLogTwo q) ↔ ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r := by
  exact (LambertDigits.Distribution.signedQLogClassification B hB q hq).1

/-- Corollary 9.4 (cor:binary-support). The squarefree, odd, and
three-free divisor filters, and every positive coprime filter of density
less than log 2, give binary nonnormality. -/
theorem binary_support_filters_not_normal :
    (¬ isNormal 2 (∑' n : ℕ+,
      ((ArithmeticFunction.moebius (n : ℕ) : ℝ) ^ 2 *
        (divisorCount (n : ℕ) : ℝ)) / (2 : ℝ) ^ (n : ℕ))) ∧
    (¬ isNormal 2 (∑' n : {n : ℕ+ // Odd (n : ℕ)},
      (divisorCount (n.val : ℕ) : ℝ) / (2 : ℝ) ^ (n.val : ℕ))) ∧
    (¬ isNormal 2 (∑' n : {n : ℕ+ // ¬ 3 ∣ (n : ℕ)},
      (divisorCount (n.val : ℕ) : ℝ) / (2 : ℝ) ^ (n.val : ℕ))) ∧
    (∀ q : ℕ, 0 < q → (q.totient : ℝ) / q < Real.log 2 →
      ¬ isNormal 2 (∑' n : {n : ℕ+ // Nat.Coprime (n : ℕ) q},
        (divisorCount (n.val : ℕ) : ℝ) / (2 : ℝ) ^ (n.val : ℕ))) := by
  exact ⟨LambertDigits.Distribution.squarefreeTauNotNormal, LambertDigits.Distribution.oddTauNotNormal,
    LambertDigits.Distribution.threeFilteredTauNotNormal,
    fun _ hq hd => LambertDigits.Distribution.coprimeTauNotNormal hq hd⟩

/-- Proposition 9.5 (prop:badic). A thin Lambert series has the strict
base-adic approximation bound unless integral, has coprime reduced rational
denominator, and is irrational when its coefficient support is infinite. -/
theorem thin_lambert_approximation_and_irrationality (B : ℕ) (hB : 2 ≤ B)
    (c : ℕ → ℤ) (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a)) :
    ((∀ z : ℤ, thinLambertSeries B c ≠ (z : ℝ)) →
      (∀ η : ℝ, 0 < η → ∃ h₀ : ℕ, 1 ≤ h₀ ∧
        ∀ h : ℕ, h₀ ≤ h → ∀ p : ℤ,
          (B : ℝ) ^ (-(1 + η) * (h : ℝ)) <
            |thinLambertSeries B c - (p : ℝ) / (B : ℝ) ^ h|) ∧
        ¬ isBaseAdicRational B (thinLambertSeries B c)) ∧
    (∀ q : ℚ, thinLambertSeries B c = (q : ℝ) → q.den.Coprime B) ∧
    (Set.Infinite {a : ℕ | c a ≠ 0} → Irrational (thinLambertSeries B c)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    exact ⟨LambertDigits.Distribution.thinSeriesApproximation hB c hc hn,
      LambertDigits.Distribution.thinSeriesNotBadicRational hB c hc hn⟩
  · exact LambertDigits.Distribution.thinSeriesRationalDenominator hB c hc
  · exact LambertDigits.Distribution.thinSeriesIrrational hB c hc

/-- Corollary 9.8 (cor:cothin). Thin Lambert perturbations of E(2) and
the binary prime-factor series are irrational, as are all thin complements.
-/
theorem thin_lambert_complements_irrational :
    (∀ c : ℕ → ℤ, Summable (fun a : ℕ => |(c a : ℝ)| / a) →
      Irrational (lambertValue 2 + thinLambertSeries 2 c) ∧
      Irrational (binaryPrimeFactorSeries + thinLambertSeries 2 c)) ∧
    (∀ C : Set ℕ, Summable (fun a : ℕ => if a ∈ C then (1 : ℝ) / a else 0) →
      Irrational (lambertIndexSeries Cᶜ)) := by
  exact LambertDigits.Distribution.thinComplements

/-- Corollary 9.13 (cor:galois). The ideal Lambert series of any finite
Galois number field is normal in an integer base exactly under multiplicative
independence and is normal in every nonintegral Pisot base.
-/
theorem galois_lambert_normal_iff (K : Type u) [Field K] [NumberField K]
    [IsGalois ℚ K] :
    (∀ B : ℕ, 2 ≤ B →
      (isNormal B (idealLambertValue K (B : ℝ)) ↔
        isMultiplicativelyIndependent (Module.finrank ℚ K + 1) B)) ∧
    (∀ β : ℝ, isPisot β → ¬ isIntegerBase β →
      isBetaNormal β (idealLambertValue K β)) := by
  exact LambertDigits.Distribution.galoisClassification K

/-- Corollary 9.15 (cor:gaussian). Gaussian and prime cyclotomic ideal
Lambert series have the stated power-base dichotomies and are normal in
every nonintegral Pisot base, with the exact Gaussian lattice identity.
-/
theorem gaussian_and_cyclotomic_lambert_normal_iff :
    (∀ B : ℕ, 2 ≤ B →
      idealLambertValue (CyclotomicField 4 ℚ) (B : ℝ) = gaussianLatticeValue (B : ℝ) ∧
      (isNormal B (gaussianLatticeValue (B : ℝ)) ↔
        ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 3 ^ r)) ∧
    (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ≠ 2 → ∀ B : ℕ, 2 ≤ B →
      (isNormal B (idealLambertValue (CyclotomicField ℓ ℚ) (B : ℝ)) ↔
        ¬ ∃ r : ℕ, 1 ≤ r ∧ B = ℓ ^ r)) ∧
    (∀ β : ℝ, isPisot β → ¬ isIntegerBase β →
      idealLambertValue (CyclotomicField 4 ℚ) β = gaussianLatticeValue β ∧
      isBetaNormal β (gaussianLatticeValue β) ∧
      isBetaNormal β (idealLambertValue (CyclotomicField 4 ℚ) β)) ∧
    (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ≠ 2 → ∀ β : ℝ,
      isPisot β → ¬ isIntegerBase β →
      isBetaNormal β (idealLambertValue (CyclotomicField ℓ ℚ) β)) := by
  exact ⟨LambertDigits.Distribution.gaussianIntegerClassification,
    LambertDigits.Distribution.cyclotomicIntegerClassification,
    LambertDigits.Distribution.gaussianPisotNormal, LambertDigits.Distribution.cyclotomicPisotNormal⟩

/-- Corollary 9.16 (cor:quadratic-reciprocals). The reciprocal quadratic
recurrences satisfy their Parry and consecutive-pair laws, including the
single density-one set in the positive-sign nonnormal case.
-/
theorem quadratic_reciprocal_digit_laws (k ε : ℤ) (hp : quadraticParameters k ε) :
    let Δ : ℝ := (k : ℝ) ^ 2 - 4 * (ε : ℝ)
    let β : ℝ := ((k : ℝ) + Real.sqrt Δ) / 2
    let uSeries : ℝ := ∑' n : ℕ+, (1 : ℝ) / (quadraticU k ε (n : ℕ) : ℝ)
    let vSeries : ℝ := ∑' n : ℕ+, (1 : ℝ) / (quadraticV k ε (n : ℕ) : ℝ)
    let evenSeries : ℝ := (Real.sqrt Δ)⁻¹ *
      ∑' n : ℕ+, (1 : ℝ) / (quadraticU k ε (2 * (n : ℕ)) : ℝ)
    (haarGeneric (torusPowerOrbit β uSeries 2) ∧
      isBetaNormal β uSeries ∧
      (ε = -1 →
        haarGeneric (torusPowerOrbit β vSeries 2) ∧
        isBetaNormal β vSeries ∧
        haarGeneric (torusPowerOrbit (β ^ 2) evenSeries 2) ∧
        isBetaNormal (β ^ 2) evenSeries) ∧
      (ε = 1 → ¬ isBetaNormal β vSeries ∧
        Tendsto (fullGreedyZeroFrequency β vSeries) atTop (𝓝 1))) ∧
    (ε = 1 → ∃ S : Set ℕ,
      Tendsto (fun N : ℕ =>
        (((Finset.range N).filter (fun n => n ∈ S)).card : ℝ) / N)
        atTop (𝓝 1) ∧
      Tendsto (torusPowerOrbit β vSeries 2)
        (atTop ⊓ Filter.principal S) (𝓝 (0 : UnitAddTorus (Fin 2)))) := by
  dsimp only
  refine ⟨LambertDigits.Distribution.quadraticReciprocalLaws k ε hp, ?_⟩
  intro hε
  subst ε
  have hk : 3 ≤ k := by
    rcases hp with ⟨h, _⟩ | ⟨_, hk⟩
    · norm_num at h
    · exact hk
  exact LambertDigits.Distribution.quadraticPositivePairDensityOne hk

/-- Corollary 9.17 (cor:golden). The Fibonacci reciprocal sum and E(phi)
have golden-base Parry frequencies, no adjacent ones, the exact one-digit
frequency, and uniform consecutive pairs in the unit square.
-/
theorem golden_reciprocal_digit_laws (t : ℝ)
    (ht : t = (∑' n : ℕ+, (1 : ℝ) / (Nat.fib (n : ℕ) : ℝ)) ∨
      t = lambertValueReal Real.goldenRatio) :
    isBetaNormal Real.goldenRatio t ∧
    (∀ n : ℕ, fullGreedyDigits Real.goldenRatio t n = 0 ∨
      fullGreedyDigits Real.goldenRatio t n = 1) ∧
    (∀ n : ℕ, ¬ (fullGreedyDigits Real.goldenRatio t n = 1 ∧
      fullGreedyDigits Real.goldenRatio t (n + 1) = 1)) ∧
    (∀ (r : ℕ) (w : Fin r → ℕ),
      Tendsto (greedyWordFrequency Real.goldenRatio
        (normalizedGreedyValue Real.goldenRatio t) r w) atTop
        (𝓝 ((parryMeasure Real.goldenRatio).real (greedyCylinder Real.goldenRatio r w)))) ∧
    Tendsto (goldenOneFrequency t) atTop (𝓝 ((5 - Real.sqrt 5) / 10)) ∧
    haarGeneric (torusPowerOrbit Real.goldenRatio t 2) ∧
    (∀ a b : Fin 2 → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ b i) →
      (∀ i, b i ≤ 1) →
      Tendsto (fractionalBoxFrequency
        (fun n : ℕ => fun i : Fin 2 => Real.goldenRatio ^ (n + i.val) * t) a b)
        atTop (𝓝 (∏ i : Fin 2, (b i - a i)))) ∧
    (5 - Real.sqrt 5) / 10 = 1 / (Real.goldenRatio ^ 2 + 1) := by
  exact LambertDigits.Distribution.goldenReciprocalLaws t ht

/-- Corollary 9.18 (cor:prime-index). Reciprocal U, V, Fibonacci, Lucas,
and Pisot plus-kernel sums obey the prime reciprocal-divergence criterion
and field exclusions after every thin change of their index sets.
-/
theorem prime_index_reciprocal_normal_iff :
    (∀ k ε : ℤ, quadraticParameters k ε → ∀ P A : Set ℕ,
      (∀ p : ℕ, p ∈ P → Nat.Prime p) →
      Summable (fun n : ℕ => if n ∈ symmDiff A P then (n : ℝ)⁻¹ else 0) →
      (isBetaNormal (quadraticBase k ε) (reciprocalUSeriesOn k ε A) ↔
        ¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0)) ∧
      (isBetaNormal (quadraticBase k ε) (reciprocalVSeriesOn k ε A) ↔
        ¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0)) ∧
      ((¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0)) →
        reciprocalUSeriesOn k ε A ∉ IntermediateField.adjoin ℚ ({quadraticBase k ε} : Set ℝ) ∧
        reciprocalVSeriesOn k ε A ∉ IntermediateField.adjoin ℚ ({quadraticBase k ε} : Set ℝ))) ∧
    (∀ A : Set ℕ,
      Summable (fun n : ℕ =>
        if n ∈ symmDiff A {p : ℕ | Nat.Prime p} then (n : ℝ)⁻¹ else 0) →
      isBetaNormal Real.goldenRatio (fibonacciReciprocalsOn A) ∧
      isBetaNormal Real.goldenRatio (lucasReciprocalsOn A) ∧
      fibonacciReciprocalsOn A ∉ IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) ∧
      lucasReciprocalsOn A ∉ IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ)) ∧
    (∀ β : ℝ, isPisot β → ∀ P A : Set ℕ,
      (∀ p : ℕ, p ∈ P → Nat.Prime p) →
      Summable (fun n : ℕ => if n ∈ symmDiff A P then (n : ℝ)⁻¹ else 0) →
      (isBetaNormal β (plusLambertOn β A) ↔
        ¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0)) ∧
      ((¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0)) →
        plusLambertOn β A ∉ IntermediateField.adjoin ℚ ({β} : Set ℝ))) := by
  exact LambertDigits.Distribution.primeIndices

end LambertDigits
