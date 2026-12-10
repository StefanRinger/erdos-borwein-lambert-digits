import LambertDigits.VocabularyCore
import LambertDigits.Distribution.PrimeIndices
import LambertDigits.Distribution.ThinPisot
import LambertDigits.Distribution.FrameworkShort

/-! # Pisot-base normality

English statements for the paper.
-/

noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology symmDiff
namespace LambertDigits

/-- Theorem 7.1 (thm:J). Every extended multiplicative coefficient series on a nonzero expanding seed of an integral Pisot matrix of degree at least two has a uniformly distributed torus orbit. -/
theorem multiplicative_pisot_orbit_uniform :
    ∀ (q : ℕ) (hq : 2 ≤ q) (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ)
        (hA : isPisotMatrix A β) (v : Fin q → ℤ) (hv : v ≠ 0)
        (a : ℕ) (u : ℕ → ℤ) (hu : isExtendedMultiplicative a u),
    haarGeneric
      (matrixOrbit A (matrixSeriesPoint A β v u)) := by
  exact @LambertDigits.Normality.Divergence.theoremJ

/-- Corollary 7.2 (cor:pisot-lambert). Every extended multiplicative series is generic for the Parry measure in a Pisot base of degree at least two, including the Lambert divisor series. -/
theorem multiplicative_pisot_series_normal :
    (∀ (β : ℝ), isPisot β → 2 ≤ pisotDegree β →
      ∀ (a : ℕ) (u : ℕ → ℤ), isExtendedMultiplicative a u →
        isBetaNormal β (betaSeries β u)) ∧
    (∀ (β : ℝ), isPisot β → 2 ≤ pisotDegree β →
      isBetaNormal β (lambertValueReal β) ∧
      lambertValueReal β =
        ∑' n : ℕ+, (divisorCount (n : ℕ) : ℝ) / β ^ (n : ℕ)) := by
  
  refine ⟨@LambertDigits.Normality.Divergence.pisotMStarNormal, ?_⟩
  intro β hβ hq
  exact ⟨LambertDigits.Normality.Divergence.pisotLambertNormal β hβ hq,
    LambertDigits.Distribution.lambertDivisorIdentity hβ.1⟩

/-- Theorem 7.3 (thm:addpisot). For tame integer-valued additive coefficients, active prime divergence is equivalent to torus uniform distribution and full greedy normality, and implies exclusion from the Pisot field, including every prime-index Lambert subseries. -/
theorem additive_pisot_normal_iff_prime_divergence :
    (∀ (β : ℝ) (hβ : isPisot β) (f : ℕ → ℤ),
      (∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n →
        f (m * n) = f m + f n) →
      (∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
        |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ)) →
      (activePrimeDivergence f ↔
        haarGeneric (torusPowerOrbit β (betaSeries β f) (pisotDegree β))) ∧
      (activePrimeDivergence f ↔ isBetaNormal β (betaSeries β f)) ∧
      (activePrimeDivergence f →
        betaSeries β f ∉ IntermediateField.adjoin ℚ ({β} : Set ℝ))) ∧
    (∀ (β : ℝ), isPisot β → ∀ P : Set ℕ,
      (∀ p ∈ P, p.Prime) →
      (isBetaNormal β
        (∑' p : ℕ+, if (p : ℕ) ∈ P then 1 / (β ^ (p : ℕ) - 1) else 0) ↔
        ¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0)) ∧
      ((¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0)) →
        (∑' p : ℕ+, if (p : ℕ) ∈ P then 1 / (β ^ (p : ℕ) - 1) else 0) ∉
          IntermediateField.adjoin ℚ ({β} : Set ℝ))) := by
  constructor
  · intro β hβ f hf hgrowth
    
    have ht := LambertDigits.Entropy.theorem_9_5_torus β hβ f hf hgrowth
    have hn := LambertDigits.Applications.Natural.additivePisotCriterion β hβ f hf hgrowth
    exact ⟨ht.symm, hn.symm, fun hdiv =>
      LambertDigits.Pisot.Geometry.not_mem_adjoin_of_powerOrbit_haar hβ (ht.mpr hdiv)⟩
  · intro β hβ P hP
    
    exact LambertDigits.Distribution.thinSetPisot β hβ P P hP (by simp)

/-- Corollary 7.4 (cor:thin). Thin divisor perturbations preserve the additive Pisot criterion and field exclusion, including Lambert index sets differing thinly from a set of primes. -/
theorem thin_perturbation_pisot_criterion :
    (∀ (β : ℝ) (hβ : isPisot β) (f : ℕ → ℤ)
        (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
        (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
          |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
        (c : ℕ → ℤ) (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a)),
    (isBetaNormal β
      (∑' n : ℕ+, ((f (n : ℕ) + fullDivisorSum c (n : ℕ) : ℤ) : ℝ) /
        β ^ (n : ℕ)) ↔
      ¬ Summable (fun p : Nat.Primes =>
        if f (p : ℕ) = 0 then (0 : ℝ) else ((p : ℕ) : ℝ)⁻¹)) ∧
    ((¬ Summable (fun p : Nat.Primes =>
        if f (p : ℕ) = 0 then (0 : ℝ) else ((p : ℕ) : ℝ)⁻¹)) →
      (∑' n : ℕ+, ((f (n : ℕ) + fullDivisorSum c (n : ℕ) : ℤ) : ℝ) /
        β ^ (n : ℕ)) ∉ IntermediateField.adjoin ℚ ({β} : Set ℝ))) ∧
    (∀ (β : ℝ) (hβ : isPisot β) (A P : Set ℕ)
        (hP : ∀ p ∈ P, p.Prime)
        (hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0)),
    (isBetaNormal β
      (∑' a : ℕ+, if (a : ℕ) ∈ A then 1 / (β ^ (a : ℕ) - 1) else 0) ↔
      ¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0)) ∧
    ((¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0)) →
      (∑' a : ℕ+, if (a : ℕ) ∈ A then 1 / (β ^ (a : ℕ) - 1) else 0) ∉
        IntermediateField.adjoin ℚ ({β} : Set ℝ))) := by
  exact ⟨@LambertDigits.Distribution.thinPisot,
    @LambertDigits.Distribution.thinSetPisot⟩

/-- Theorem 7.5 (thm:addpisot-twist). Periodic factors nonzero on reduced residues preserve the additive Pisot equivalences and field exclusion, while failure of active divergence excludes torus uniform distribution for every periodic factor. -/
theorem periodic_factor_pisot_criterion :
    (∀ (β : ℝ) (hβ : isPisot β) (f : ℕ → ℤ)
        (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
        (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
          |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
        (c : ℕ → ℤ) (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a))
        (χ π : ℤ → ℤ) (k₀ : ℕ) (hk : 0 < k₀)
        (hχ : Function.Periodic χ (k₀ : ℤ)) (hπ : Function.Periodic π (k₀ : ℤ))
        (hχnz : isNonzeroOnReducedResidues k₀ χ),
    (activePrimeDivergence f ↔
      haarGeneric (torusPowerOrbit β
        (periodicFactorSeries β χ f c π) (pisotDegree β))) ∧
    (activePrimeDivergence f ↔
      isBetaNormal β (periodicFactorSeries β χ f c π))) ∧
    (∀ (β : ℝ) (hβ : isPisot β) (f : ℕ → ℤ)
        (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
        (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
          |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
        (c : ℕ → ℤ) (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a))
        (χ π : ℤ → ℤ) (k₀ : ℕ) (hk : 0 < k₀)
        (hχ : Function.Periodic χ (k₀ : ℤ)) (hπ : Function.Periodic π (k₀ : ℤ))
        (hχnz : isNonzeroOnReducedResidues k₀ χ)
        (hdiv : activePrimeDivergence f),
    periodicFactorSeries β χ f c π ∉ IntermediateField.adjoin ℚ ({β} : Set ℝ)) ∧
    (∀ (β : ℝ) (hβ : isPisot β) (f : ℕ → ℤ)
        (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
        (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
          |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
        (c : ℕ → ℤ) (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a))
        (χ π : ℤ → ℤ) (k₀ : ℕ) (hk : 0 < k₀)
        (hχ : Function.Periodic χ (k₀ : ℤ)) (hπ : Function.Periodic π (k₀ : ℤ))
        (hnd : ¬ activePrimeDivergence f),
    ¬ haarGeneric (torusPowerOrbit β (periodicFactorSeries β χ f c π) (pisotDegree β))) := by
  refine ⟨@LambertDigits.Distribution.periodicTwistCriterion, @LambertDigits.Distribution.periodicTwistNotMem, ?_⟩
  intro β hβ f hf hgrowth c hc χ π k hk hχ hπ hnd hH
  
  exact LambertDigits.Distribution.periodicTwistNonnormal β hβ f hf hgrowth c hc χ π k hk hχ hπ hnd
    ((LambertDigits.Pisot.Parry.lemma_9_2_ii hβ _).mpr hH)

end LambertDigits
