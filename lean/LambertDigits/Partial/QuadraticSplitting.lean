import LambertDigits.Applications.Classical.IdealsMStarDefinitions
import LambertDigits.Partial.QuadraticLegendreCriterion
import LambertDigits.Partial.KummerDedekindRootCriterion

/-! # Actual completely split primes and roots of an integral minimal polynomial

The prime ideals and their inertia degrees are exactly the existing arithmetic
objects. Kummer–Dedekind supplies the factors; the Galois action makes their
inertia degrees equal. No abstract replacement for the split-prime set is used.
-/

noncomputable section
open Polynomial NumberField RingOfIntegers LambertDigits.Applications.Classical
open scoped NumberField Classical

namespace LambertDigits.Partial

/-- Paper: cor:galois-ternary (Corollary G.6) and cor:galois-pure-resonance
(Corollary G.7), the actual Galois split-prime/minimal-polynomial bridge.
-/
theorem completelySplitIffMinpolyRoot
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (θ : 𝓞 K) {p : ℕ} (hp : p.Prime)
    (hindex : ¬ p ∣ RingOfIntegers.exponent θ)
    (hunramified : p ∉ idealRamifiedPrimes K) :
    p ∈ idealCompletelySplitPrimes K ↔
      ∃ x : ZMod p, (Polynomial.map (Int.castRingHom (ZMod p))
        (minpoly ℤ θ)).IsRoot x := by
  rw [← existsInertiaDegreeOneIffMinpolyRoot K θ hp hindex]
  constructor
  · intro hsplit
    let P : IdealPrimesAbove K p :=
      idealPrimeEnumeration K p ⟨0, idealPrimeNumber_pos K hp⟩
    exact ⟨P, hsplit.2.2 P⟩
  · rintro ⟨P, hP⟩
    refine ⟨hp, hunramified, ?_⟩
    intro Q
    exact (idealPrimeWeight_eq_of_galois K p Q P).trans hP

/-- Paper: cor:galois-ternary (Corollary G.6) and cor:galois-pure-resonance
(Corollary G.7), the actual split-prime criterion for a quadratic minpoly.
-/
theorem completelySplitIffQuadraticLegendre
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (θ : 𝓞 K) (b c : ℤ)
    (hform : minpoly ℤ θ = X ^ 2 + C b * X + C c)
    {p : ℕ} [Fact p.Prime] [NeZero (2 : ZMod p)]
    (hindex : ¬ p ∣ RingOfIntegers.exponent θ)
    (hunramified : p ∉ idealRamifiedPrimes K)
    (hdiscrim : ((b ^ 2 - 4 * c : ℤ) : ZMod p) ≠ 0) :
    p ∈ idealCompletelySplitPrimes K ↔ legendreSym p (b ^ 2 - 4 * c) = 1 := by
  rw [completelySplitIffMinpolyRoot K θ (Fact.out : p.Prime) hindex hunramified, hform]
  exact quadraticPolynomialRootIffLegendre b c hdiscrim

end LambertDigits.Partial

#print axioms LambertDigits.Partial.completelySplitIffMinpolyRoot
#print axioms LambertDigits.Partial.completelySplitIffQuadraticLegendre
