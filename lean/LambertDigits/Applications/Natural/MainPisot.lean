import LambertDigits.Normality.Divergence.PisotEndpoints
import LambertDigits.Applications.Natural.DivisorClassification
import LambertDigits.Entropy.AdditiveSequences

/-! # The complete Pisot main theorem, including its additive criterion -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Applications.Natural
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Binary.PrimeFactorPowers

def primeFactorData (a : ℕ) (ha : 2 ≤ a) (multiplicity : Bool) : MData a where
  two_le_a := ha
  G := fun v => a ^ localCount multiplicity v
  G_zero := by simp
  G_one := by simp
  K := (a : ℝ)
  two_le_K := by exact_mod_cast ha
  growth := by
    intro v
    push_cast
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ a by omega))
      (localCount_le multiplicity v)

/-- Paper: thm:main-pisot (Main Theorem), the actual two prime-factor examples.
-/
theorem primeFactorDataCoeff (a : ℕ) (ha : 2 ≤ a) (multiplicity : Bool) (n : ℕ) :
    (primeFactorData a ha multiplicity).coeff n = (a : ℤ) ^ primeCount multiplicity n := by
  simp only [MData.coeff, primeFactorData, Nat.cast_pow]
  rw [prod_pow_eq_pow_sum, sum_localCount]

/-- Paper: thm:main-pisot (Main Theorem), with arbitrary a≥2.
-/
theorem factorPowerIsM (a : ℕ) (ha : 2 ≤ a) (multiplicity : Bool) :
    IsM a (fun n => (a : ℤ) ^ primeCount multiplicity n) :=
  ⟨primeFactorData a ha multiplicity,
    fun n _ => (primeFactorDataCoeff a ha multiplicity n).symm⟩

/-- Paper: thm:main-pisot (Main Theorem), every ordinary local factor.
-/
theorem ordinaryPisotNormal (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hnotint : ¬LambertDigits.Pisot.Geometry.IsIntegerBase β) {a : ℕ} {g : ℕ → ℤ} (hg : IsM a g) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Geometry.betaSeries β g) :=
  LambertDigits.Normality.Divergence.pisotMStarNormal β hβ (LambertDigits.Pisot.Geometry.two_le_pisotDegree_of_not_integer hβ hnotint)
    a g (LambertDigits.Normality.Divergence.isMStarDiv_of_isMStar hg.isMStar)

/-- Paper: thm:main-pisot (Main Theorem), all Pisot bases, with
the direct entropy conclusion and the closed greedy-Parry equivalence.
-/
theorem additivePisotCriterion (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ)) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Geometry.betaSeries β f) ↔
      ¬Summable (fun p : Nat.Primes =>
        if f (p : ℕ) = 0 then (0 : ℝ) else ((p : ℕ) : ℝ)⁻¹) := by
  exact (LambertDigits.Pisot.Parry.lemma_9_2_ii hβ (LambertDigits.Pisot.Geometry.betaSeries β f)).trans
    (LambertDigits.Entropy.theorem_9_5_torus β hβ f hf hgrowth)

/-- Paper: thm:main-pisot (Main Theorem), both parts and all named
examples, with full greedy Parry normality and no analytic premise.
-/
theorem mainPisot :
    (∀ (β : ℝ), LambertDigits.Pisot.Geometry.IsPisot β → ¬LambertDigits.Pisot.Geometry.IsIntegerBase β →
      (∀ (a : ℕ) (g : ℕ → ℤ), IsM a g → LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Geometry.betaSeries β g)) ∧
      (∀ a : ℕ, 2 ≤ a →
        LambertDigits.Pisot.Geometry.IsBetaNormal β (∑' n : ℕ+, (a : ℝ) ^ LambertDigits.Digits.Laws.omega (n : ℕ) / β ^ (n : ℕ)) ∧
        LambertDigits.Pisot.Geometry.IsBetaNormal β
          (∑' n : ℕ+, (a : ℝ) ^ ArithmeticFunction.cardFactors (n : ℕ) / β ^ (n : ℕ))) ∧
      (∀ k : ℕ, 2 ≤ k → LambertDigits.Pisot.Geometry.IsBetaNormal β
        (∑' n : ℕ+, (LambertDigits.Applications.Classical.orderedDivisorCount k (n : ℕ) : ℝ) / β ^ (n : ℕ))) ∧
      LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Transfer.erdosBorweinBeta β)) ∧
    (∀ (β : ℝ), LambertDigits.Pisot.Geometry.IsPisot β → ∀ f : ℕ → ℤ,
      (∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n) →
      (∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j → |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ)) →
      (LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Geometry.betaSeries β f) ↔
        ¬Summable (fun p : Nat.Primes =>
          if f (p : ℕ) = 0 then (0 : ℝ) else ((p : ℕ) : ℝ)⁻¹))) := by
  refine ⟨?_, fun β hβ f hf hgrowth => additivePisotCriterion β hβ f hf hgrowth⟩
  intro β hβ hnotint
  refine ⟨fun _ _ hg => ordinaryPisotNormal β hβ hnotint hg, ?_, ?_,
    LambertDigits.Normality.Divergence.pisotLambertNormal β hβ
      (LambertDigits.Pisot.Geometry.two_le_pisotDegree_of_not_integer hβ hnotint)⟩
  · intro a ha
    constructor
    · simpa only [LambertDigits.Pisot.Geometry.betaSeries, Int.cast_pow, Int.cast_natCast, primeCount, Bool.false_eq_true,
        if_false] using ordinaryPisotNormal β hβ hnotint (factorPowerIsM a ha false)
    · simpa only [LambertDigits.Pisot.Geometry.betaSeries, Int.cast_pow, Int.cast_natCast, primeCount, if_true] using
        ordinaryPisotNormal β hβ hnotint (factorPowerIsM a ha true)
  · intro k hk
    simpa only [LambertDigits.Pisot.Geometry.betaSeries, LambertDigits.Applications.Classical.orderedDivisorCoefficients, Int.cast_natCast] using
      ordinaryPisotNormal β hβ hnotint (LambertDigits.Applications.Classical.orderedDivisorCoefficients_isM hk)

end LambertDigits.Applications.Natural
#print axioms LambertDigits.Applications.Natural.primeFactorDataCoeff
#print axioms LambertDigits.Applications.Natural.factorPowerIsM
#print axioms LambertDigits.Applications.Natural.ordinaryPisotNormal
#print axioms LambertDigits.Applications.Natural.additivePisotCriterion
#print axioms LambertDigits.Applications.Natural.mainPisot
