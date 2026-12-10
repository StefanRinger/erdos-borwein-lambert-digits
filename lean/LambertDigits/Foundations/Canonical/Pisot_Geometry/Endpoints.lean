import LambertDigits.Pisot.Geometry.Assumptions
import LambertDigits.Foundations.Canonical.Pisot_Geometry.IntegerTorus
import LambertDigits.Foundations.Canonical.Pisot_Geometry.ApproximationAssembly

/-! # Greedy-Parry normality interfaces

All conclusions retain the paper's full greedy-Parry normality.
The integer additive criterion has no extra mathematical assumption.
For nonintegral Pisot bases the remaining hypotheses are explicitly
Bertrand--Mathis and a strongly additive torus-sufficiency input.
Necessity and prime-power removal are actual theorems, not assumptions.

The multiplicative declaration is goal-equivalent and does not prove
the unconditional multiplicative conclusion.
-/

namespace LambertDigits.Pisot.Geometry

/-- Lemma. The integer case is proved; only nonintegral
standard theory remains a visible hypothesis.
-/
theorem lemma_9_2_ii (hBM : bertrandMathis1996Noninteger)
    {β : ℝ} (hβ : IsPisot β) (t : ℝ) :
    IsBetaNormal β t ↔ HaarGeneric (torusPowerOrbit β t (pisotDegree β)) := by
  classical
  by_cases hInt : IsIntegerBase β
  · obtain ⟨B, hB, rfl⟩ := exists_natCast_of_isIntegerBase hβ hInt
    exact (haarGeneric_torusPowerOrbit_natCast_iff B hB t).symm
  · exact hBM β hβ hInt t

/-- The proved trace argument, transferred through the exact standard
equivalence. No arithmetic sufficiency assumption is used. -/
theorem betaNormal_not_mem_adjoin
    (hBM : bertrandMathis1996Noninteger)
    {β t : ℝ} (hβ : IsPisot β) (ht : IsBetaNormal β t) :
    t ∉ IntermediateField.adjoin ℚ ({β} : Set ℝ) :=
  not_mem_adjoin_of_powerOrbit_haar hβ ((lemma_9_2_ii hBM hβ t).mp ht)

/-- Necessity in E(ii). No open arithmetic or approximation
assumption occurs in this head. -/
theorem theorem_E_ii_necessary
    (hBM : bertrandMathis1996Noninteger)
    (β : ℝ) (hβ : IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (hnormal : IsBetaNormal β (betaSeries β f)) :
    ActivePrimeDivergence f :=
  activePrimeDivergence_of_powerOrbit_haar hβ f hf hgrowth
    ((lemma_9_2_ii hBM hβ (betaSeries β f)).mp hnormal)

/-- The general thin perturbation step from "Removing prime powers".
Neither the divisor coefficients nor the perturbed number are required
to come from an additive arithmetic function. The coefficient c 1 is retained. -/
theorem betaNormal_add_fullDivisorSum_iff
    (hBM : bertrandMathis1996Noninteger)
    {β : ℝ} (hβ : IsPisot β) (c : ℕ → ℤ)
    (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a)) (t : ℝ) :
    IsBetaNormal β (t + betaSeries β (fullDivisorSum c)) ↔ IsBetaNormal β t := by
  rw [lemma_9_2_ii hBM hβ (t + betaSeries β (fullDivisorSum c)),
    lemma_9_2_ii hBM hβ t]
  exact haarGeneric_torusPowerOrbit_add_iff hβ
    (meanPeriodicApproximation_fullDivisorSum hβ hc)

/-- Theorem, still under the unproved paper obligation.
-/
theorem theorem_E_i (h : openMultiplicativePisotNormality)
    (β : ℝ) (hβ : IsPisot β) (hβint : ¬ IsIntegerBase β)
    (a : ℕ) (g : ℕ → ℤ) (hg : LambertDigits.Resonance.ZeroBlocks.IsM a g) :
    IsBetaNormal β (betaSeries β g) :=
  h β hβ hβint a g hg

/-- E(ii) with proved necessity and prime-power removal.
The integer branch invokes the unconditional existing criterion. -/
theorem theorem_E_ii
    (hBM : bertrandMathis1996Noninteger)
    (hStrong : openStrongAdditivePisotTorusSufficiency)
    (β : ℝ) (hβ : IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ)) :
    IsBetaNormal β (betaSeries β f) ↔ ActivePrimeDivergence f := by
  classical
  by_cases hInt : IsIntegerBase β
  · obtain ⟨B, hB, rfl⟩ := exists_natCast_of_isIntegerBase hβ hInt
    exact theorem_E_ii_integer B hB f hf hgrowth
  · obtain ⟨C, hC⟩ := hgrowth
    have hprime : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C := by
      intro p hp
      simpa only [pow_one, Nat.cast_one, mul_one] using hC p 1 hp le_rfl
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hprime 2 Nat.prime_two)
    have hBMf := hBM β hβ hInt (betaSeries β f)
    constructor
    · intro hnormal
      exact activePrimeDivergence_of_powerOrbit_haar hβ f hf ⟨C, hC⟩ (hBMf.mp hnormal)
    · intro hdiv
      have hF : HaarGeneric (torusPowerOrbit β
          (betaSeries β (LambertDigits.Averages.stronglyAdditiveCompanion f))
          (pisotDegree β)) :=
        hStrong β hβ hInt f ⟨C, hprime⟩ hdiv
      exact hBMf.mpr ((haarGeneric_additive_iff_stronglyAdditive hβ hf hC0 hC).mpr hF)

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.lemma_9_2_ii
#print axioms LambertDigits.Pisot.Geometry.betaNormal_not_mem_adjoin
#print axioms LambertDigits.Pisot.Geometry.theorem_E_ii_necessary
#print axioms LambertDigits.Pisot.Geometry.betaNormal_add_fullDivisorSum_iff
#print axioms LambertDigits.Pisot.Geometry.theorem_E_ii_integer
#print axioms LambertDigits.Pisot.Geometry.theorem_E_i
#print axioms LambertDigits.Pisot.Geometry.theorem_E_ii

set_option pp.proofs false in
#print LambertDigits.Pisot.Geometry.isBetaNormal_natCast_iff
set_option pp.proofs false in
#print LambertDigits.Pisot.Geometry.lemma_9_2_ii
set_option pp.proofs false in
#print LambertDigits.Pisot.Geometry.betaNormal_not_mem_adjoin
set_option pp.proofs false in
#print LambertDigits.Pisot.Geometry.theorem_E_ii_necessary
set_option pp.proofs false in
#print LambertDigits.Pisot.Geometry.betaNormal_add_fullDivisorSum_iff
set_option pp.proofs false in
#print LambertDigits.Pisot.Geometry.theorem_E_ii_integer
set_option pp.proofs false in
#print LambertDigits.Pisot.Geometry.theorem_E_i
set_option pp.proofs false in
#print LambertDigits.Pisot.Geometry.theorem_E_ii
