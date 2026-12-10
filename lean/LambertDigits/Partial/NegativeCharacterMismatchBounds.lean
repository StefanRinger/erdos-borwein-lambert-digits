import LambertDigits.Partial.NegativeCharacterMismatch
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfMismatch

/-! # The literal halfMismatch lower bound for negative real-character signs

The finite prime block is placed inside the exact real cutoff window.
Principal induced products give full mismatch mass. Every other induced
product is handled by its explicit reciprocal character-block bound.
The final statement takes the actual infimum over all admissible real
characters, including imprimitive and principal ones.
-/

noncomputable section
open Filter Finset LambertDigits.Correlation.Interface
open scoped Classical BigOperators Topology
namespace LambertDigits.Partial

/-- Paper: eq:half-mismatch (Equation E.8) and cor:galois-ternary
(Corollary G.6), any actual prime block inside the literal window
contributes its mismatch mass to the exact halfMismatchSum.
-/
theorem finiteMismatchMassLeHalfMismatchSum (P : Set ℕ) {q : ℕ}
    (ψ : DirichletCharacter ℂ q) (A X : ℝ) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime)
    (hlower : ∀ p ∈ S, lam X ^ A < (p : ℝ))
    (hupper : ∀ p ∈ S, (p : ℝ) ≤ halfMismatchUpper X) :
    (∑ p ∈ S, characterMismatchTerm P ψ p) ≤ halfMismatchSum P A X ψ := by
  have heq : (∑ p ∈ S, characterMismatchTerm P ψ p) =
      ∑ p ∈ S.filter (characterMismatch P ψ), (1 : ℝ) / p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    simp only [characterMismatchTerm, hprime p hp, true_and, one_div]
  rw [heq]
  unfold halfMismatchSum
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpS, hmismatch⟩ := mem_filter.mp hp
    have hpN := (Nat.le_floor_iff' (hprime p hpS).ne_zero).mpr (hupper p hpS)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpN),
      hprime p hpS, hlower p hpS, hmismatch⟩
  · intro p hp hnot
    exact div_nonneg zero_le_one (Nat.cast_nonneg p)

/-- Paper: cor:galois-ternary (Corollary G.6), a principal
induced product has full mismatch mass, rather than only half the mass.
-/
theorem negativeCharacterMismatchPrincipal (P : Set ℕ) {m q : ℕ}
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hcop : ∀ p ∈ S, p.Coprime (m * q))
    (hactive : ∀ p ∈ S, p ∈ P ↔ χ (p : ZMod m) = 1)
    (hprincipal : inducedRealProduct χ ψ = 1) :
    (∑ p ∈ S, characterMismatchTerm P ψ p) = ∑ p ∈ S, (1 : ℝ) / p := by
  apply sum_congr rfl
  intro p hp
  have hval : inducedRealProduct χ ψ (p : ZMod (m * q)) = 1 := by
    rw [hprincipal]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime p (m * q)).mpr (hcop p hp))
  rw [negativeCharacterMismatchTerm P χ ψ hχ hψ (hprime p hp) (hcop p hp) (hactive p hp), hval]
  simp only [Complex.div_natCast_re, Complex.one_re]
  ring

/-- Paper: cor:galois-ternary (Corollary G.6), the actual finite
mismatch mass is at least half the full mass minus half the reciprocal
nonprincipal character-block bound.
-/
theorem negativeCharacterMismatchFiniteLower (P : Set ℕ) {m q : ℕ}
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hcop : ∀ p ∈ S, p.Coprime (m * q))
    (hactive : ∀ p ∈ S, p ∈ P ↔ χ (p : ZMod m) = 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : inducedRealProduct χ ψ ≠ 1 →
      ‖∑ p ∈ S, inducedRealProduct χ ψ (p : ZMod (m * q)) / (p : ℂ)‖ ≤ C) :
    ((∑ p ∈ S, (1 : ℝ) / p) - C) / 2 ≤ ∑ p ∈ S, characterMismatchTerm P ψ p := by
  by_cases hprincipal : inducedRealProduct χ ψ = 1
  · rw [negativeCharacterMismatchPrincipal P χ ψ hχ hψ S hprime hcop hactive hprincipal]
    have hmass : 0 ≤ ∑ p ∈ S, (1 : ℝ) / p :=
      sum_nonneg fun p hp => div_nonneg zero_le_one (Nat.cast_nonneg p)
    linarith
  · rw [negativeCharacterMismatchFiniteSum P χ ψ hχ hψ S hprime hcop hactive]
    have hre := Complex.re_le_norm
      (-(∑ p ∈ S, inducedRealProduct χ ψ (p : ZMod (m * q)) / (p : ℂ)))
    simp only [Complex.neg_re, norm_neg] at hre
    linarith [hbound hprincipal]

/-- Paper: eq:half-mismatch (Equation E.8) and cor:galois-ternary
(Corollary G.6), the actual minimum over all real characters obeys
the uniform negative-character block bound, with exact real cutoffs.
-/
theorem halfMismatchLowerOfNegativeCharacter (P : Set ℕ) {m : ℕ}
    (χ : DirichletCharacter ℂ m) (hχ : χ.IsQuadratic)
    (A X : ℝ) (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (hlower : ∀ p ∈ S, lam X ^ A < (p : ℝ))
    (hupper : ∀ p ∈ S, (p : ℝ) ≤ halfMismatchUpper X)
    (hactive : ∀ p ∈ S, p ∈ P ↔ χ (p : ZMod m) = 1)
    (hQ : 1 ≤ Real.log X ^ (1 / 125 : ℝ))
    (hcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ (1 / 125 : ℝ) →
      ∀ p ∈ S, p.Coprime (m * q))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ (1 / 125 : ℝ) →
      ∀ ψ : DirichletCharacter ℂ q, ψ.IsQuadratic → inducedRealProduct χ ψ ≠ 1 →
        ‖∑ p ∈ S, inducedRealProduct χ ψ (p : ZMod (m * q)) / (p : ℂ)‖ ≤ C) :
    ((∑ p ∈ S, (1 : ℝ) / p) - C) / 2 ≤ halfMismatch P A X := by
  apply le_csInf (LambertDigits.Correlation.Construction.halfMismatchCandidates_nonempty P A X hQ)
  rintro y ⟨q, hq, hqQ, ψ, hψ, rfl⟩
  exact (negativeCharacterMismatchFiniteLower P χ ψ hχ hψ S hprime
    (hcop q hq hqQ) hactive hC (hbound q hq hqQ ψ hψ)).trans
    (finiteMismatchMassLeHalfMismatchSum P ψ A X S hprime hlower hupper)

end LambertDigits.Partial
