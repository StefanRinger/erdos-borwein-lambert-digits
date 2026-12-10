import LambertDigits.Partial.CharacterPrimeBlockLimits
import LambertDigits.Correlation.Interface.PartiallyActive

/-! # Character-case uniqueness and density from the existing prime-only input -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Partial
set_option backward.isDefEq.respectTransparency false

/-- Paper: def:half-character-case (Definition E.17), the already
proved prime-only input gives the required bounded real prime block for
each fixed nonprincipal character, with no new fixed-modulus PNT input. -/
theorem fixedCharacterPrimeBlockBound (hblocks : LambertDigits.Correlation.Interface.PrimeBlockInput)
    {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ᶠ X : ℝ in atTop, ‖characterPrimeBlock χ X‖ ≤ C := by
  obtain ⟨C, X₀, hC, hX₀, hblock⟩ := hblocks
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop X₀,
    LambertDigits.PrimeInputs.modulus_bound_tendsto.eventually_ge_atTop (q : ℝ)] with X hX hQ
  have h := (hblock X hX q hq hQ χ 0 (by simpa using sq_nonneg X)).1 (Or.inl hχ)
  simpa only [LambertDigits.Correlation.Interface.primeTwistBlockSum, characterPrimeBlock, characterBlockPrimes,
    LambertDigits.PrimeInputs.blockLowerBound, Nat.primesLE_eq_filter_range, filter_filter,
    zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    starRingEnd_apply] using h

/-- Paper: def:half-character-case (Definition E.17), the minus
set of every fixed nonprincipal real character has divergent reciprocal
prime mass, using only the already closed prime block theorem. -/
theorem realCharacterMinusNotSummable (hblocks : LambertDigits.Correlation.Interface.PrimeBlockInput)
    {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (hχreal : χ.IsQuadratic) (hχ : χ ≠ 1) :
    ¬ Summable (characterMinusTerm χ) :=
  characterMinusNotSummableOfBoundedTwist hq χ hχreal
    (fixedCharacterPrimeBlockBound hblocks hq χ hχ)

/-- Paper: def:half-character-case (Definition E.17), the primitive
real character matching an active set up to summable reciprocal-prime
mass is unique, including equality of the actual conductors. -/
theorem characterCaseWitnessUnique (hblocks : LambertDigits.Correlation.Interface.PrimeBlockInput)
    (P : Set ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (hχreal : χ.IsQuadratic) (hψreal : ψ.IsQuadratic)
    (hsχ : Summable (characterMismatchTerm P χ))
    (hsψ : Summable (characterMismatchTerm P ψ)) :
    (⟨m, χ⟩ : Σ q : ℕ, DirichletCharacter ℂ q) = ⟨n, ψ⟩ := by
  by_contra hne
  have hnonprincipal := distinctPrimitiveRealProductNonprincipal hm hn χ ψ
    hχ hψ hχreal hψreal hne
  have hreal := quadraticCharacterProduct
    (χ.changeLevel (Nat.dvd_mul_right m n)) (ψ.changeLevel (Nat.dvd_mul_left n m))
    (quadraticCharacterChangeLevel _ χ hχreal) (quadraticCharacterChangeLevel _ ψ hψreal)
  exact realCharacterMinusNotSummable hblocks (Nat.mul_pos hm hn) _ hreal hnonprincipal
    (inducedProductMinusSummable P χ ψ hχreal hsχ hsψ)

/-- Paper: def:half-character-case (Definition E.17), the actual
positive Mertens density of a character-case active set is exactly one half. -/
theorem characterCaseDensityHalf (hblocks : LambertDigits.Correlation.Interface.PrimeBlockInput)
    {P : Set ℕ} {κ : ℝ} (hκ : 0 < κ) (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P κ)
    {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (hχreal : χ.IsQuadratic) (hs : Summable (characterMismatchTerm P χ)) :
    κ = 1 / 2 :=
  characterDensityHalfOfBoundedTwist hM hq χ hχreal hs
    (fixedCharacterPrimeBlockBound hblocks hq χ (characterMismatchNonprincipal hκ hM χ hs))

end LambertDigits.Partial
