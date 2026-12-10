import LambertDigits.Partial.CharacterMismatchTail
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfMismatch

/-! # The literal half-density mismatch tends to zero in the character case -/

noncomputable section
open Finset Filter LambertDigits.Correlation.Interface
open scoped Classical BigOperators Topology
namespace LambertDigits.Partial
set_option backward.isDefEq.respectTransparency false

/-- Paper: def:half-character-case (Definition E.17), the actual
finite mismatch block ending at `halfMismatchUpper` is bounded by the
complete symmetric-difference tail above its exact real lower cutoff. -/
theorem halfMismatchSumLeCharacterTail (P : Set ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hs : Summable (characterMismatchTerm P χ))
    (A X : ℝ) :
    halfMismatchSum P A X χ ≤ characterMismatchTail P χ (lam X ^ A) := by
  let S : Finset ℕ := (range (⌊halfMismatchUpper X⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ lam X ^ A < (p : ℝ) ∧ characterMismatch P χ p)
  have heq : halfMismatchSum P A X χ = ∑ p ∈ S, characterMismatchTerm P χ p := by
    unfold halfMismatchSum
    apply sum_congr
    · ext p
      simp only [S, mem_filter, characterMismatch]
    · intro p hp
      have hp' : p.Prime ∧ lam X ^ A < (p : ℝ) ∧ characterMismatch P χ p :=
        (mem_filter.mp hp).2
      rw [characterMismatchTerm, if_pos ⟨hp'.1, hp'.2.2⟩]
      exact one_div _
  rw [heq]
  exact characterMismatchFiniteLeTail P χ hs (lam X ^ A) S
    (fun p hp => (mem_filter.mp hp).2.2.1)

/-- Paper: def:half-character-case (Definition E.17), once the
fixed character conductor lies below the actual growing modulus bound,
the literal mismatch lies between zero and the real full mismatch tail. -/
theorem characterCaseMismatchBounds (P : Set ℕ) {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic)
    (hs : Summable (characterMismatchTerm P χ)) (A X : ℝ)
    (hQ : (q : ℝ) ≤ Real.log X ^ (1 / 125 : ℝ)) :
    0 ≤ halfMismatch P A X ∧
      halfMismatch P A X ≤ characterMismatchTail P χ (lam X ^ A) := by
  have hQone : 1 ≤ Real.log X ^ (1 / 125 : ℝ) :=
    (by exact_mod_cast hq : (1 : ℝ) ≤ q).trans hQ
  refine ⟨LambertDigits.Correlation.Construction.halfMismatch_nonneg P A X hQone, ?_⟩
  exact (LambertDigits.Correlation.Construction.halfMismatch_le_sum P A X hq hQ χ hχ).trans
    (halfMismatchSumLeCharacterTail P χ hs A X)

/-- Paper: def:half-character-case (Definition E.17), the actual
half-density mismatch `Delta_A` tends to zero for every fixed allowed
cutoff exponent in the character case. -/
theorem characterCaseMismatchTendsto (P : Set ℕ) {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic)
    (hs : Summable (characterMismatchTerm P χ)) (A : ℝ) (hA : 1 ≤ A) :
    Tendsto (halfMismatch P A) atTop (𝓝 0) := by
  have hevent : ∀ᶠ X : ℝ in atTop,
      0 ≤ halfMismatch P A X ∧
        halfMismatch P A X ≤ characterMismatchTail P χ (lam X ^ A) := by
    filter_upwards [LambertDigits.PrimeInputs.modulus_bound_tendsto.eventually_ge_atTop (q : ℝ)] with X hQ
    exact characterCaseMismatchBounds P hq χ hχ hs A X hQ
  exact squeeze_zero' (hevent.mono (fun _ h => h.1)) (hevent.mono (fun _ h => h.2))
    (characterMismatchPowerTailTendsto P χ hs (zero_lt_one.trans_le hA))

end LambertDigits.Partial
