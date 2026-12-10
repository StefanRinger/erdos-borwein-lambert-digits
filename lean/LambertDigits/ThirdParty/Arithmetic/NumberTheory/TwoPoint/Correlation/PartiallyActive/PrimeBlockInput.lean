/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.Correlation.Interface.PartiallyActive
import LambertDigits.Primes.SiegelWalfisz.Endpoints
import LambertDigits.Primes.ShortSums.Targets

/-! # The two prime-twist bounds from the existing three prime blocks

Paper: `as:twists` (Lemma E.14).

These are the three closed block providers already used by
`LambertDigits.Correlation.Natural.prime_distance_input`. The conjugation is applied to the entire finite
sum without constructing a new Dirichlet character.

All four declarations use only propext, Classical.choice and Quot.sound.
-/

noncomputable section

open scoped BigOperators Classical

namespace LambertDigits.Correlation.Construction

/-- Paper: as:twists (Lemma E.14), exact conjugation of the prime block. -/
theorem primeTwistBlockSum_eq_star {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t U V : ℝ) :
    LambertDigits.Correlation.Interface.primeTwistBlockSum χ t U V = star (LambertDigits.PrimeInputs.primeBlockSum χ t U V) := by
  simp only [LambertDigits.Correlation.Interface.primeTwistBlockSum, LambertDigits.PrimeInputs.primeBlockSum,
    Nat.primesLE_eq_filter_range, Finset.filter_filter, LambertDigits.PrimeInputs.archPhase,
    star_sum, star_div₀, star_natCast, starRingEnd_apply]

/-- Paper: as:twists (Lemma E.14), conjugation preserves the block norm. -/
theorem norm_primeTwistBlockSum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t U V : ℝ) :
    ‖LambertDigits.Correlation.Interface.primeTwistBlockSum χ t U V‖ = ‖LambertDigits.PrimeInputs.primeBlockSum χ t U V‖ := by
  rw [primeTwistBlockSum_eq_star, norm_star]

/-- Paper: as:twists (Lemma E.14), combining the small, large and middle
height ranges with one absolute constant and one threshold. -/
theorem primeBlockInput_of_blocks
    (hsmall : LambertDigits.PrimeInputs.primeBlockSmallHeight)
    (hlarge : LambertDigits.PrimeInputs.primeBlockLargeHeight)
    (hmiddle : LambertDigits.PrimeInputs.primeBlockMeanHeight) : LambertDigits.Correlation.Interface.PrimeBlockInput := by
  obtain ⟨Cs, Xs, hCs, hXs, hs⟩ := hsmall
  obtain ⟨Cl, Xl, _hCl, _hXl, hl⟩ := hlarge
  obtain ⟨Cm, Xm, _hCm, _hXm, hm⟩ := hmiddle
  refine ⟨max Cs (max Cl Cm), max Xs (max Xl Xm),
    hCs.trans_le (le_max_left _ _), hXs.trans (le_max_left _ _), ?_⟩
  intro X hXX q hq hqQ χ t ht
  have hxs : Xs ≤ X := (le_max_left Xs (max Xl Xm)).trans hXX
  have hxl : Xl ≤ X :=
    (le_max_left Xl Xm).trans ((le_max_right Xs (max Xl Xm)).trans hXX)
  have hxm : Xm ≤ X :=
    (le_max_right Xl Xm).trans ((le_max_right Xs (max Xl Xm)).trans hXX)
  have hqQ' : (q : ℝ) ≤ LambertDigits.PrimeInputs.modulusBound X := hqQ
  have hsC : Cs ≤ max Cs (max Cl Cm) := le_max_left _ _
  have hlC : Cl ≤ max Cs (max Cl Cm) :=
    (le_max_left Cl Cm).trans (le_max_right Cs (max Cl Cm))
  have hmC : Cm ≤ max Cs (max Cl Cm) :=
    (le_max_right Cl Cm).trans (le_max_right Cs (max Cl Cm))
  constructor
  · intro hcase
    rw [norm_primeTwistBlockSum]
    by_cases hheight : 10 * LambertDigits.Collision.lambda X ≤ |t|
    · exact (hl X hxl q hq hqQ' χ t hheight ht).trans hlC
    · have hnonprincipal : χ ≠ 1 := hcase.resolve_right hheight
      exact (hs X hxs q hq hqQ' χ hnonprincipal t (lt_of_not_ge hheight)).trans hsC
  · intro hprincipal htlo hthi
    subst χ
    rw [norm_primeTwistBlockSum]
    exact (hm X hxm q hq hqQ' t htlo hthi).trans hmC

/-- Paper: as:twists (Lemma E.14), closed prime-only input from the same
three block providers as `LambertDigits.Correlation.Natural.prime_distance_input`.
-/
theorem primeBlockInput : LambertDigits.Correlation.Interface.PrimeBlockInput :=
  primeBlockInput_of_blocks
    LambertDigits.Primes.SiegelWalfisz.prime_block_small_height
    LambertDigits.Primes.ShortSums.prime_block_large_height
    LambertDigits.Primes.SiegelWalfisz.prime_block_mean_height

#check @primeTwistBlockSum_eq_star
#check @norm_primeTwistBlockSum
#check @primeBlockInput_of_blocks
#check @primeBlockInput
#print axioms primeTwistBlockSum_eq_star
#print axioms norm_primeTwistBlockSum
#print axioms primeBlockInput_of_blocks
#print axioms primeBlockInput

end LambertDigits.Correlation.Construction

end
