import LambertDigits.NumberFields.Binary.TwistedIdeals.SplitPrimeBound
import LambertDigits.NumberFields.Binary.ContainedCharactersFinite

/-! # The initial interval and prime support in the split-prime bound

The endpoint has precisely the quantifiers of `lem:fields-split-sign`.
The constant is uniform over the conductor, the primitive quadratic
character, and every real cutoff at least three.
-/
noncomputable section
open Finset LambertDigits.NumberFields.Binary LambertDigits.NumberFields.Binary.TwistedIdeals
open scoped Classical
namespace LambertDigits.NumberFields.Words
variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

/-- A fixed finite set of exceptional conductor primes. -/
def splitSignExceptionalPrimes : Finset ℕ :=
  (containedCharacterExceptions L).biUnion (fun x => x.1.primeFactors)

theorem splitSignExceptionalPrimes_prime {p : ℕ}
    (hp : p ∈ splitSignExceptionalPrimes L) : p.Prime := by
  obtain ⟨x, _, hp⟩ := Finset.mem_biUnion.mp hp
  exact Nat.prime_of_mem_primeFactors hp

/-- A conductor with a prime outside the fixed set is not exceptional. -/
theorem not_exceptional_of_unsupported {q : ℕ} (χ : DirichletCharacter ℂ q)
    (h : ¬ q.primeFactors ⊆ splitSignExceptionalPrimes L) :
    (⟨q, χ⟩ : CharacterCode) ∉ containedCharacterExceptions L := by
  intro hmem
  apply h
  intro p hp
  exact Finset.mem_biUnion.mpr ⟨⟨q, χ⟩, hmem, hp⟩

/-- The finite initial interval has a conductor-independent upper bound. -/
theorem twistedSplitReciprocalSum_le_initial {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic)
    {x X : ℝ} (hx : x ≤ X) :
    twistedSplitReciprocalSum L χ x ≤ (⌊X⌋₊ + 1 : ℕ) := by
  let S := (⌊x⌋₊).primesLE.filter
    (fun p => p ∈ LambertDigits.Applications.Classical.idealCompletelySplitPrimes L)
  have hsub : S ⊆ Finset.range (⌊X⌋₊ + 1) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_mem_primesLE hp').trans (Nat.floor_mono hx)))
  calc
    twistedSplitReciprocalSum L χ x
      ≤ ∑ _p ∈ S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_le
        exact (div_le_one hp0).mpr
          (((abs_le.mp (realCharacter_abs_le_one χ hχ _)).2).trans hp1)
    _ = (S.card : ℝ) := by simp
    _ ≤ (⌊X⌋₊ + 1 : ℕ) := by
      exact_mod_cast ((Finset.card_le_card hsub).trans_eq (Finset.card_range _))

/-- The original one-sided bound holds on the entire printed interval. -/
theorem twistedSplitPrime_reciprocal_upper_bound_from_three :
    ∃ C : ℝ, 0 < C ∧
      ∀ q : ℕ, ∀ hq : NeZero q, ∀ χ : DirichletCharacter ℂ q,
      χ.IsQuadratic → χ ≠ 1 →
      (¬ Nonempty (quadraticCharacterField q χ →ₐ[ℚ] L)) →
      ∀ x : ℝ, 3 ≤ x →
      twistedSplitReciprocalSum L χ x ≤
        C * (1 + Real.log (Real.log (3 * (q : ℝ)))) := by
  obtain ⟨C, X, hC, _, hbound⟩ := twistedSplitPrime_reciprocal_upper_bound L
  let B : ℝ := (⌊X⌋₊ + 1 : ℕ)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C + B, by positivity, ?_⟩
  intro q hq χ hχ hnon hnot x _
  letI : NeZero q := hq
  have hlog := loglog_three_mul_nonneg (NeZero.pos q)
  by_cases hx : X ≤ x
  · have hb := hbound q hq χ hχ hnon hnot x hx
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith)
      (by linarith : 0 ≤ 1 + Real.log (Real.log (3 * (q : ℝ)))))
  · have hb := twistedSplitReciprocalSum_le_initial L χ hχ (le_of_not_ge hx)
    change twistedSplitReciprocalSum L χ x ≤ B at hb
    have hprod := mul_nonneg (show 0 ≤ C + B by positivity) hlog
    nlinarith

/-- `lem:fields-split-sign`: a fixed prime support and all real cutoffs. -/
theorem split_prime_character_bound :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧
      ∃ C : ℝ, 0 < C ∧
      ∀ q : ℕ, ∀ hq : NeZero q, ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ.IsQuadratic → ¬ q.primeFactors ⊆ S →
      ∀ x : ℝ, 3 ≤ x →
      twistedSplitReciprocalSum L χ x ≤
        C * (1 + Real.log (Real.log (3 * (q : ℝ)))) := by
  obtain ⟨C, hC, hbound⟩ := twistedSplitPrime_reciprocal_upper_bound_from_three L
  refine ⟨splitSignExceptionalPrimes L,
    fun p hp => splitSignExceptionalPrimes_prime L hp, C, hC, ?_⟩
  intro q hq χ hprimitive hquad hsupport x hx
  letI : NeZero q := hq
  have hnon : χ ≠ 1 := by
    intro heq
    have hqone : q = 1 := by
      have hh := hprimitive
      rw [DirichletCharacter.isPrimitive_def, heq,
        DirichletCharacter.conductor_one] at hh
      exact hh.symm
    apply hsupport
    simp [hqone]
  exact hbound q hq χ hquad hnon
    (not_embeds_of_not_mem_containedCharacterExceptions L χ hprimitive hquad
      (not_exceptional_of_unsupported L χ hsupport)) x hx

#print axioms splitSignExceptionalPrimes
#print axioms splitSignExceptionalPrimes_prime
#print axioms not_exceptional_of_unsupported
#print axioms twistedSplitReciprocalSum_le_initial
#print axioms twistedSplitPrime_reciprocal_upper_bound_from_three
#print axioms split_prime_character_bound
end LambertDigits.NumberFields.Words
