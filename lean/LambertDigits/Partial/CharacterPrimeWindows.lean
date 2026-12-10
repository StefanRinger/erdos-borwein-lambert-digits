import LambertDigits.Partial.CharacterCaseComparison

/-! # Exact finite prime-window identities in the character case -/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Partial

/-- Paper: def:half-character-case (Definition E.17), the absolute
difference between the actual two prime indicators is exactly the
reciprocal symmetric-difference summand, including zero character values. -/
theorem characterMismatchTermAbs (P : Set ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (p : ℕ) :
    |primeSetReciprocalTerm P p - characterMinusTerm χ p| = characterMismatchTerm P χ p := by
  have hinv : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  by_cases hp : p.Prime <;> by_cases hP : p ∈ P <;>
    by_cases hminus : χ (p : ZMod q) = -1 <;>
    simp [primeSetReciprocalTerm, characterMinusTerm, characterMismatchTerm,
      characterMismatch, hp, hP, hminus, abs_of_nonneg hinv]

/-- Paper: def:half-character-case (Definition E.17), every finite
window of the active set and the real minus set differs by at most the
total genuinely summable symmetric-difference mass. -/
theorem characterMismatchFiniteMassBound (P : Set ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hs : Summable (characterMismatchTerm P χ))
    (S : Finset ℕ) :
    |(∑ p ∈ S, primeSetReciprocalTerm P p) - (∑ p ∈ S, characterMinusTerm χ p)| ≤
      ∑' p, characterMismatchTerm P χ p := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ S, |primeSetReciprocalTerm P p - characterMinusTerm χ p| :=
      abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ S, characterMismatchTerm P χ p := by simp_rw [characterMismatchTermAbs]
    _ ≤ _ := hs.sum_le_tsum S (fun p _ => characterMismatchTermNonnegative P χ p)

/-- Paper: def:half-character-case (Definition E.17), the exact
real-character reciprocal identity at a prime coprime to the modulus. -/
theorem realCharacterReciprocalIdentity {q p : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) (hp : p.Prime) (hcop : p.Coprime q) :
    star (χ (p : ZMod q)) / (p : ℂ) =
      (((p : ℝ)⁻¹ - 2 * characterMinusTerm χ p : ℝ) : ℂ) := by
  have hnonzero : χ (p : ZMod q) ≠ 0 := MulChar.apply_ne_zero_iff.mpr
    ((ZMod.isUnit_iff_coprime p q).mpr hcop)
  rcases hχ (p : ZMod q) with hzero | hone | hminus
  · exact (hnonzero hzero).elim
  · norm_num [characterMinusTerm, primeSetReciprocalTerm, hp, hone]
  · simp [characterMinusTerm, primeSetReciprocalTerm, hp, hminus]
    ring

/-- Paper: def:half-character-case (Definition E.17), on the
actual finite prime window the real character twist equals full mass
minus twice its genuine minus-set mass. -/
theorem realCharacterPrimeWindowIdentity {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hcop : ∀ p ∈ S, p.Coprime q) :
    (∑ p ∈ S, star (χ (p : ZMod q)) / (p : ℂ)) =
      (((∑ p ∈ S, (p : ℝ)⁻¹) - 2 * (∑ p ∈ S, characterMinusTerm χ p) : ℝ) : ℂ) := by
  calc
    _ = ∑ p ∈ S, (((p : ℝ)⁻¹ - 2 * characterMinusTerm χ p : ℝ) : ℂ) :=
      sum_congr rfl (fun p hp => realCharacterReciprocalIdentity χ hχ (hprime p hp) (hcop p hp))
    _ = _ := by push_cast; rw [sum_sub_distrib, mul_sum]

/-- Paper: def:half-character-case (Definition E.17), a bounded
character twist and the actual summable mismatch control the full
active-prime mass imbalance on every finite coprime prime window. -/
theorem realCharacterActiveImbalanceBound (P : Set ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic)
    (hs : Summable (characterMismatchTerm P χ))
    (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime) (hcop : ∀ p ∈ S, p.Coprime q) :
    |(∑ p ∈ S, (p : ℝ)⁻¹) - 2 * (∑ p ∈ S, primeSetReciprocalTerm P p)| ≤
      ‖∑ p ∈ S, star (χ (p : ZMod q)) / (p : ℂ)‖ +
        2 * (∑' p, characterMismatchTerm P χ p) := by
  have hdiff := characterMismatchFiniteMassBound P χ hs S
  rw [realCharacterPrimeWindowIdentity χ hχ S hprime hcop,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    _ = |((∑ p ∈ S, (p : ℝ)⁻¹) - 2 * (∑ p ∈ S, characterMinusTerm χ p)) -
        2 * ((∑ p ∈ S, primeSetReciprocalTerm P p) -
          (∑ p ∈ S, characterMinusTerm χ p))| := by congr 1; ring
    _ ≤ |(∑ p ∈ S, (p : ℝ)⁻¹) - 2 * (∑ p ∈ S, characterMinusTerm χ p)| +
        |2 * ((∑ p ∈ S, primeSetReciprocalTerm P p) -
          (∑ p ∈ S, characterMinusTerm χ p))| := abs_sub _ _
    _ = |(∑ p ∈ S, (p : ℝ)⁻¹) - 2 * (∑ p ∈ S, characterMinusTerm χ p)| +
        2 * |(∑ p ∈ S, primeSetReciprocalTerm P p) -
          (∑ p ∈ S, characterMinusTerm χ p)| := by rw [abs_mul]; norm_num
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiff (by norm_num))

end LambertDigits.Partial
