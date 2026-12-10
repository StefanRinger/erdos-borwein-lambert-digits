import LambertDigits.Partial.CharacterCaseDefinitions

/-! # Comparing two real character witnesses on their common modulus -/

noncomputable section
open scoped Classical
namespace LambertDigits.Partial

/-- Paper: def:half-character-case (Definition E.17), the actual
minus-prime reciprocal term of a real character. -/
def characterMinusTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (p : ℕ) : ℝ :=
  primeSetReciprocalTerm {p : ℕ | χ (p : ZMod q) = -1} p

/-- Paper: def:half-character-case (Definition E.17), the product
of two real characters on the same modulus is real. -/
theorem quadraticCharacterProduct {q : ℕ} (χ ψ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) : (χ * ψ).IsQuadratic := by
  apply MulChar.isQuadratic_iff_sq_eq_one.mpr
  rw [mul_pow, hχ.sq_eq_one, hψ.sq_eq_one, mul_one]

/-- Paper: def:half-character-case (Definition E.17), a minus prime
for the common induced product belongs to at least one of the two
actual active-set mismatches. No modulus-prime error is needed, because
the induced product is zero at all nonunits of the common modulus. -/
theorem inducedProductMinusMismatchBound (P : Set ℕ) {m n : ℕ}
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (hχ : χ.IsQuadratic) (p : ℕ) :
    characterMinusTerm
        (χ.changeLevel (Nat.dvd_mul_right m n) * ψ.changeLevel (Nat.dvd_mul_left n m)) p ≤
      characterMismatchTerm P χ p + characterMismatchTerm P ψ p := by
  unfold characterMinusTerm primeSetReciprocalTerm
  simp only [Set.mem_setOf_eq]
  by_cases hp : p.Prime ∧
      (χ.changeLevel (Nat.dvd_mul_right m n) *
        ψ.changeLevel (Nat.dvd_mul_left n m)) (p : ZMod (m * n)) = -1
  · rw [if_pos hp]
    have hprod := hp.2
    rw [MulChar.mul_apply] at hprod
    have hnonzero : χ.changeLevel (Nat.dvd_mul_right m n) (p : ZMod (m * n)) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hprod
      norm_num at hprod
    have hcop : Nat.Coprime p (m * n) :=
      (ZMod.isUnit_iff_coprime p (m * n)).mp (MulChar.apply_ne_zero_iff.mp hnonzero)
    have hcopZ : IsCoprime (p : ℤ) ((m * n : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hcop
    have hχeq : χ.changeLevel (Nat.dvd_mul_right m n) (p : ZMod (m * n)) =
        χ (p : ZMod m) := by
      simpa only [Int.cast_natCast] using
        χ.changeLevel_eq_cast_of_dvd' (Nat.dvd_mul_right m n) hcopZ
    have hψeq : ψ.changeLevel (Nat.dvd_mul_left n m) (p : ZMod (m * n)) =
        ψ (p : ZMod n) := by
      simpa only [Int.cast_natCast] using
        ψ.changeLevel_eq_cast_of_dvd' (Nat.dvd_mul_left n m) hcopZ
    rw [hχeq, hψeq] at hprod
    have hmismatch : characterMismatch P χ p ∨ characterMismatch P ψ p := by
      by_cases hP : p ∈ P
      · by_contra hn
        have hnχ : ¬ characterMismatch P χ p := fun h => hn (Or.inl h)
        have hnψ : ¬ characterMismatch P ψ p := fun h => hn (Or.inr h)
        have hminusχ : χ (p : ZMod m) = -1 := by
          by_contra hne
          exact hnχ (Or.inl ⟨hP, hne⟩)
        have hminusψ : ψ (p : ZMod n) = -1 := by
          by_contra hne
          exact hnψ (Or.inl ⟨hP, hne⟩)
        norm_num [hminusχ, hminusψ] at hprod
      · rcases hχ (p : ZMod m) with hzero | hone | hminus
        · rw [hzero, zero_mul] at hprod
          norm_num at hprod
        · have hminusψ : ψ (p : ZMod n) = -1 := by simpa only [hone, one_mul] using hprod
          exact Or.inr (Or.inr ⟨hP, hminusψ⟩)
        · exact Or.inl (Or.inr ⟨hP, hminus⟩)
    rcases hmismatch with hmχ | hmψ
    · rw [characterMismatchTerm, if_pos ⟨hp.1, hmχ⟩]
      exact le_add_of_nonneg_right (characterMismatchTermNonnegative P ψ p)
    · have hψterm : characterMismatchTerm P ψ p = (p : ℝ)⁻¹ := by
        unfold characterMismatchTerm
        exact if_pos ⟨hp.1, hmψ⟩
      rw [hψterm]
      exact le_add_of_nonneg_left (characterMismatchTermNonnegative P χ p)
  · rw [if_neg hp]
    exact add_nonneg (characterMismatchTermNonnegative P χ p)
      (characterMismatchTermNonnegative P ψ p)

/-- Paper: def:half-character-case (Definition E.17), two summable
symmetric differences force a summable minus set for their actual common
induced product. This is the finite-error input to uniqueness. -/
theorem inducedProductMinusSummable (P : Set ℕ) {m n : ℕ}
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (hχ : χ.IsQuadratic)
    (hsχ : Summable (characterMismatchTerm P χ))
    (hsψ : Summable (characterMismatchTerm P ψ)) :
    Summable (characterMinusTerm
      (χ.changeLevel (Nat.dvd_mul_right m n) * ψ.changeLevel (Nat.dvd_mul_left n m))) := by
  apply Summable.of_nonneg_of_le _ (inducedProductMinusMismatchBound P χ ψ hχ) (hsχ.add hsψ)
  intro p
  unfold characterMinusTerm primeSetReciprocalTerm
  split_ifs <;> positivity

end LambertDigits.Partial
