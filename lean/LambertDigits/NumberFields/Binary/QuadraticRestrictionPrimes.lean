import LambertDigits.NumberFields.Binary.QuadraticRestriction

/-! # The restriction sign equals the original character at actual Frobenius -/
noncomputable section
open LambertDigits.NumberFields.Ideals LambertDigits.Applications.Classical Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace LambertDigits.NumberFields.Binary

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
  (hquad : χ.IsQuadratic) (hnon : χ ≠ 1)
variable [Algebra (quadraticCharacterField q χ) L]
  [IsScalarTower ℚ (quadraticCharacterField q χ) L]

/-- A fixed finite set contains all exceptions to the true restriction law. -/
def quadraticRestrictionExceptions : Finset ℕ :=
  quadraticCharacterExceptions q χ ∪ idealRamifiedPrimes (quadraticCharacterField q χ) ∪
    localFrobeniusExceptions (quadraticCharacterField q χ)

/-- The sign of restriction to the actual quadratic field is the original
Dirichlet character at every prime outside the displayed finite set. -/
theorem quadraticRestrictionSign_primeFrobenius {p : ℕ} (hp : p.Prime)
    (hgood : p ∉ quadraticRestrictionExceptions χ) (Q : IdealPrimesAbove L p) :
    quadraticRestrictionSign (quadraticCharacterField q χ) L
      (quadraticCharacterField_degree q χ hquad hnon) (primeFrobenius L hp Q) =
        χ (p : ZMod q) := by
  have hg : p ∉ quadraticCharacterExceptions q χ :=
    fun h => hgood (mem_union_left _ (mem_union_left _ h))
  have hu : p ∉ idealRamifiedPrimes (quadraticCharacterField q χ) :=
    fun h => hgood (mem_union_left _ (mem_union_right _ h))
  have hl : p ∉ localFrobeniusExceptions (quadraticCharacterField q χ) :=
    fun h => hgood (mem_union_right _ h)
  have hpq : ¬ p ∣ q := by
    intro hd
    exact hg (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne q⟩))
  have hχ0 : χ (p : ZMod q) ≠ 0 := by
    apply MulChar.apply_ne_zero_iff.mpr
    rw [ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd]
    exact hpq
  have hiff := (quadraticRestrictionSign_eq_one_iff
    (quadraticCharacterField q χ) L (quadraticCharacterField_degree q χ hquad hnon)
      (primeFrobenius L hp Q)).trans
    ((primeFrobenius_fixes_iff_split (quadraticCharacterField q χ) L hp hu hl Q).trans
      (quadraticCharacter_split_iff q χ hp hg))
  rcases quadraticRestrictionSign_values (quadraticCharacterField q χ) L
      (quadraticCharacterField_degree q χ hquad hnon) (primeFrobenius L hp Q) with hs | hs
  · exact hs.trans (hiff.mp hs).symm
  · have hn : χ (p : ZMod q) ≠ 1 := by
      intro he
      have hh := hiff.mpr he
      rw [hs] at hh
      norm_num at hh
    exact hs.trans (((hquad (p : ZMod q)).resolve_left hχ0).resolve_left hn).symm

end LambertDigits.NumberFields.Binary
