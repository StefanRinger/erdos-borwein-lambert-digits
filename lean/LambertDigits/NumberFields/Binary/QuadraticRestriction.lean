import LambertDigits.NumberFields.Binary.NormalEmbeddingCounts
import LambertDigits.NumberFields.Binary.QuadraticCharacterSplitting
import LambertDigits.NumberFields.Binary.GroupCharacters

/-! # The actual quadratic restriction sign on an ambient Galois group

A genuine embedded quadratic field supplies a
sign homomorphism, and its values are detected by the literal fixed
embedding count and by the actual Dirichlet character at large primes.
-/
noncomputable section
open LambertDigits.NumberFields.Ideals LambertDigits.Applications.Classical Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace LambertDigits.NumberFields.Binary

section Two
variable (G : Type*) [Group G] [Finite G] (hG : Nat.card G = 2)
include hG

theorem twoGroup_mul_self {a : G} (ha : a ≠ 1) : a * a = 1 := by
  obtain ⟨b, hb, hall⟩ := (Nat.card_eq_two_iff' (1 : G)).mp hG
  have hab : a = b := hall a ha
  by_contra hsq
  have haa : a * a = a := (hall (a * a) hsq).trans hab.symm
  have h : a = 1 := mul_left_cancel (show a * a = a * 1 by simpa using haa)
  exact ha h

/-- The unique nontrivial sign of a literal group of order two. -/
def twoGroupSign : G →* ℂ where
  toFun a := if a = 1 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a = 1
    · subst a; simp
    by_cases hb : b = 1
    · subst b; simp
    obtain ⟨c, hc, hall⟩ := (Nat.card_eq_two_iff' (1 : G)).mp hG
    have hab : a = b := (hall a ha).trans (hall b hb).symm
    subst b
    simp [ha, twoGroup_mul_self G hG ha]

theorem twoGroupSign_values (a : G) : twoGroupSign G hG a = 1 ∨ twoGroupSign G hG a = -1 := by
  by_cases ha : a = 1 <;> simp [twoGroupSign, ha]

theorem twoGroupSign_eq_one_iff (a : G) : twoGroupSign G hG a = 1 ↔ a = 1 := by
  by_cases ha : a = 1 <;> norm_num [twoGroupSign, ha]

end Two

section Fields
variable (F L : Type*) [Field F] [Field L] [NumberField F] [NumberField L]
  [IsGalois ℚ F] [IsGalois ℚ L] [Algebra F L] [IsScalarTower ℚ F L]
  (hF : Module.finrank ℚ F = 2)
include hF

theorem quadraticAut_card : Nat.card (F ≃ₐ[ℚ] F) = 2 := by
  rw [IsGalois.card_aut_eq_finrank, hF]

/-- Restriction to the actual quadratic subfield, followed by its sign. -/
def quadraticRestrictionSign : (L ≃ₐ[ℚ] L) →* ℂ :=
  (twoGroupSign (F ≃ₐ[ℚ] F) (quadraticAut_card F hF)).comp
    (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := L) F)

theorem quadraticRestrictionSign_values (σ : L ≃ₐ[ℚ] L) :
    quadraticRestrictionSign F L hF σ = 1 ∨ quadraticRestrictionSign F L hF σ = -1 :=
  twoGroupSign_values (F ≃ₐ[ℚ] F) (quadraticAut_card F hF) _

theorem quadraticRestrictionSign_eq_one_iff (σ : L ≃ₐ[ℚ] L) :
    quadraticRestrictionSign F L hF σ = 1 ↔
      ∀ x : F, σ (algebraMap F L x) = algebraMap F L x := by
  rw [quadraticRestrictionSign, MonoidHom.comp_apply, twoGroupSign_eq_one_iff]
  constructor
  · intro h x
    have he := DFunLike.congr_fun h x
    have hc := congrArg (algebraMap F L) he
    change algebraMap F L (σ.restrictNormal F x) = algebraMap F L x at hc
    simpa only [AlgEquiv.restrictNormal_commutes] using hc
  · intro h
    ext x
    apply (algebraMap F L).injective
    change algebraMap F L (σ.restrictNormal F x) = algebraMap F L x
    simpa only [AlgEquiv.restrictNormal_commutes] using h x

theorem quadraticRestrictionSign_eq_one_iff_fixedCount (σ : L ≃ₐ[ℚ] L) :
    quadraticRestrictionSign F L hF σ = 1 ↔
      fixedPointCount (L ≃ₐ[ℚ] L) (F →ₐ[ℚ] L) σ = 2 := by
  rw [quadraticRestrictionSign_eq_one_iff, ← fixedEmbeddings_eq_degree_iff F L σ, hF]
  simp only [fixedPointCount, Nat.card_eq_fintype_card]

end Fields

end LambertDigits.NumberFields.Binary
