import LambertDigits.NumberFields.Ideals.FrobeniusRoots

/-! # Homomorphisms fixed by the characteristic Frobenius

Correction  a residue homomorphism has all values fixed by Frobenius
exactly when it factors through the actual prime field. This statement
uses the entire ring of integers and does not select a primitive element.
-/

noncomputable section
open scoped Classical
universe u v

namespace LambertDigits.NumberFields.Ideals

variable (R : Type u) [CommRing R] (F : Type v) [Field F]
  {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Restriction to the prime field identifies homomorphisms fixed pointwise by Frobenius. -/
def primeFieldHomsEquiv :
    (R →ₐ[ℤ] ZMod p) ≃ {ψ : R →ₐ[ℤ] F // ∀ x : R, ψ x ^ p = ψ x} := by
  let j := primeFieldInclusion (p := p) F
  let Ψ : (R →ₐ[ℤ] ZMod p) → {ψ : R →ₐ[ℤ] F // ∀ x : R, ψ x ^ p = ψ x} :=
    fun φ => ⟨j.comp φ, by
      intro x
      change j (φ x) ^ p = j (φ x)
      rw [← map_pow, ZMod.pow_card]⟩
  apply Equiv.ofBijective Ψ
  constructor
  · intro φ χ h
    ext x
    apply j.injective
    exact congrArg (fun z : {ψ : R →ₐ[ℤ] F // ∀ x : R, ψ x ^ p = ψ x} => z.1 x) h
  · intro ψ
    have hmem : ∀ x : R, ψ.1 x ∈ j.range := by
      intro x
      have hh : ψ.1 x ∈ (ZMod.castHom (m := p) dvd_rfl F).fieldRange := by
        rw [ZMod.fieldRange_castHom_eq_bot]
        exact (Subfield.mem_bot_iff_pow_eq_self F p).mpr (ψ.2 x)
      exact hh
    let e := AlgEquiv.ofInjective j j.injective
    let ψ' := ψ.1.codRestrict j.range hmem
    let φ := e.symm.toAlgHom.comp ψ'
    refine ⟨φ, ?_⟩
    apply Subtype.ext
    ext x
    exact congrArg Subtype.val (e.apply_symm_apply (ψ' x))

@[simp] theorem primeFieldHomsEquiv_apply (φ : R →ₐ[ℤ] ZMod p) (x : R) :
    (primeFieldHomsEquiv R F φ).val x = primeFieldInclusion (p := p) F (φ x) := rfl

end LambertDigits.NumberFields.Ideals
