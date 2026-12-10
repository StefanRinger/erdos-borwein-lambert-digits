import LambertDigits.NumberFields.Binary.GaloisSignCharacter
import LambertDigits.NumberFields.Binary.GroupCharacters
import LambertDigits.NumberFields.Binary.FieldData

/-! # The actual arithmetic character in Case II

The group parity character is converted into a genuine quadratic field
and then into a nonprincipal Dirichlet character. Its prime values equal
the parity of the actual local exponent, beyond a fixed cutoff.
-/
noncomputable section
open Finset LambertDigits.NumberFields.Ideals LambertDigits.Applications.Classical
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace LambertDigits.NumberFields.Binary
variable (K : Type*) [Field K] [NumberField K]

/-- Case II: no character correspondence remains
as a hypothesis in the arithmetic parity law.
-/
theorem exists_caseII_character (h : HasBinaryValues K)
    (hII : (fieldBinaryAction K h).CaseII) :
    ∃ q : ℕ, 0 < q ∧ ∃ χ : DirichletCharacter ℂ q,
      χ.IsQuadratic ∧ χ ≠ 1 ∧ ∃ P : ℕ,
        (∀ p ∈ (fieldData K h).factors.S₀, p ≤ P) ∧
        ∀ p : ℕ, p.Prime → P < p →
          χ (p : ZMod q) = (-1 : ℂ) ^ (fieldData K h).e p 1 := by
  obtain ⟨⟨ψ, hψ⟩, σ, hσ⟩ := hII
  have hsign (τ : FieldGaloisGroup K) :
      (ψ.toHomUnits τ : ℂ) = 1 ∨ (ψ.toHomUnits τ : ℂ) = -1 := by
    rw [MonoidHom.coe_toHomUnits, hψ]
    rcases Nat.even_or_odd ((fieldBinaryAction K h).exponent τ) with he | ho
    · left; simp [BinaryActionData.paritySign, he.neg_one_pow]
    · right; simp [BinaryActionData.paritySign, ho.neg_one_pow]
  have hnon : ∃ τ : FieldGaloisGroup K, (ψ.toHomUnits τ : ℂ) ≠ 1 := by
    refine ⟨σ, ?_⟩
    rw [MonoidHom.coe_toHomUnits, hψ]
    exact_mod_cast hσ
  obtain ⟨q, hq, χ, hquad, hχ, P, hprime⟩ :=
    exists_dirichlet_of_galois_sign (FieldSplittingField K) ψ.toHomUnits hsign hnon
  let S := (fieldData K h).factors.S₀
  let P' := max P (S.sup id)
  refine ⟨q, hq, χ, hquad, hχ, P', ?_, ?_⟩
  · intro p hp
    exact (Finset.le_sup (f := id) hp).trans (le_max_right _ _)
  · intro p hp hlarge
    have hunram : p ∉ idealRamifiedPrimes K := by
      intro hmem
      have hm : p ∈ S := hmem
      have hle : p ≤ P' := (Finset.le_sup (f := id) hm).trans (le_max_right _ _)
      omega
    have he := hprime p hp ((le_max_left _ _).trans_lt hlarge) (fieldPrimeAbove K ⟨p, hp⟩)
    change χ (p : ZMod q) = ψ (fieldFrobenius K ⟨p, hp⟩) at he
    rw [hψ] at he
    change χ (p : ZMod q) = (-1 : ℂ) ^ localExponent K p 1
    simpa only [BinaryActionData.paritySign, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, field_exponent_eq_local K h ⟨p, hp⟩ hunram] using he

#print axioms exists_caseII_character
end LambertDigits.NumberFields.Binary
