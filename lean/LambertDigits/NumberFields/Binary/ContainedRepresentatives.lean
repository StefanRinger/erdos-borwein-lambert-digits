import LambertDigits.NumberFields.Binary.ContainedPrimitiveBridge

/-! # A genuine finite family of contained-character representatives

Case IV. Each code that actually arises from a contained,
nonprincipal quadratic character is represented by one such character.
No assertion about a chosen detector field being quadratic is used.
-/
noncomputable section
open scoped Classical
namespace LambertDigits.NumberFields.Binary

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

/-- An actual nonprincipal quadratic twist with its actual field embedded in `L`. -/
structure ContainedTwist where
  modulus : ℕ+
  character : DirichletCharacter ℂ (modulus : ℕ)
  quadratic : character.IsQuadratic
  nonprincipal : character ≠ 1
  embedded : Nonempty (quadraticCharacterField (modulus : ℕ) character →ₐ[ℚ] L)

namespace ContainedTwist

/-- The actual primitive code of the contained twist. -/
def code (c : ContainedTwist L) : CharacterCode := primitiveCharacterCode c.character

theorem code_mem (c : ContainedTwist L) : c.code ∈ containedCharacterExceptions L :=
  primitiveCharacterCode_mem_containedCharacterExceptions L c.character c.quadratic c.embedded

end ContainedTwist

/-- Precisely those primitive codes with at least one actual contained representative. -/
def ContainedCode := {x : CharacterCode // ∃ c : ContainedTwist L, c.code = x}

namespace ContainedCode

/-- Every realized code belongs to the previously proved finite exceptional family. -/
def toExceptions (i : ContainedCode L) : ↑(containedCharacterExceptions L) :=
  ⟨i.val, by obtain ⟨c, hc⟩ := i.property; rw [← hc]; exact c.code_mem⟩

theorem toExceptions_injective : Function.Injective (toExceptions L) := by
  intro i j hij
  apply Subtype.ext
  exact congrArg (fun x : ↑(containedCharacterExceptions L) => x.val) hij

instance finite : Finite (ContainedCode L) :=
  Finite.of_injective (toExceptions L) (toExceptions_injective L)

instance fintype : Fintype (ContainedCode L) := Fintype.ofFinite _

/-- One genuine contained character is chosen for every realized code. -/
def representative (i : ContainedCode L) : ContainedTwist L := Classical.choose i.property

theorem representative_code (i : ContainedCode L) : (i.representative).code = i.val :=
  Classical.choose_spec i.property

/-- The realized code attached to the original character. -/
def ofTwist (c : ContainedTwist L) : ContainedCode L := ⟨c.code, c, rfl⟩

/-- The chosen representative and original twist agree at every sufficiently large prime. -/
theorem representative_prime_value (c : ContainedTwist L) {p : ℕ}
    (hp : p.Prime) (hcp : (c.modulus : ℕ) < p)
    (hrp : ((ofTwist L c).representative.modulus : ℕ) < p) :
    c.character (p : ZMod (c.modulus : ℕ)) =
      (ofTwist L c).representative.character
        (p : ZMod ((ofTwist L c).representative.modulus : ℕ)) := by
  apply same_primitive_code_prime_values _ _ _ hp hcp hrp
  exact (representative_code L (ofTwist L c)).symm

end ContainedCode
#print axioms ContainedCode.representative_prime_value
end LambertDigits.NumberFields.Binary
