import LambertDigits.NumberFields.Binary.QuadraticFieldNonprincipal
import LambertDigits.NumberFields.Binary.QuadraticCharacterField
import LambertDigits.NumberFields.Binary.CompositumSplitting

/-! # A genuine Dirichlet character for every quadratic Galois sign

The index-two kernel supplies an actual quadratic intermediate field.
Its arithmetic quadratic character has exactly the prescribed values
on the common Frobenius, outside a fixed finite set.
-/
noncomputable section
open Filter Finset LambertDigits.NumberFields.Ideals LambertDigits.Applications.Classical
open scoped Classical Topology NumberField
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance 1100] IntermediateField.algebra'
namespace LambertDigits.NumberFields.Binary

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

/-- Every nontrivial sign character of the actual Galois group is realized
by an actual nonprincipal quadratic Dirichlet character at large primes. -/
theorem exists_dirichlet_of_galois_sign
    (ψ : (L ≃ₐ[ℚ] L) →* ℂˣ)
    (hsign : ∀ σ, (ψ σ : ℂ) = 1 ∨ (ψ σ : ℂ) = -1)
    (hnon : ∃ σ, (ψ σ : ℂ) ≠ 1) :
    ∃ q : ℕ, 0 < q ∧ ∃ χ : DirichletCharacter ℂ q,
      χ.IsQuadratic ∧ χ ≠ 1 ∧ ∃ P : ℕ,
        ∀ p : ℕ, ∀ hp : p.Prime, P < p → ∀ Q : IdealPrimesAbove L p,
          χ (p : ZMod q) = (ψ (primeFrobenius L hp Q) : ℂ) := by
  let F : IntermediateField ℚ L := IntermediateField.fixedField ψ.ker
  have hdeg : Module.finrank ℚ F = 2 := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index]
    change (IntermediateField.fixedField ψ.ker).fixingSubgroup.index = 2
    rw [IntermediateField.fixingSubgroup_fixedField]
    exact signCharacter_kernel_index ψ hsign hnon
  obtain ⟨q, hq, χ, hquad, hχ, B, hsplit⟩ :=
    exists_nonprincipal_quadratic_field_character F hdeg
  let P := max (max ⌈B⌉₊ q) ((normalSplitExceptions F).sup id)
  refine ⟨q, hq, χ, hquad, hχ, P, ?_⟩
  intro p hp hpP Q
  have hB : B < (p : ℝ) := (Nat.le_ceil B).trans_lt (by
    exact_mod_cast (le_max_left ⌈B⌉₊ q).trans (le_max_left _ _) |>.trans_lt hpP)
  have hqp : q < p := (le_max_right ⌈B⌉₊ q).trans (le_max_left _ _) |>.trans_lt hpP
  have hgood : p ∉ normalSplitExceptions F := by
    intro h
    have hb : p ≤ P := (Finset.le_sup (f := id) h).trans (le_max_right _ _)
    omega
  have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr
    (fun hd => (not_le_of_gt hqp) (Nat.le_of_dvd hq hd))
  have hχ0 : χ (p : ZMod q) ≠ 0 := MulChar.apply_ne_zero_iff.mpr
    ((ZMod.isUnit_iff_coprime _ _).mpr hcop)
  have hχsign : χ (p : ZMod q) = 1 ∨ χ (p : ZMod q) = -1 :=
    (hquad (p : ZMod q)).resolve_left hχ0
  have hiff : (ψ (primeFrobenius L hp Q) : ℂ) = 1 ↔ χ (p : ZMod q) = 1 := by
    rw [← hsplit p hp hB, ← primeFrobenius_mem_fixing_iff F hp hgood Q]
    change _ ↔ primeFrobenius L hp Q ∈ (IntermediateField.fixedField ψ.ker).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_fixedField, MonoidHom.mem_ker, Units.ext_iff]
    rfl
  rcases hsign (primeFrobenius L hp Q) with hs | hs
  · exact (hiff.mp hs).trans hs.symm
  · have hn : (ψ (primeFrobenius L hp Q) : ℂ) ≠ 1 := by rw [hs]; norm_num
    exact (hχsign.resolve_left (fun h => hn (hiff.mpr h))).trans hs.symm

#print axioms exists_dirichlet_of_galois_sign
end LambertDigits.NumberFields.Binary
