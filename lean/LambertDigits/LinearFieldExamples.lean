import LambertDigits.NumberFields.Examples.LinearRootValues

/-! # The binary linear and stabilizer examples from
-/
noncomputable section
open scoped Classical
namespace LambertDigits

/-- `rem:field-examples` (9.10), the value of a linear automorphism
on the nonzero vectors over `F_2` is `2 ^ dim ker(sigma - 1)`.
-/
theorem binary_linear_fixed_point_value
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (σ : V ≃ₗ[ZMod 2] V) :
    Fintype.card {v : V // v ≠ 0 ∧ σ v = v} + 1 =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker (σ.toLinearMap - LinearMap.id)) :=
  LambertDigits.NumberFields.Examples.binary_linear_value σ

/-- `rem:field-examples` (9.10): in the actual faithful transitive
Galois action, the stabilizer field is non-Galois exactly when the point
stabilizer is nontrivial. Regular actions are consequently Galois examples.
-/
theorem orbit_field_nonGalois_iff_nontrivial_stabilizer
    {F E X : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E]
    [MulAction (E ≃ₐ[F] E) X] [FaithfulSMul (E ≃ₐ[F] E) X]
    [MulAction.IsPretransitive (E ≃ₐ[F] E) X] (x : X) :
    ¬ IsGalois F (LambertDigits.NumberFields.Ideals.orbitField (F := F) (E := E) x) ↔
      MulAction.stabilizer (E ≃ₐ[F] E) x ≠ ⊥ :=
  LambertDigits.NumberFields.Examples.orbitField_not_isGalois_iff_stabilizer_ne_bot x

/-- `rem:field-examples` (9.10), for a given number field whose
actual Galois root action is linear over `F_2`, each literal field value is
`2 ^ dim ker(sigma - 1)`. The equivariant coordinates express precisely the
printed linear-action hypothesis.
-/
theorem number_field_binary_linear_values
    (K : Type*) [Field K] [NumberField K]
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (e : LambertDigits.NumberFields.Ideals.FieldRoots K ≃ {v : V // v ≠ 0})
    (ρ : LambertDigits.NumberFields.Ideals.FieldGaloisGroup K →* (V ≃ₗ[ZMod 2] V))
    (he : ∀ (σ : LambertDigits.NumberFields.Ideals.FieldGaloisGroup K) (x : LambertDigits.NumberFields.Ideals.FieldRoots K),
      (e (σ • x)).val = ρ σ (e x).val) :
    ∀ σ : LambertDigits.NumberFields.Ideals.FieldGaloisGroup K,
      1 + LambertDigits.NumberFields.Ideals.rootFixedCount (LambertDigits.NumberFields.Ideals.fieldPolynomial K) σ =
        2 ^ Module.finrank (ZMod 2) (LinearMap.ker ((ρ σ).toLinearMap - LinearMap.id)) :=
  LambertDigits.NumberFields.Examples.numberField_linear_value K e ρ he

/-- `rem:field-examples` (9.10): the given number field is non-Galois
exactly when a point stabilizer in its actual Galois root action is nontrivial.
-/
theorem number_field_nonGalois_iff_nontrivial_stabilizer
    (K : Type*) [Field K] [NumberField K] (x : LambertDigits.NumberFields.Ideals.FieldRoots K) :
    ¬ IsGalois ℚ K ↔ MulAction.stabilizer (LambertDigits.NumberFields.Ideals.FieldGaloisGroup K) x ≠ ⊥ :=
  LambertDigits.NumberFields.Examples.numberField_not_isGalois_iff_stabilizer_ne_bot K x

/-- `rem:field-examples` (9.10): the regular root actions are exactly
the Galois cases, for the actual number field. Transitivity is already known.
-/
theorem number_field_Galois_iff_regular_root_action
    (K : Type*) [Field K] [NumberField K] :
    IsGalois ℚ K ↔ IsCancelSMul (LambertDigits.NumberFields.Ideals.FieldGaloisGroup K)
      (LambertDigits.NumberFields.Ideals.FieldRoots K) :=
  LambertDigits.NumberFields.Examples.numberField_isGalois_iff_regular K

end LambertDigits
