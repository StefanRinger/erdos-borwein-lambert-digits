import LambertDigits.NumberFields.Examples.NumberFieldStabilizer

/-! # Binary linear values of an actual number-field root action -/
noncomputable section
open LambertDigits.NumberFields.Ideals
open scoped Classical
namespace LambertDigits.NumberFields.Examples

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- Flatten the nonzero-vector subtype in the exact fixed-point event. -/
def linearFixedFlattenEquiv (σ : V ≃ₗ[ZMod 2] V) :
    {v : {v : V // v ≠ 0} // σ v.val = v.val} ≃
      {v : V // v ≠ 0 ∧ σ v = v} where
  toFun v := ⟨v.val.val, v.val.property, v.property⟩
  invFun v := ⟨⟨v.val, v.property.1⟩, v.property.2⟩
  left_inv v := rfl
  right_inv v := rfl

variable (K : Type*) [Field K] [NumberField K]
variable (e : FieldRoots K ≃ {v : V // v ≠ 0})
variable (ρ : FieldGaloisGroup K →* (V ≃ₗ[ZMod 2] V))
variable (he : ∀ (σ : FieldGaloisGroup K) (x : FieldRoots K),
  (e (σ • x)).val = ρ σ (e x).val)
include he

/-- The actual fixed-root set is the exact nonzero fixed-vector set. -/
def rootLinearFixedEquiv (σ : FieldGaloisGroup K) :
    {x : FieldRoots K // σ • x = x} ≃ {v : V // v ≠ 0 ∧ ρ σ v = v} :=
  (e.subtypeEquiv (p := fun x => σ • x = x)
    (q := fun v => ρ σ v.val = v.val) (fun x => by
    constructor
    · intro h
      exact (he σ x).symm.trans (congrArg (fun y : FieldRoots K => (e y).val) h)
    · intro h
      exact e.injective (Subtype.ext ((he σ x).trans h)))).trans
    (linearFixedFlattenEquiv (ρ σ))

/-- `rem:field-examples`: the literal field value equals the binary kernel-dimension formula.
-/
theorem numberField_linear_value (σ : FieldGaloisGroup K) :
    1 + rootFixedCount (fieldPolynomial K) σ =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker ((ρ σ).toLinearMap - LinearMap.id)) := by
  unfold rootFixedCount
  rw [Nat.card_congr (rootLinearFixedEquiv K e ρ he σ), Nat.card_eq_fintype_card]
  simpa only [Nat.add_comm] using binary_linear_value (ρ σ)

/-- The complete field value set is exactly the image of the kernel-dimension expression. -/
theorem numberField_linear_fullValueSet :
    fullValueSet K = Finset.univ.image (fun σ : FieldGaloisGroup K =>
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker ((ρ σ).toLinearMap - LinearMap.id))) := by
  unfold fullValueSet fullRootValues
  apply Finset.image_congr
  intro σ _
  exact numberField_linear_value K e ρ he σ

end LambertDigits.NumberFields.Examples
