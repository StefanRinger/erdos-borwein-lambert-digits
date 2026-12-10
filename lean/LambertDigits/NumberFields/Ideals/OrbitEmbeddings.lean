import LambertDigits.NumberFields.Ideals.OrbitFields
import LambertDigits.NumberFields.Ideals.Embeddings
import LambertDigits.NumberFields.Ideals.MomentsGroup

/-! # Fixed embeddings on the actual orbit fields

Every permutation orbit is identified equivariantly with the embeddings
of its stabilizer fixed field. Fixed-point counts therefore decompose
into the actual field embedding counts, including the empty-tuple orbit.
-/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
attribute [local instance 1100] IntermediateField.algebra'
namespace LambertDigits.NumberFields.Ideals

variable {G X : Type*} [Group G] [MulAction G X]

/-- The orbit-stabilizer equivalence respects left multiplication. -/
theorem orbitQuotientEquiv_smul (x : X) (σ : G) (y : MulAction.orbit G x) :
    MulAction.orbitEquivQuotientStabilizer G x (σ • y) =
      σ • MulAction.orbitEquivQuotientStabilizer G x y := by
  let e := MulAction.orbitEquivQuotientStabilizer G x
  have hs (q : G ⧸ MulAction.stabilizer G x) :
      e.symm (σ • q) = σ • e.symm q := by
    induction q using Quotient.inductionOn with
    | h τ =>
      apply Subtype.ext
      exact mul_smul σ τ x
  apply e.symm.injective
  change e.symm (e (σ • y)) = e.symm (σ • e y)
  rw [e.symm_apply_apply, hs, e.symm_apply_apply]

variable {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [Normal ℚ L]

/-- the actual orbit-to-field equivalence is
equivariant under postcomposition on field embeddings.
-/
theorem orbitFieldEquiv_smul {Y : Type*} [MulAction (L ≃ₐ[ℚ] L) Y]
    (x : Y) (σ : L ≃ₐ[ℚ] L) (y : MulAction.orbit (L ≃ₐ[ℚ] L) x) :
    orbitFieldEquiv (F := ℚ) (E := L) x (σ • y) =
      σ • orbitFieldEquiv (F := ℚ) (E := L) x y := by
  change quotientFixedEquiv _ (MulAction.orbitEquivQuotientStabilizer _ x (σ • y)) =
    σ.toAlgHom.comp (quotientFixedEquiv _ (MulAction.orbitEquivQuotientStabilizer _ x y))
  rw [orbitQuotientEquiv_smul]
  exact quotientFixedEquiv_smul _ σ _

/-- fixed points on an orbit are exactly the
fixed embeddings of its actual stabilizer field.
-/
def fixedOrbitFieldEquiv {Y : Type*} [MulAction (L ≃ₐ[ℚ] L) Y]
    (x : Y) (σ : L ≃ₐ[ℚ] L) :
    MulAction.fixedBy (MulAction.orbit (L ≃ₐ[ℚ] L) x) σ ≃
      MulAction.fixedBy (orbitField (F := ℚ) (E := L) x →ₐ[ℚ] L) σ :=
  (orbitFieldEquiv (F := ℚ) (E := L) x).subtypeEquiv
    (p := fun y => σ • y = y) (q := fun φ => σ • φ = φ) fun y => by
    rw [← orbitFieldEquiv_smul]
    exact (orbitFieldEquiv (F := ℚ) (E := L) x).injective.eq_iff.symm

/-- The subtype of a dependent sum splits fiberwise when its predicate
depends on the actual fiber element. -/
def subtypeSigmaFiberEquiv {I : Type*} {Z : I → Type*} (P : ∀ i, Z i → Prop) :
    {z : Sigma Z // P z.1 z.2} ≃ Σ i, {z : Z i // P i z} where
  toFun z := ⟨z.val.1, ⟨z.val.2, z.property⟩⟩
  invFun z := ⟨⟨z.1, z.2.val⟩, z.2.property⟩

/-- Fixed points split into the disjoint union of fixed points in each
actual orbit, without an orbit representative hypothesis. -/
def fixedByOrbitDecomposition (σ : G) :
    MulAction.fixedBy X σ ≃
      Σ o : MulAction.orbitRel.Quotient G X, MulAction.fixedBy o.orbit σ :=
  ((MulAction.selfEquivSigmaOrbits' G X).subtypeEquiv
    (p := fun x => σ • x = x)
    (q := fun z => σ • z.2 = z.2) (fun x => by
      constructor
      · intro hx
        exact Subtype.ext hx
      · intro hx
        exact congrArg Subtype.val hx)).trans
    (subtypeSigmaFiberEquiv (fun _ x => σ • x = x))

/-- Fixed points in a quotient-indexed orbit agree with fixed points
in the orbit of its canonical representative. -/
def fixedOrbitOutEquiv (σ : G) (o : MulAction.orbitRel.Quotient G X) :
    MulAction.fixedBy o.orbit σ ≃ MulAction.fixedBy (MulAction.orbit G o.out) σ := by
  have h := MulAction.orbitRel.Quotient.orbit_eq_orbit_out o Quotient.out_eq'
  exact (Set.equivOfEq h).subtypeEquiv
    (p := fun x => σ • x = x) (q := fun x => σ • x = x) fun x => by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    rfl

/-- fixed points in any finite Galois set split
into actual fixed embeddings of the corresponding orbit fields.
-/
def fixedByOrbitFieldsEquiv {Y : Type*} [MulAction (L ≃ₐ[ℚ] L) Y]
    (σ : L ≃ₐ[ℚ] L) :
    MulAction.fixedBy Y σ ≃
      Σ o : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) Y,
        MulAction.fixedBy (orbitField (F := ℚ) (E := L) o.out →ₐ[ℚ] L) σ :=
  (fixedByOrbitDecomposition σ).trans (Equiv.sigmaCongrRight fun o =>
    (fixedOrbitOutEquiv σ o).trans (fixedOrbitFieldEquiv o.out σ))

#print axioms fixedByOrbitFieldsEquiv
end LambertDigits.NumberFields.Ideals
