import LambertDigits.NumberFields.Ideals.RootReduction
import LambertDigits.NumberFields.Ideals.Embeddings
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! # Integral roots and the field root action

all roots of a monic integral polynomial belong to
the ring of integers. The resulting equivalence commutes with the actual
Galois action and transports the local Frobenius count to field embeddings.
-/

noncomputable section
open Polynomial NumberField
open scoped NumberField Classical

namespace LambertDigits.NumberFields.Ideals

variable (L : Type*) [Field L] [NumberField L]

/-- The monic-polynomial root bijection from the ring of integers to the field. -/
def integralRootsEquiv (f : ℤ[X]) (hf : f.Monic) :
    f.rootSet (𝓞 L) ≃ f.rootSet L := by
  let φ := IsScalarTower.toAlgHom ℤ (𝓞 L) L
  apply Equiv.ofBijective (mapRoot f hf φ)
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply RingOfIntegers.ext
    exact congrArg (fun z : f.rootSet L => (z : L)) hxy
  · intro y
    let z : 𝓞 L := ⟨y, ⟨f, hf, hf.mem_rootSet.mp y.2⟩⟩
    have hz : z ∈ f.rootSet (𝓞 L) := by
      apply hf.mem_rootSet.mpr
      apply (IsFractionRing.injective (𝓞 L) L)
      change φ (aeval z f) = φ 0
      rw [map_zero, ← aeval_algHom_apply φ]
      exact hf.mem_rootSet.mp y.2
    exact ⟨⟨z, hz⟩, Subtype.ext rfl⟩

@[simp] theorem integralRootsEquiv_apply (f : ℤ[X]) (hf : f.Monic)
    (x : f.rootSet (𝓞 L)) : (integralRootsEquiv L f hf x : L) = (x : 𝓞 L) := rfl

theorem integralRootsEquiv_smul (f : ℤ[X]) (hf : f.Monic)
    (σ : L ≃ₐ[ℚ] L) (x : f.rootSet (𝓞 L)) :
    integralRootsEquiv L f hf (σ • x) = σ • integralRootsEquiv L f hf x := by
  apply Subtype.ext
  rfl

def fixedIntegralRootsEquiv (f : ℤ[X]) (hf : f.Monic) (σ : L ≃ₐ[ℚ] L) :
    {x : f.rootSet (𝓞 L) // σ • x = x} ≃ {x : f.rootSet L // σ • x = x} :=
  (integralRootsEquiv L f hf).subtypeEquiv fun x => by
    rw [← integralRootsEquiv_smul]
    exact (integralRootsEquiv L f hf).injective.eq_iff.symm

theorem splits_in_ringOfIntegers (f : ℤ[X]) (hf : f.Monic)
    (hsplit : (f.map (algebraMap ℤ L)).Splits) :
    (f.map (algebraMap ℤ (𝓞 L))).Splits := by
  apply Polynomial.Splits.of_splits_map_of_injective
    (IsFractionRing.injective (𝓞 L) L)
  · simpa only [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ (𝓞 L) L] using hsplit
  · intro x hx
    have hxroot : x ∈ f.rootSet L := by
      rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset]
      simpa only [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ (𝓞 L) L] using hx
    exact ⟨⟨x, ⟨f, hf, hf.mem_rootSet.mp hxroot⟩⟩, rfl⟩

end LambertDigits.NumberFields.Ideals
