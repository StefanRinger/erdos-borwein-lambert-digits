import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.Separable

/-! # Reduction of distinct roots

a split polynomial with separable reduction has an
actual bijection between its roots before and after reduction. The
reduction homomorphism need not be injective on the ambient ring.
-/

noncomputable section
open Polynomial
open scoped Classical

namespace LambertDigits.NumberFields.Ideals

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [IsDomain S] [IsDomain T] [Algebra R S] [Algebra R T]

/-- Restriction of an algebra homomorphism to a monic polynomial's roots. -/
def mapRoot (f : R[X]) (hf : f.Monic) (φ : S →ₐ[R] T) :
    f.rootSet S → f.rootSet T := fun x =>
  ⟨φ x, hf.mem_rootSet.mpr <| by
    rw [aeval_algHom_apply, hf.mem_rootSet.mp x.2, map_zero]⟩

@[simp] theorem mapRoot_apply (f : R[X]) (hf : f.Monic) (φ : S →ₐ[R] T)
    (x : f.rootSet S) : (mapRoot f hf φ x : T) = φ x := rfl

theorem mapRoot_surjective (f : R[X]) (hf : f.Monic) (φ : S →ₐ[R] T)
    (hsplit : (f.map (algebraMap R S)).Splits) :
    Function.Surjective (mapRoot f hf φ) := by
  intro y
  have hy : (y : T) ∈ φ '' f.rootSet S := by
    rw [hsplit.image_rootSet_of_map_ne_zero φ (hf.map _).ne_zero]
    exact y.2
  obtain ⟨x, hx, hxy⟩ := hy
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

theorem mapRoot_injective_of_separable (f : R[X]) (hf : f.Monic)
    (φ : S →ₐ[R] T) (hsplit : (f.map (algebraMap R S)).Splits)
    (hsep : (f.map (algebraMap R T)).Separable) :
    Function.Injective (mapRoot f hf φ) := by
  have hcomp : φ.toRingHom.comp (algebraMap R S) = algebraMap R T := by
    ext r
    exact φ.commutes r
  have hm := hsplit.roots_map_of_ne_zero (φ := φ.toRingHom)
    (by simpa only [Polynomial.map_map, hcomp] using (hf.map (algebraMap R T)).ne_zero)
  rw [Polynomial.map_map, hcomp] at hm
  have hnodup := Polynomial.nodup_roots hsep
  rw [hm] at hnodup
  intro x y hxy
  apply Subtype.ext
  apply Multiset.inj_on_of_nodup_map hnodup x.1
    (by simpa only [Polynomial.rootSet, Finset.mem_coe, Multiset.mem_toFinset] using x.2)
    y.1 (by simpa only [Polynomial.rootSet, Finset.mem_coe, Multiset.mem_toFinset] using y.2)
  exact congrArg Subtype.val hxy

/-- the root reduction bijection outside the
inseparable-reduction exceptional set.
-/
def rootsReductionEquiv (f : R[X]) (hf : f.Monic) (φ : S →ₐ[R] T)
    (hsplit : (f.map (algebraMap R S)).Splits)
    (hsep : (f.map (algebraMap R T)).Separable) : f.rootSet S ≃ f.rootSet T :=
  Equiv.ofBijective (mapRoot f hf φ)
    ⟨mapRoot_injective_of_separable f hf φ hsplit hsep,
      mapRoot_surjective f hf φ hsplit⟩

@[simp] theorem rootsReductionEquiv_apply (f : R[X]) (hf : f.Monic)
    (φ : S →ₐ[R] T) (hsplit : (f.map (algebraMap R S)).Splits)
    (hsep : (f.map (algebraMap R T)).Separable) (x : f.rootSet S) :
    (rootsReductionEquiv f hf φ hsplit hsep x : T) = φ x := rfl

end LambertDigits.NumberFields.Ideals
