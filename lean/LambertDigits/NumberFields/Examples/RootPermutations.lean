import LambertDigits.NumberFields.Examples.PermutationCounts
import LambertDigits.NumberFields.Ideals.RootValues
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Basic.Real.Basic

/-! # Finite permutation coordinates for the actual field root action

`rem:field-examples`, relabelling roots preserves
the literal fixed-point counts and the proportions of the actual group.
-/

noncomputable section
open Finset LambertDigits.NumberFields.Ideals
open scoped Classical NumberField

namespace LambertDigits.NumberFields.Examples
variable (K : Type*) [Field K] [NumberField K]

/-- A degree certificate numbers the actual primitive-polynomial roots. -/
def fieldRootNumbering {n : ℕ} (hdegree : Module.finrank ℚ K = n) :
    FieldRoots K ≃ Fin n :=
  Fintype.equivFinOfCardEq (by
    simpa only [Nat.card_eq_fintype_card] using (fieldRoots_card K).trans hdegree)

/-- The actual Galois action transported along a finite numbering. -/
def rootPermutation {n : ℕ} (e : FieldRoots K ≃ Fin n) :
    FieldGaloisGroup K →* Equiv.Perm (Fin n) :=
  e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom (FieldGaloisGroup K) (FieldRoots K))

@[simp] theorem rootPermutation_apply {n : ℕ} (e : FieldRoots K ≃ Fin n)
    (σ : FieldGaloisGroup K) (i : Fin n) :
    rootPermutation K e σ i = e (σ • e.symm i) := rfl

/-- Root generation makes the actual finite permutation representation faithful. -/
theorem rootPermutation_injective {n : ℕ} (e : FieldRoots K ≃ Fin n) :
    Function.Injective (rootPermutation K e) := by
  intro σ τ h
  apply Polynomial.Gal.ext
  intro x hx
  have hh := congrArg (fun p : Equiv.Perm (Fin n) => p (e ⟨x, hx⟩)) h
  simp only [rootPermutation_apply, Equiv.symm_apply_apply] at hh
  exact congrArg Subtype.val (e.injective hh)

/-- The relabelled finite fixed-point count is exactly the original one. -/
theorem rootFixedCount_eq_permutationFixedCount {n : ℕ}
    (e : FieldRoots K ≃ Fin n) (σ : FieldGaloisGroup K) :
    rootFixedCount (fieldPolynomial K) σ = permutationFixedCount (rootPermutation K e σ) := by
  unfold rootFixedCount
  have hc := Nat.card_congr (e.subtypeEquiv
    (p := fun x => σ • x = x)
    (q := fun i => rootPermutation K e σ i = i) (fun x => by
    simp only [rootPermutation_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]))
  apply hc.trans
  simp only [permutationFixedCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The group order divides the factorial of the actual field degree. -/
theorem fieldGalois_card_dvd_factorial {n : ℕ} (hdegree : Module.finrank ℚ K = n) :
    Nat.card (FieldGaloisGroup K) ∣ n.factorial := by
  have h := Subgroup.card_dvd_of_injective (rootPermutation K (fieldRootNumbering K hdegree))
    (rootPermutation_injective K _)
  simpa only [Nat.card_perm, Nat.card_fin] using h

/-- Full cardinality upgrades the faithful action to the complete symmetric group. -/
theorem rootPermutation_bijective_of_card {n : ℕ} (e : FieldRoots K ≃ Fin n)
    (hcard : Nat.card (FieldGaloisGroup K) = n.factorial) :
    Function.Bijective (rootPermutation K e) := by
  apply (rootPermutation_injective K e).bijective_of_nat_card_le
  simpa only [Nat.card_perm, Nat.card_fin, hcard] using (Nat.le_refl n.factorial)

/-- A full symmetric root action has exactly its computed permutation values. -/
theorem fullValueSet_eq_permutationValues {n : ℕ} (e : FieldRoots K ≃ Fin n)
    (hsurj : Function.Surjective (rootPermutation K e)) :
    fullValueSet K = permutationValues n := by
  ext v
  rw [fullValueSet, mem_fullRootValues]
  simp only [permutationValues, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨rootPermutation K e σ, by rwa [← rootFixedCount_eq_permutationFixedCount K e σ]⟩
  · rintro ⟨τ, hτ⟩
    obtain ⟨σ, rfl⟩ := hsurj τ
    exact ⟨σ, by rwa [rootFixedCount_eq_permutationFixedCount K e σ]⟩

/-- Each fixed-point class is preserved, including its exact cardinality. -/
theorem field_fixedClass_card_eq {n : ℕ} (e : FieldRoots K ≃ Fin n)
    (hbij : Function.Bijective (rootPermutation K e)) (k : ℕ) :
    Nat.card {σ : FieldGaloisGroup K // rootFixedCount (fieldPolynomial K) σ = k} =
      (univ.filter (fun τ : Equiv.Perm (Fin n) => permutationFixedCount τ = k)).card := by
  let eG := Equiv.ofBijective (rootPermutation K e) hbij
  have hc := Nat.card_congr (eG.subtypeEquiv
    (p := fun σ => rootFixedCount (fieldPolynomial K) σ = k)
    (q := fun τ => permutationFixedCount τ = k) (fun σ => by
    change rootFixedCount (fieldPolynomial K) σ = k ↔
      permutationFixedCount (rootPermutation K e σ) = k
    rw [rootFixedCount_eq_permutationFixedCount K e σ]))
  exact hc.trans (by simp [Nat.card_eq_fintype_card, Fintype.card_subtype])

/-- The actual proportion of automorphisms having the stated field value. -/
def fieldValueProportion (v : ℕ) : ℝ :=
  (Nat.card {σ : FieldGaloisGroup K // 1 + rootFixedCount (fieldPolynomial K) σ = v} : ℝ) /
    Nat.card (FieldGaloisGroup K)

#print axioms rootPermutation_apply
#print axioms rootPermutation_injective
#print axioms rootFixedCount_eq_permutationFixedCount
#print axioms fieldGalois_card_dvd_factorial
#print axioms rootPermutation_bijective_of_card
#print axioms fullValueSet_eq_permutationValues
#print axioms field_fixedClass_card_eq

end LambertDigits.NumberFields.Examples
