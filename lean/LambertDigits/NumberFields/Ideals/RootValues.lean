import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Data.Set.Card

/-! # The root-action value set of a number field

The definitions use the actual Galois group of a splitting field acting on
the roots of a generating minimal polynomial.  The active value set omits
the value one, which comes from a derangement and does not define an active
prime class.
-/

noncomputable section
open scoped Classical
open Polynomial

namespace LambertDigits.NumberFields.Ideals

/-- the number of roots fixed by a splitting-field
automorphism.
-/
def rootFixedCount (f : ℚ[X]) (σ : f.Gal) : ℕ :=
  Nat.card {x : f.rootSet f.SplittingField // σ • x = x}

/-- all values `1 + #X^σ`, including the inactive
value one when the root action has a derangement.
-/
def fullRootValues (f : ℚ[X]) : Finset ℕ :=
  Finset.univ.image (fun σ : f.Gal => 1 + rootFixedCount f σ)

/-- exactly the active values, with at least one
fixed root.
-/
def activeRootValues (f : ℚ[X]) : Finset ℕ :=
  (fullRootValues f).filter (fun v => 2 ≤ v)

theorem mem_fullRootValues {f : ℚ[X]} {v : ℕ} :
    v ∈ fullRootValues f ↔ ∃ σ : f.Gal, 1 + rootFixedCount f σ = v := by
  simp [fullRootValues]

theorem mem_activeRootValues {f : ℚ[X]} {v : ℕ} :
    v ∈ activeRootValues f ↔
      ∃ σ : f.Gal, 0 < rootFixedCount f σ ∧ 1 + rootFixedCount f σ = v := by
  rw [activeRootValues, Finset.mem_filter, mem_fullRootValues]
  constructor
  · rintro ⟨⟨σ, rfl⟩, h⟩
    exact ⟨σ, by omega, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨⟨σ, rfl⟩, by omega⟩

theorem activeRootValues_eq_erase_one (f : ℚ[X]) :
    activeRootValues f = (fullRootValues f).erase 1 := by
  ext v
  simp only [activeRootValues, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hv, hv2⟩
    exact ⟨by omega, hv⟩
  · rintro ⟨hv1, hv⟩
    obtain ⟨σ, rfl⟩ := mem_fullRootValues.mp hv
    exact ⟨mem_fullRootValues.mpr ⟨σ, rfl⟩, by omega⟩

theorem two_le_of_mem_activeRootValues {f : ℚ[X]} {v : ℕ}
    (hv : v ∈ activeRootValues f) : 2 ≤ v :=
  (Finset.mem_filter.mp hv).2

theorem one_not_mem_activeRootValues (f : ℚ[X]) : 1 ∉ activeRootValues f := by
  intro h
  have := two_le_of_mem_activeRootValues h
  omega

theorem rootFixedCount_one (f : ℚ[X]) :
    rootFixedCount f 1 = Nat.card (f.rootSet f.SplittingField) := by
  simp [rootFixedCount]

theorem rootFixedCount_le (f : ℚ[X]) (σ : f.Gal) :
    rootFixedCount f σ ≤ Nat.card (f.rootSet f.SplittingField) := by
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- A fixed power basis supplies a generating polynomial. No arithmetic
prime classification enters this choice. -/
def fieldPowerBasis (K : Type*) [Field K] [NumberField K] : PowerBasis ℚ K :=
  Field.powerBasisOfFiniteOfSeparable ℚ K

/-- a minimal polynomial of a primitive element.
-/
def fieldPolynomial (K : Type*) [Field K] [NumberField K] : ℚ[X] :=
  minpoly ℚ (fieldPowerBasis K).gen

abbrev FieldSplittingField (K : Type*) [Field K] [NumberField K] :=
  (fieldPolynomial K).SplittingField

abbrev FieldGaloisGroup (K : Type*) [Field K] [NumberField K] :=
  (fieldPolynomial K).Gal

abbrev FieldRoots (K : Type*) [Field K] [NumberField K] :=
  (fieldPolynomial K).rootSet (FieldSplittingField K)

/-- the complete splitting-field value set.
-/
def fullValueSet (K : Type*) [Field K] [NumberField K] : Finset ℕ :=
  fullRootValues (fieldPolynomial K)

/-- the paper's `V_K`, consisting of active values.
-/
def valueSet (K : Type*) [Field K] [NumberField K] : Finset ℕ :=
  activeRootValues (fieldPolynomial K)

theorem fieldPolynomial_natDegree (K : Type*) [Field K] [NumberField K] :
    (fieldPolynomial K).natDegree = Module.finrank ℚ K := by
  exact (fieldPowerBasis K).natDegree_minpoly.trans (fieldPowerBasis K).finrank.symm

theorem fieldRoots_card (K : Type*) [Field K] [NumberField K] :
    Nat.card (FieldRoots K) = Module.finrank ℚ K := by
  rw [Nat.card_eq_fintype_card]
  exact (Polynomial.card_rootSet_eq_natDegree
    (Algebra.IsSeparable.isSeparable ℚ (fieldPowerBasis K).gen)
    (Polynomial.SplittingField.splits (fieldPolynomial K))).trans
      (fieldPolynomial_natDegree K)

theorem degree_add_one_mem_valueSet (K : Type*) [Field K] [NumberField K] :
    1 + Module.finrank ℚ K ∈ valueSet K := by
  apply mem_activeRootValues.mpr
  refine ⟨1, ?_, ?_⟩
  · rw [rootFixedCount_one, fieldRoots_card]
    exact Module.finrank_pos
  · rw [rootFixedCount_one, fieldRoots_card]

theorem valueSet_nonempty (K : Type*) [Field K] [NumberField K] :
    (valueSet K).Nonempty := ⟨_, degree_add_one_mem_valueSet K⟩

theorem valueSet_bounds (K : Type*) [Field K] [NumberField K]
    {v : ℕ} (hv : v ∈ valueSet K) :
    2 ≤ v ∧ v ≤ 1 + Module.finrank ℚ K := by
  refine ⟨two_le_of_mem_activeRootValues hv, ?_⟩
  obtain ⟨σ, _, rfl⟩ := mem_activeRootValues.mp hv
  have h := rootFixedCount_le (fieldPolynomial K) σ
  rw [fieldRoots_card] at h
  omega

theorem valueSet_eq_fullValueSet_erase_one (K : Type*) [Field K] [NumberField K] :
    valueSet K = (fullValueSet K).erase 1 := activeRootValues_eq_erase_one _

end LambertDigits.NumberFields.Ideals
