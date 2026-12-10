import LambertDigits.Arithmetic.Model.ModelImportData

/-! # Nonnegative shifts as integer shifts

In the paper, Lemma is stated for finite subsets of ℤ. The
single-color case used here has nonnegative shifts. The injective
embedding preserves coordinates, their number, all real pairwise
distance bounds and the actual prime counts. This module contains
no model existence assumption.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelImport

/-- The canonical injective embedding of the shifts used into ℤ. -/
def natToInt : ℕ ↪ ℤ where
  toFun n := (n : ℤ)
  inj' := by
    intro a b h
    change (a : ℤ) = (b : ℤ) at h
    exact Int.natCast_inj.mp h

@[simp] theorem nat_to_int_apply (n : ℕ) : natToInt n = (n : ℤ) := rfl

def fullOffsets (T : Finset ℕ) : Finset ℤ := T.map natToInt

@[simp] theorem card_full_offsets (T : Finset ℕ) : (fullOffsets T).card = T.card :=
  card_map _

theorem mem_full_offsets_iff (T : Finset ℕ) (z : ℤ) :
    z ∈ fullOffsets T ↔ ∃ t ∈ T, (t : ℤ) = z :=
  mem_map

@[simp] theorem nat_cast_mem_full_offsets_iff (T : Finset ℕ) (t : ℕ) :
    (t : ℤ) ∈ fullOffsets T ↔ t ∈ T := by
  simp only [mem_full_offsets_iff, Int.natCast_inj, exists_eq_right]

theorem full_offsets_nonneg (T : Finset ℕ) {z : ℤ} (hz : z ∈ fullOffsets T) :
    0 ≤ z := by
  obtain ⟨t, ht, rfl⟩ := (mem_full_offsets_iff T z).mp hz
  exact Int.natCast_nonneg t

/-- The actual coordinate types are equivalent, including empty T. -/
def offsetEquiv (T : Finset ℕ) : Offset T ≃ ↥(fullOffsets T) :=
  Finset.equivMap natToInt T

@[simp] theorem offsetEquiv_val (T : Finset ℕ) (t : Offset T) :
    (offsetEquiv T t).val = (t.val : ℤ) := rfl

/-- The strict real diameter contract is unchanged after transport. -/
theorem diameter_lt_iff (T : Finset ℕ) (R : ℝ) :
    (∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < R) ↔
      ∀ t ∈ fullOffsets T, ∀ u ∈ fullOffsets T, |(t : ℝ) - u| < R := by
  constructor
  · intro h t ht u hu
    obtain ⟨t0, ht0, hcastt⟩ := (mem_full_offsets_iff T t).mp ht
    obtain ⟨u0, hu0, hcastu⟩ := (mem_full_offsets_iff T u).mp hu
    rw [← hcastt, ← hcastu]
    simpa only [Int.cast_natCast] using h t0 ht0 u0 hu0
  · intro h t ht u hu
    simpa only [Int.cast_natCast] using
      h (t : ℤ) ((nat_cast_mem_full_offsets_iff T t).mpr ht)
        (u : ℤ) ((nat_cast_mem_full_offsets_iff T u).mpr hu)

/-- Nonstrict diameter bounds are also preserved exactly. -/
theorem diameter_le_iff (T : Finset ℕ) (R : ℝ) :
    (∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| ≤ R) ↔
      ∀ t ∈ fullOffsets T, ∀ u ∈ fullOffsets T, |(t : ℝ) - u| ≤ R := by
  constructor
  · intro h t ht u hu
    obtain ⟨t0, ht0, hcastt⟩ := (mem_full_offsets_iff T t).mp ht
    obtain ⟨u0, hu0, hcastu⟩ := (mem_full_offsets_iff T u).mp hu
    rw [← hcastt, ← hcastu]
    simpa only [Int.cast_natCast] using h t0 ht0 u0 hu0
  · intro h t ht u hu
    simpa only [Int.cast_natCast] using
      h (t : ℤ) ((nat_cast_mem_full_offsets_iff T t).mpr ht)
        (u : ℤ) ((nat_cast_mem_full_offsets_iff T u).mpr hu)

/-- The prime divisibility condition is the same over ℕ and ℤ. -/
theorem nat_dvd_add_iff_int_dvd_add (p n t : ℕ) :
    p ∣ n + t ↔ (p : ℤ) ∣ (n : ℤ) + (t : ℤ) := by
  rw [← Int.natCast_add, Int.natCast_dvd_natCast]

/-- The integer count still uses natural primes. -/
def fullCount (T : Finset ℤ) (P : Finset ℕ) (n : ℕ) : ↥T → ℕ :=
  fun t => (P.filter fun p : ℕ => (p : ℤ) ∣ (n : ℤ) + t.val).card

theorem full_count_offset_equiv_eq (T P : Finset ℕ) (n : ℕ) (t : Offset T) :
    fullCount (fullOffsets T) P n (offsetEquiv T t) = count T P n t := by
  unfold fullCount count
  rw [offsetEquiv_val]
  congr 1
  apply filter_congr
  intro p hp
  exact (nat_dvd_add_iff_int_dvd_add p n t.val).symm

/-- Transporting a complete natural coordinate vector to ℤ. -/
def fullField (T : Finset ℕ) (v : Offset T → ℕ) : ↥(fullOffsets T) → ℕ :=
  fun t => v ((offsetEquiv T).symm t)

@[simp] theorem full_field_offset_equiv (T : Finset ℕ) (v : Offset T → ℕ)
    (t : Offset T) : fullField T v (offsetEquiv T t) = v t := by
  simp only [fullField, Equiv.symm_apply_apply]

/-- The whole actual count vector is the transported natural vector. -/
theorem full_count_eq_full_field (T P : Finset ℕ) (n : ℕ) :
    fullCount (fullOffsets T) P n = fullField T (count T P n) := by
  funext t
  simpa only [Equiv.apply_symm_apply, fullField] using
    full_count_offset_equiv_eq T P n ((offsetEquiv T).symm t)

/-- An independent Poisson product is invariant under the coordinate equivalence. -/
theorem poisson_product_transport (T : Finset ℕ) (mu : ℝ)
    (z : ↥(fullOffsets T) → ℕ) :
    (∏ t : ↥(fullOffsets T), PaperParameter.poissonMass mu (z t)) =
      ∏ t : Offset T, PaperParameter.poissonMass mu (z (offsetEquiv T t)) := by
  exact ((offsetEquiv T).prod_comp
    (fun t => PaperParameter.poissonMass mu (z t))).symm

theorem poisson_product_full_field (T : Finset ℕ) (mu : ℝ) (v : Offset T → ℕ) :
    (∏ t : ↥(fullOffsets T), PaperParameter.poissonMass mu (fullField T v t)) =
      ∏ t : Offset T, PaperParameter.poissonMass mu (v t) := by
  rw [poisson_product_transport]
  simp only [full_field_offset_equiv]

#print axioms diameter_lt_iff
#print axioms nat_dvd_add_iff_int_dvd_add
#print axioms full_count_eq_full_field
#print axioms poisson_product_full_field

end LambertDigits.Arithmetic.Model.ModelImport
