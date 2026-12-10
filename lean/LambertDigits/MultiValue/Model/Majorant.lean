import LambertDigits.MultiValue.Model.Class
import Mathlib.Data.Finset.Lattice.Fold

/-! # A positive one-value majorant

Replace the first active local factors by the
largest listed value and replace each exceptional factor by its absolute
value. The resulting one-value datum has the same growth witnesses and
the same total active prime set. Its coefficients dominate the absolute
values of the original coefficients, at every index.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.MultiValue.Model.MultiValueData

variable {r : ℕ} {a : Fin r → ℕ} (d : MultiValueData a)

/-- the largest of the finitely many active values.
-/
def upperValue (_d : MultiValueData a) : ℕ := Finset.univ.sup a

/-- every listed value is bounded by the largest one.
-/
theorem value_le_upperValue (b : Fin r) : a b ≤ d.upperValue :=
  Finset.le_sup (Finset.mem_univ b)

/-- the positive number of classes supplies a value
at least two for the one-value majorant.
-/
theorem two_le_upperValue : 2 ≤ d.upperValue :=
  (d.two_le_value ⟨0, d.rank_pos⟩).trans (d.value_le_upperValue ⟨0, d.rank_pos⟩)

/-- the same local growth base bounds the majorant.
-/
theorem upperValue_le_K : (d.upperValue : ℝ) ≤ d.K := by
  have h : d.upperValue ≤ ⌊d.K⌋₊ :=
    Finset.sup_le (fun b _ => Nat.le_floor (d.value_le_K b))
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by linarith [d.two_le_K]))

/-- ordinary local factors of the one-value majorant.
-/
def majorantG (p v : ℕ) : ℕ :=
  if v = 1 ∧ p ∈ d.P₀ then d.upperValue else d.G p v

/-- ordinary local factors are increased pointwise.
-/
theorem G_le_majorantG (p v : ℕ) : d.G p v ≤ d.majorantG p v := by
  by_cases h : v = 1 ∧ p ∈ d.P₀
  · obtain ⟨rfl, b, hb⟩ := h
    simpa [majorantG, show p ∈ d.P₀ from ⟨b, hb⟩, d.G_one_active b p hb]
      using d.value_le_upperValue b
  · simp [majorantG, h]

/-- a positive one-value majorant with the original
active primes and growth base. No arithmetic distribution is changed.
-/
def majorantModel : LambertDigits.Normality.Divergence.MStarDataDiv d.upperValue where
  two_le_a := d.two_le_upperValue
  S₀ := d.S₀
  S₀_prime := d.S₀_prime
  P₀ := d.P₀
  P₀_prime := d.P₀_prime
  P₀_disjoint := d.P₀_disjoint
  G := d.majorantG
  H := fun p v => |d.H p v|
  G_zero := by
    intro p hp hS
    simpa [majorantG] using d.G_zero p hp hS
  G_one_active := by
    intro p hp
    simp [majorantG, hp]
  G_one_inactive := by
    intro p hp hS hP
    simpa [majorantG, hP] using d.G_one_inactive p hp hS hP
  H_zero := by
    intro p hp
    exact abs_ne_zero.mpr (d.H_zero p hp)
  K := d.K
  two_le_K := d.two_le_K
  C := d.C
  one_le_C := d.one_le_C
  G_growth := by
    intro p hp hS v
    by_cases h : v = 1 ∧ p ∈ d.P₀
    · obtain ⟨rfl, hP⟩ := h
      simpa [majorantG, hP] using d.upperValue_le_K
    · simpa [majorantG, h] using d.G_growth p hp hS v
  H_growth := by
    intro p hp v
    simpa only [Int.cast_abs, abs_abs] using d.H_growth p hp v
  κ₀ := 1
  κ₀_pos := zero_lt_one
  active_divergence := d.active_divergence

/-- the majorant coefficients are nonnegative,
including the unused coefficient at zero.
-/
theorem majorantModel_coeff_nonneg (n : ℕ) : 0 ≤ d.majorantModel.coeff n := by
  change 0 ≤ (∏ p ∈ d.S₀, |d.H p (n.factorization p)|) *
    ∏ p ∈ n.factorization.support \ d.S₀,
      (d.majorantG p (n.factorization p) : ℤ)
  exact mul_nonneg (prod_nonneg (fun _ _ => abs_nonneg _))
    (prod_nonneg (fun _ _ => Int.natCast_nonneg _))

/-- pointwise domination of the actual signed
coefficient product by a positive one-value coefficient product.
-/
theorem abs_coeff_le_majorant_coeff (n : ℕ) :
    |d.coeff n| ≤ d.majorantModel.coeff n := by
  change |(∏ p ∈ d.S₀, d.H p (n.factorization p)) *
      ∏ p ∈ n.factorization.support \ d.S₀,
        (d.G p (n.factorization p) : ℤ)| ≤
    (∏ p ∈ d.S₀, |d.H p (n.factorization p)|) *
      ∏ p ∈ n.factorization.support \ d.S₀,
        (d.majorantG p (n.factorization p) : ℤ)
  rw [abs_mul, Finset.abs_prod,
    abs_of_nonneg (prod_nonneg (fun _ _ => Int.natCast_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun _ _ => abs_nonneg _))
  apply prod_le_prod₀ (fun _ _ => Int.natCast_nonneg _)
  intro p _
  exact_mod_cast d.G_le_majorantG p (n.factorization p)

/-- the real absolute coefficients have the same
literal pointwise majorant.
-/
theorem abs_coeff_cast_le_majorant_coeff (n : ℕ) :
    |(d.coeff n : ℝ)| ≤ (d.majorantModel.coeff n : ℝ) := by
  exact_mod_cast d.abs_coeff_le_majorant_coeff n

end LambertDigits.MultiValue.Model.MultiValueData
