import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Bandwise Bonferroni bounds in the arithmetic model

The statements are finite and elementary:
the exact alternating binomial sum, the error at even order, the
product bound and the Hooley sandwich. They are tools for the
arithmetic sieve, not a reading field core contract.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelBonferroni

/-- The Bonferroni sum used in the appendix, including h=0 and h=k. -/
def U (k A : ℕ) : ℝ :=
  ∑ h ∈ Finset.range (k + 1), (-1 : ℝ) ^ h * (A.choose h : ℝ)

def zeroIndicator (A : ℕ) : ℝ := if A = 0 then 1 else 0

@[simp] theorem U_null (k : ℕ) : U k 0 = 1 := by
  simp [U, Finset.sum_range_succ']

/-- The exact identity is available before any use of evenness. -/
theorem U_succ (k A : ℕ) : U k (A + 1) = (-1 : ℝ) ^ k * (A.choose k : ℝ) := by
  have h := Int.alternating_sum_range_choose_eq_choose (n := A) (m := k)
  unfold U
  exact_mod_cast h

theorem U_even (k A : ℕ) (hk : Even k) :
    U k A = zeroIndicator A +
      (if 1 ≤ A then ((A - 1).choose k : ℝ) else 0) := by
  cases A with
  | zero => simp [zeroIndicator]
  | succ A => simp [U_succ, hk.neg_one_pow, zeroIndicator]

/-- The literal product-of-indicators form of the paper identity. -/
theorem u_even_indicator (k A : ℕ) (hk : Even k) :
    U k A = (if A = 0 then (1 : ℝ) else 0) +
      (if 1 ≤ A then (1 : ℝ) else 0) * ((A - 1).choose k : ℝ) := by
  rw [U_even k A hk]
  unfold zeroIndicator
  split_ifs <;> ring

theorem U_error_bounds (k A : ℕ) (hk : Even k) :
    0 ≤ U k A - zeroIndicator A ∧
      U k A - zeroIndicator A ≤ (A.choose k : ℝ) := by
  rw [U_even k A hk]
  by_cases hA : 1 ≤ A
  · simp only [if_pos hA, add_sub_cancel_left]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.choose_le_choose k (Nat.sub_le A 1)⟩
  · simp only [if_neg hA, add_zero, sub_self]
    exact ⟨le_refl _, Nat.cast_nonneg _⟩

theorem U_nonneg (k A : ℕ) (hk : Even k) : 0 ≤ U k A := by
  have h := (U_error_bounds k A hk).1
  have hi : 0 ≤ zeroIndicator A := by unfold zeroIndicator; split_ifs <;> norm_num
  linarith

/-- A finite product bound without strict positivity assumptions.
    In particular, zero factors and the empty index set are included. -/
theorem prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x y : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (hxy : ∀ i ∈ s, x i ≤ y i) :
    (∏ i ∈ s, y i) - (∏ i ∈ s, x i) ≤
      ∑ i ∈ s, (y i - x i) * ∏ j ∈ s.erase i, y j := by
  revert hx hxy
  induction s using Finset.induction_on with
  | empty => intro hx hxy; simp
  | @insert a s ha ih =>
      intro hx hxy
      have hxs : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (mem_insert_of_mem hi)
      have hxys : ∀ i ∈ s, x i ≤ y i := fun i hi => hxy i (mem_insert_of_mem hi)
      have hxa := hx a (mem_insert_self a s)
      have hxya := hxy a (mem_insert_self a s)
      have hya : 0 ≤ y a := hxa.trans hxya
      have hb := mul_le_mul_of_nonneg_left (ih hxs hxys) hya
      have hc := mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ hxs hxys)
        (sub_nonneg.mpr hxya)
      have hsum :
          (∑ i ∈ insert a s, (y i - x i) * ∏ j ∈ (insert a s).erase i, y j) =
            (y a - x a) * (∏ j ∈ s, y j) +
              y a * ∑ i ∈ s, (y i - x i) * ∏ j ∈ s.erase i, y j := by
        rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hai : a ≠ i := fun h => ha (h ▸ hi)
        have hae : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
        rw [Finset.erase_insert_of_ne hai, Finset.prod_insert hae]
        ring
      rw [hsum, Finset.prod_insert ha, Finset.prod_insert ha]
      nlinarith

theorem prod_sub_prod_bounds {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x y : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (hxy : ∀ i ∈ s, x i ≤ y i) :
    0 ≤ (∏ i ∈ s, y i) - (∏ i ∈ s, x i) ∧
      (∏ i ∈ s, y i) - (∏ i ∈ s, x i) ≤
        ∑ i ∈ s, (y i - x i) * ∏ j ∈ s.erase i, y j :=
  ⟨sub_nonneg.mpr (Finset.prod_le_prod₀ hx hxy), prod_sub_prod_le s x y hx hxy⟩

/-- The finite sandwich stated as `sieve:hooley` in the appendix. -/
theorem hooley_sandwich {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (A k : ι → ℕ) (hk : ∀ i ∈ s, Even (k i)) :
    (∏ i ∈ s, U (k i) (A i)) -
        (∑ i ∈ s, (A i).choose (k i) * ∏ j ∈ s.erase i, U (k j) (A j)) ≤
      (∏ i ∈ s, zeroIndicator (A i)) ∧
      (∏ i ∈ s, zeroIndicator (A i)) ≤ (∏ i ∈ s, U (k i) (A i)) := by
  have hx : ∀ i ∈ s, 0 ≤ zeroIndicator (A i) := by
    intro i hi
    unfold zeroIndicator
    split_ifs <;> norm_num
  have hxy : ∀ i ∈ s, zeroIndicator (A i) ≤ U (k i) (A i) := by
    intro i hi
    exact sub_nonneg.mp (U_error_bounds (k i) (A i) (hk i hi)).1
  have hprod := prod_sub_prod_bounds s (fun i => zeroIndicator (A i))
    (fun i => U (k i) (A i)) hx hxy
  have herr :
      (∑ i ∈ s, (U (k i) (A i) - zeroIndicator (A i)) *
          ∏ j ∈ s.erase i, U (k j) (A j)) ≤
        ∑ i ∈ s, (A i).choose (k i) * ∏ j ∈ s.erase i, U (k j) (A j) := by
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_right (U_error_bounds (k i) (A i) (hk i hi)).2
    exact Finset.prod_nonneg (fun j hj =>
      U_nonneg (k j) (A j) (hk j (Finset.mem_of_mem_erase hj)))
  constructor <;> linarith [hprod.1, hprod.2]

theorem zero_indicator_prod {ι : Type*} (s : Finset ι) (A : ι → ℕ) :
    (∏ i ∈ s, zeroIndicator (A i)) =
      if ∀ i ∈ s, A i = 0 then (1 : ℝ) else 0 := by
  classical
  by_cases h : ∀ i ∈ s, A i = 0
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun i hi => by simp [zeroIndicator, h i hi])
  · rw [if_neg h]
    obtain ⟨i, hi, hAi⟩ : ∃ i, i ∈ s ∧ A i ≠ 0 := by simpa using h
    exact Finset.prod_eq_zero hi (by simp [zeroIndicator, hAi])

/-- Band order k_i=k₀+2i remains even without an additional side bound. -/
theorem band_order_even (k₀ i : ℕ) (hk₀ : Even k₀) : Even (k₀ + 2 * i) :=
  hk₀.add ⟨i, by omega⟩

#print axioms U_even
#print axioms U_error_bounds
#print axioms prod_sub_prod_bounds
#print axioms hooley_sandwich

end LambertDigits.Arithmetic.Model.ModelBonferroni
