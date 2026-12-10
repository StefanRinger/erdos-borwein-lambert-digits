import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Galois.ResonanceEmptyLists
import LambertDigits.NumberFields.Binary.Law.ResonanceLowerBounds

/-! # The integer empty-cell height is exactly n−floor(E/r) -/

noncomputable section
open LambertDigits.NumberFields.Galois
open LambertDigits.Arithmetic.Model Finset
open scoped Classical

namespace LambertDigits.NumberFields.Binary.Law.EmptyLists

theorem ceil_add_div_of_landing {r z e j : ℕ} (hr : 0 < r)
    (hland : z + e = r * j) : coverIndex r z + e / r = j := by
  have hc := mul_cover_index_eq_remainder_shift hr (Nat.ModEq.refl z)
  have hρ := remainder_shift_lt hr z
  have hu := Nat.mod_lt e hr
  have he := Nat.mod_add_div e r
  have hbal : r * (coverIndex r z + e / r) + e % r = r * j + remainderShift r z := by
    nlinarith
  by_contra hh
  rcases lt_or_gt_of_ne hh with hlo | hhi
  · have hm := Nat.mul_le_mul_left r (Nat.succ_le_of_lt hlo)
    simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hm
    nlinarith
  · have hm := Nat.mul_le_mul_left r (Nat.succ_le_of_lt hhi)
    simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hm
    nlinarith [Nat.zero_le (e % r)]

theorem landing_exists_of_height {r e j h x₀ ell : ℕ} (hr : 0 < r)
    (hh : x₀ < h) (hhell : h ≤ ell) (he : j = h + e / r) :
    ∃ z : ℕ, r * x₀ < z ∧ z ≤ r * ell ∧ z + e = r * j ∧ coverIndex r z = h := by
  have hu := Nat.mod_lt e hr
  have hdiv := Nat.mod_add_div e r
  have hmul := congrArg (fun a : ℕ => r * a) he
  have hprod := Nat.mul_le_mul_left r (Nat.succ_le_of_lt hh)
  have het : e < r * j := by nlinarith
  let z := r * j - e
  have hz : z + e = r * j := Nat.sub_add_cancel het.le
  have hlo : r * x₀ < z := by nlinarith
  have hhi : z ≤ r * ell := by
    have hm := Nat.mul_le_mul_left r hhell
    nlinarith [Nat.zero_le (e % r)]
  refine ⟨z, hlo, hhi, hz, ?_⟩
  have hc := ceil_add_div_of_landing hr hz
  omega

end LambertDigits.NumberFields.Binary.Law.EmptyLists

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem height_of_physical_landing {r n₀ j z : ℕ} (hr : 0 < r)
    (hland : z + d.exponent (n₀ + j) = r * j) :
    d.height r (n₀ + j) = (n₀ + coverIndex r z : ℕ) := by
  have hh := EmptyLists.ceil_add_div_of_landing hr hland
  unfold height
  push_cast
  omega

theorem physical_landing_of_height {r n₀ j h x₀ ell : ℕ} (hr : 0 < r)
    (hh : x₀ < h) (hhell : h ≤ ell)
    (hheight : d.height r (n₀ + j) = (n₀ + h : ℕ)) :
    ∃ z : ℕ, r * x₀ < z ∧ z ≤ r * ell ∧
      z + d.exponent (n₀ + j) = r * j ∧ coverIndex r z = h := by
  apply EmptyLists.landing_exists_of_height hr hh hhell
  unfold height at hheight
  push_cast at hheight
  omega

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
