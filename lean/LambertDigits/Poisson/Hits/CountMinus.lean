import LambertDigits.Poisson.Hits.Window
import LambertDigits.Poisson.Hits.WindowCharacteristic
import LambertDigits.Arithmetic.Model.MinusCollisionTransfer
import LambertDigits.Arithmetic.Model.MinusOutsideSources

/-! # Connecting the full inner minus lists to all sources

The source set at the endpoint is exactly `LambertDigits.Digits.Laws.sourcesMinus`.
External sources are paid for through an altered cell set; the norm
is taken for each window before averaging.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

set_option backward.isDefEq.respectTransparency false

@[simp] theorem h_minus_eq_digits (n : ℕ) :
    LambertDigits.Arithmetic.Model.hMinus n = LambertDigits.Digits.Laws.hMinus n := rfl

/-- Outside the explicitly named external event, all positive sources
belong to the inner reading interval. -/
theorem inner_minus_sources_eq {m L x : ℕ}
    (h : ¬ LambertDigits.Arithmetic.Model.minusOutsideHits m L x) :
    ((Ioc m (m + L)).filter fun q => LambertDigits.Arithmetic.Model.hMinus q = m + x) =
      LambertDigits.Digits.Laws.sourcesMinus (m + x) := by
  ext q
  simp only [mem_filter, mem_Ioc, LambertDigits.Digits.Laws.mem_sourcesMinus]
  constructor
  · rintro ⟨⟨hq, _⟩, he⟩
    exact ⟨by omega, he⟩
  · rintro ⟨hq, he⟩
    have hi : q ∈ Ioc m (m + L) := by
      by_contra hn
      exact h ⟨q, hq, hn, he⟩
    exact ⟨mem_Ioc.mp hi, he⟩

/-- The full count at every encoded cell, independently of the initial class. -/
def fullMinusCount (Y η : ℝ) (n : ℕ) (a : Fin (J Y η)) : ℕ :=
  let c := ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val
  (LambertDigits.Digits.Laws.sourcesMinus (coverIndex c.1 n + c.2)).card

def minusOutsideCells (Y η : ℝ) (n : ℕ) : Finset (Fin (J Y η)) :=
  univ.filter fun a =>
    let c := ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val
    minusOutsideHits (coverIndex c.1 n) (LPrime Y) c.2

theorem full_minus_count_eq_outside (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (a : Fin (J Y η))
    (ha : a ∉ minusOutsideCells Y η n) :
    ReadField.hits (MinusArray.fullArithList Y η s n) a =
      fullMinusCount Y η n a := by
  rw [MinusArray.full_arith_list_hits_eq]
  apply congrArg Finset.card
  apply inner_minus_sources_eq
  simpa only [minusOutsideCells, mem_filter, mem_univ, true_and] using ha

theorem full_minus_count_window (Y η : ℝ) (R : ℕ) (n : ℕ)
    (d : {d // d ∈ words Y η}) (x : {x // x ∈ Ioc (x0 Y) (ell Y - R)})
    (j : Fin R) :
    fullMinusCount Y η n (windowFromPair (words Y η) (x0 Y) (ell Y) R d x j) =
      LambertDigits.Digits.Laws.hitMinus (j.val + 1) (coverIndex d.val n + x.val) := by
  simp only [fullMinusCount, windowFromPair, encodedWindow,
    Equiv.symm_apply_apply, windowCell, LambertDigits.Digits.Laws.hitMinus, Nat.add_assoc]

theorem full_minus_test_window (Y η : ℝ) {R : ℕ} (theta : Fin R → ℝ) (n : ℕ)
    (d : {d // d ∈ words Y η}) (x : {x // x ∈ Ioc (x0 Y) (ell Y - R)}) :
    windowVectorTest theta (fun j => fullMinusCount Y η n
      (windowFromPair (words Y η) (x0 Y) (ell Y) R d x j)) =
      LambertDigits.Digits.Laws.testMinus R theta (coverIndex d.val n + x.val) := by
  simp only [full_minus_count_window, window_vector_test_hit_minus]

/-- The entire test discrepancy costs only the external cells, with
window overlap factor R and no factor from the word count. -/
theorem full_minus_window_error_le (Y η : ℝ) (R : ℕ) (hR : 0 < R)
    (s : Fin (Q Y)) (n : ℕ) (theta : Fin R → ℝ) :
    (∑ w ∈ windowFamily (words Y η) (x0 Y) (ell Y) R,
      ‖windowVectorTest theta (fun j =>
          ReadField.hits (MinusArray.fullArithList Y η s n) (w j)) -
        windowVectorTest theta (fun j => fullMinusCount Y η n (w j))‖) /
        (windowFamily (words Y η) (x0 Y) (ell Y) R).card ≤
      2 * R * (minusOutsideCells Y η n).card /
        (windowFamily (words Y η) (x0 Y) (ell Y) R).card := by
  simpa only [mul_one] using
    window_test_deviation_mean_le
      (windowFamily (words Y η) (x0 Y) (ell Y) R)
      (minusOutsideCells Y η n) R
      (fun a _ => window_family_overlap _ _ _ _ hR a)
      (ReadField.hits (MinusArray.fullArithList Y η s n))
      (fullMinusCount Y η n) (windowVectorTest theta) 1 (by norm_num)
      (fun v => (norm_window_vector_test theta v).le)
      (fun a ha => full_minus_count_eq_outside Y η s n a ha)

/-- The exact sum of external events over the original encoded cells. -/
theorem card_minus_outside_cells (Y η : ℝ) (n : ℕ) :
    ((minusOutsideCells Y η n).card : ℝ) =
      ∑ d ∈ words Y η, ∑ x ∈ Ioc (x0 Y) (ell Y),
        if minusOutsideHits (coverIndex d n) (LPrime Y) x then (1 : ℝ) else 0 := by
  simp only [minusOutsideCells, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  have he := sum_cells_encoding (words Y η) (x0 Y) (ell Y)
    (fun c => if minusOutsideHits (coverIndex c.1 n) (LPrime Y) c.2 then (1 : ℝ) else 0)
  simpa only [cells, sum_product, J, M] using he

#print axioms inner_minus_sources_eq
#print axioms full_minus_test_window
#print axioms full_minus_window_error_le
#print axioms card_minus_outside_cells

end LambertDigits.Poisson.Hits
