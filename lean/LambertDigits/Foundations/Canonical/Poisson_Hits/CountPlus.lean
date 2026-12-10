import LambertDigits.Poisson.Hits.Window
import LambertDigits.Foundations.Canonical.Poisson_Hits.HitsPlus
import LambertDigits.Arithmetic.Model.CollisionTransfer
import LambertDigits.Arithmetic.Model.OutsideSources

/-!
# Relating the full inner plus lists to all sources

The source set in the conclusion is exactly `sourcesPlus`.
Exterior sources are paid for by a changed cell set; the norm is taken
for each window before averaging.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

set_option backward.isDefEq.respectTransparency false

/-- Outside the explicitly named external event, all positive sources
belong to the inner reading interval. -/
theorem inner_plus_sources_eq {m L x : ℕ}
    (h : ¬ LambertDigits.Arithmetic.Model.outsideHits m L x) :
    ((Ioc m (m + L)).filter fun q => LambertDigits.Arithmetic.Model.hPlus q = m + x) =
      sourcesPlus (m + x) := by
  ext q
  simp only [mem_filter, mem_Ioc, mem_sourcesPlus]
  constructor
  · rintro ⟨⟨hq, _⟩, he⟩
    exact ⟨by omega, he⟩
  · rintro ⟨hq, he⟩
    have hi : q ∈ Ioc m (m + L) := by
      by_contra hn
      exact h ⟨q, hq, hn, he⟩
    exact ⟨mem_Ioc.mp hi, he⟩

/-- The full count at every encoded cell, independently of the initial class. -/
def fullPlusCount (Y η : ℝ) (n : ℕ) (a : Fin (J Y η)) : ℕ :=
  let c := ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val
  (sourcesPlus (coverIndex c.1 n + c.2)).card

def plusOutsideCells (Y η : ℝ) (n : ℕ) : Finset (Fin (J Y η)) :=
  univ.filter fun a =>
    let c := ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val
    outsideHits (coverIndex c.1 n) (LPrime Y) c.2

theorem full_plus_count_eq_outside (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (a : Fin (J Y η))
    (ha : a ∉ plusOutsideCells Y η n) :
    ReadField.hits (PaperArray.fullArithList Y η s n) a =
      fullPlusCount Y η n a := by
  rw [PaperArray.full_arith_list_hits_eq]
  apply congrArg Finset.card
  apply inner_plus_sources_eq
  simpa only [plusOutsideCells, mem_filter, mem_univ, true_and] using ha

theorem full_plus_count_window (Y η : ℝ) (R : ℕ) (n : ℕ)
    (d : {d // d ∈ words Y η}) (x : {x // x ∈ Ioc (x0 Y) (ell Y - R)})
    (j : Fin R) :
    fullPlusCount Y η n (windowFromPair (words Y η) (x0 Y) (ell Y) R d x j) =
      hitPlus (j.val + 1) (coverIndex d.val n + x.val) := by
  simp only [fullPlusCount, windowFromPair, encodedWindow,
    Equiv.symm_apply_apply, windowCell, hitPlus, card_sourcesPlus, Nat.add_assoc]

theorem full_plus_test_window (Y η : ℝ) {R : ℕ} (theta : Fin R → ℝ) (n : ℕ)
    (d : {d // d ∈ words Y η}) (x : {x // x ∈ Ioc (x0 Y) (ell Y - R)}) :
    windowVectorTest theta (fun j => fullPlusCount Y η n
      (windowFromPair (words Y η) (x0 Y) (ell Y) R d x j)) =
      testPlus R theta (coverIndex d.val n + x.val) := by
  simp only [full_plus_count_window, window_vector_test_hit_plus]

/-- The entire test discrepancy costs only the external cells, with
window overlap factor R and no factor from the word count. -/
theorem full_plus_window_error_le (Y η : ℝ) (R : ℕ) (hR : 0 < R)
    (s : Fin (Q Y)) (n : ℕ) (theta : Fin R → ℝ) :
    (∑ w ∈ windowFamily (words Y η) (x0 Y) (ell Y) R,
      ‖windowVectorTest theta (fun j =>
          ReadField.hits (PaperArray.fullArithList Y η s n) (w j)) -
        windowVectorTest theta (fun j => fullPlusCount Y η n (w j))‖) /
        (windowFamily (words Y η) (x0 Y) (ell Y) R).card ≤
      2 * R * (plusOutsideCells Y η n).card /
        (windowFamily (words Y η) (x0 Y) (ell Y) R).card := by
  simpa only [mul_one] using
    window_test_deviation_mean_le
      (windowFamily (words Y η) (x0 Y) (ell Y) R)
      (plusOutsideCells Y η n) R
      (fun a _ => window_family_overlap _ _ _ _ hR a)
      (ReadField.hits (PaperArray.fullArithList Y η s n))
      (fullPlusCount Y η n) (windowVectorTest theta) 1 (by norm_num)
      (fun v => (norm_window_vector_test theta v).le)
      (fun a ha => full_plus_count_eq_outside Y η s n a ha)

/-- The exact sum of external events over the original encoded cells. -/
theorem card_plus_outside_cells (Y η : ℝ) (n : ℕ) :
    ((plusOutsideCells Y η n).card : ℝ) =
      ∑ d ∈ words Y η, ∑ x ∈ Ioc (x0 Y) (ell Y),
        if outsideHits (coverIndex d n) (LPrime Y) x then (1 : ℝ) else 0 := by
  simp only [plusOutsideCells, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  have he := sum_cells_encoding (words Y η) (x0 Y) (ell Y)
    (fun c => if outsideHits (coverIndex c.1 n) (LPrime Y) c.2 then (1 : ℝ) else 0)
  simpa only [cells, sum_product, J, M] using he

#print axioms inner_plus_sources_eq
#print axioms full_plus_test_window
#print axioms full_plus_window_error_le
#print axioms card_plus_outside_cells

end LambertDigits.Poisson.Hits
