import LambertDigits.Poisson.Hits.WindowRecovery
import LambertDigits.Arithmetic.Model.Recovery

/-!
# Restoring the actual plus incidences for bounded tests

This instance uses the existing arithmetic lists, not a new model.
The cost average contains pointwise absolute values before averaging
over windows. The window family is retained even on deleted initial
classes; reweighting does not remove their cost.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model

theorem plus_arith_list_subset_full (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (retained : ℕ → Prop) (t : ℕ) :
    plusList ds x₀ ell L s n retained t ⊆
      plusList ds x₀ ell L s n (fun _ => True) t := by
  rw [plus_list_eq_ite ds x₀ ell L s n retained t]
  split_ifs
  · exact Subset.rfl
  · exact empty_subset _

/-- Each deleted source list is paid by its original incidence count. -/
theorem plus_arith_list_difference_card_le (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (retained : ℕ → Prop) (t : ℕ) :
    (plusList ds x₀ ell L s n (fun _ => True) t \
      plusList ds x₀ ell L s n retained t).card ≤
      if retained t then 0 else (shiftIncidences ds L s t).card := by
  rw [plus_list_eq_ite ds x₀ ell L s n retained t]
  by_cases ht : retained t
  · simp [ht]
  · simpa only [if_neg ht, sdiff_empty] using
      card_plus_list_le ds x₀ ell L s n (fun _ => True) t

/-- The entire bounded-test deletion cost, with the norm inside all windows. -/
theorem plus_window_deletion_cost (ds : Finset ℕ) (x₀ ell R L s n k : ℕ)
    (hR : 0 < R) (retained : ℕ → Prop)
    (Psi : (Fin R → ℕ) → ℂ) (C : ℝ) (hC : 0 ≤ C) (hPsi : ∀ v, ‖Psi v‖ ≤ C) :
    (∑ w ∈ windowFamily ds x₀ ell R,
      ‖Psi (fun j => LambertDigits.Arithmetic.Model.ReadField.hits
          (fun i : Fin k => plusList ds x₀ ell L s n retained i.val) (w j)) -
        Psi (fun j => LambertDigits.Arithmetic.Model.ReadField.hits
          (fun i : Fin k => plusList ds x₀ ell L s n (fun _ => True) i.val) (w j))‖) /
        (windowFamily ds x₀ ell R).card ≤
      2 * C * R * (∑ i : Fin k, if retained i.val then 0 else
        ((shiftIncidences ds L s i.val).card : ℝ)) / (windowFamily ds x₀ ell R).card := by
  apply (window_test_deviation_mean_lists_recovery
    (windowFamily ds x₀ ell R) R (fun a => window_family_overlap ds x₀ ell R hR a)
    (fun i : Fin k => plusList ds x₀ ell L s n retained i.val)
    (fun i : Fin k => plusList ds x₀ ell L s n (fun _ => True) i.val)
    (fun i => plus_arith_list_subset_full ds x₀ ell L s n retained i.val)
    Psi C hC hPsi).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro i _
  exact_mod_cast plus_arith_list_difference_card_le ds x₀ ell L s n retained i.val

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- The exact original-plus-array wrapper, still under arbitrary initial masks. -/
theorem plus_array_window_deletion_cost (Y eta : ℝ) (R : ℕ) (hR : 0 < R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (n : ℕ)
    (Psi : (Fin R → ℕ) → ℂ) (C : ℝ) (hC : 0 ≤ C) (hPsi : ∀ v, ‖Psi v‖ ≤ C) :
    (∑ w ∈ windowFamily (words Y eta) (x0 Y) (ell Y) R,
      ‖Psi (fun j => LambertDigits.Arithmetic.Model.ReadField.hits (PaperArray.arithList Y eta gut s n) (w j)) -
        Psi (fun j => LambertDigits.Arithmetic.Model.ReadField.hits (PaperArray.fullArithList Y eta s n) (w j))‖) /
        (windowFamily (words Y eta) (x0 Y) (ell Y) R).card ≤
      2 * C * R * (∑ i : Fin (k Y), if retained Y gut s i.val then 0 else
        ((shiftIncidences (words Y eta) (LPrime Y) s.val i.val).card : ℝ)) /
        (windowFamily (words Y eta) (x0 Y) (ell Y) R).card := by
  exact plus_window_deletion_cost (words Y eta) (x0 Y) (ell Y) R (LPrime Y)
    s.val n (k Y) hR (retained Y gut s) Psi C hC hPsi

#print axioms plus_window_deletion_cost
#print axioms plus_array_window_deletion_cost

end LambertDigits.Poisson.Hits
