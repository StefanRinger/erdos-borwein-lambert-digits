import LambertDigits.Poisson.Hits.WindowMinusDeletion
import LambertDigits.Arithmetic.Model.RecoveryFinite

/-!
# Averaged costs of good and bad initial classes

For a complex test bounded by one, the actual arithmetic lists are
compared with the full inner lists. The norm precedes the s, n and
window averages. Bad classes retain their original weight and cost
at most two; good classes pay for the incidences actually deleted.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- A universal bound for a test bounded by one. -/
theorem window_test_deviation_mean_le_two {J R : ℕ}
    (V : Finset (Fin R → Fin J)) (N N' : Fin J → ℕ)
    (Psi : (Fin R → ℕ) → ℂ) (hPsi : ∀ v, ‖Psi v‖ ≤ 1) :
    (∑ w ∈ V, ‖Psi (fun j => N (w j)) - Psi (fun j => N' (w j))‖) / V.card ≤ 2 := by
  have hs : (∑ w ∈ V, ‖Psi (fun j => N (w j)) - Psi (fun j => N' (w j))‖) ≤
      (V.card : ℝ) * 2 := by
    calc
      _ ≤ ∑ _w ∈ V, (2 : ℝ) := by
        apply sum_le_sum
        intro w _
        have hp := hPsi (fun j => N (w j))
        have hp' := hPsi (fun j => N' (w j))
        exact (norm_sub_le _ _).trans (by linarith)
      _ = _ := by simp
  have hd := div_le_div_of_nonneg_right hs (Nat.cast_nonneg V.card : (0 : ℝ) ≤ V.card)
  by_cases hV : V.card = 0
  · simp [hV]
  · simpa only [mul_div_cancel_left₀ (2 : ℝ) (by exact_mod_cast hV : (V.card : ℝ) ≠ 0)] using hd

/-- Strong pointwise error of retaining versus restoring all inner sources. -/
def minusDeletionWindowError (Y eta : ℝ) (R : ℕ)
    (Psi : (Fin R → ℕ) → ℂ) (s : Fin (Q Y)) (n : ℕ) : ℝ :=
  (∑ w ∈ windowFamily (words Y eta) (x0 Y) (ell Y) R,
    ‖Psi (fun j => LambertDigits.Arithmetic.Model.ReadField.hits (MinusArray.arithList Y eta (goodClass Y) s n) (w j)) -
      Psi (fun j => LambertDigits.Arithmetic.Model.ReadField.hits (MinusArray.fullArithList Y eta s n) (w j))‖) /
    (windowFamily (words Y eta) (x0 Y) (ell Y) R).card

theorem minus_deletion_window_error_nonneg (Y eta : ℝ) (R : ℕ)
    (Psi : (Fin R → ℕ) → ℂ) (s : Fin (Q Y)) (n : ℕ) :
    0 ≤ minusDeletionWindowError Y eta R Psi s n :=
  div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)

theorem minus_deletion_window_error_le (Y eta : ℝ) (R : ℕ) (hR : 0 < R)
    (hJ : 0 < J Y eta) (hbreit : 2 * R ≤ ell Y - x0 Y)
    (Psi : (Fin R → ℕ) → ℂ) (hPsi : ∀ v, ‖Psi v‖ ≤ 1)
    (s : Fin (Q Y)) (n : ℕ) :
    minusDeletionWindowError Y eta R Psi s n ≤
      2 * (if ¬goodClass Y s then 1 else 0) +
        4 * R * deletionSum Y eta s / J Y eta := by
  have hJr : (0 : ℝ) < J Y eta := by exact_mod_cast hJ
  have hd : (1 / 2 : ℝ) * J Y eta ≤
      ((windowFamily (words Y eta) (x0 Y) (ell Y) R).card : ℝ) :=
    window_family_density (words Y eta) (x0 Y) (ell Y) R hR hbreit
  have hV : (0 : ℝ) < (windowFamily (words Y eta) (x0 Y) (ell Y) R).card :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * J Y eta) hd
  have hds := deletionSum_nonneg Y eta s
  by_cases hs : goodClass Y s
  · simp only [hs, not_true_eq_false, if_false, mul_zero, zero_add]
    have he : (∑ i : Fin (k Y), if retained Y (goodClass Y) s i.val then 0 else
        ((shiftIncidences (words Y eta) (LPrime Y) s.val i.val).card : ℝ)) =
        deletionSum Y eta s := by
      simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] using
        deletion_sum_eq_on_good_class Y eta s hs
    have ht := minus_array_window_deletion_cost Y eta R hR (goodClass Y) s n
      Psi 1 (by norm_num) hPsi
    simp only [mul_one, he] at ht
    apply ht.trans
    apply (div_le_div_iff₀ hV hJr).mpr
    have hm := mul_le_mul_of_nonneg_left hd
      (by positivity : (0 : ℝ) ≤ 4 * R * deletionSum Y eta s)
    nlinarith
  · simp only [hs, not_false_eq_true, if_true, mul_one]
    have htwo := window_test_deviation_mean_le_two
      (windowFamily (words Y eta) (x0 Y) (ell Y) R)
      (LambertDigits.Arithmetic.Model.ReadField.hits (MinusArray.arithList Y eta (goodClass Y) s n))
      (LambertDigits.Arithmetic.Model.ReadField.hits (MinusArray.fullArithList Y eta s n)) Psi hPsi
    have hdel : 0 ≤ 4 * (R : ℝ) * deletionSum Y eta s / J Y eta := by
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact mul_nonneg (by positivity) (deletionSum_nonneg Y eta s)
    exact htwo.trans (by linarith)

/-- All original class weights and the true conditional samples are retained. -/
def minusDeletionMean (Y eta : ℝ) (R : ℕ) (Psi : (Fin R → ℕ) → ℂ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    ∑ n ∈ probe Y, sampleWeight Y s n * minusDeletionWindowError Y eta R Psi s n

theorem minus_deletion_mean_nonneg (Y eta : ℝ) (R : ℕ) (Psi : (Fin R → ℕ) → ℂ) :
    0 ≤ minusDeletionMean Y eta R Psi := by
  apply sum_nonneg
  intro s _
  apply mul_nonneg (initial_weight_nonneg Y s)
  exact sum_nonneg fun n _ => mul_nonneg (sample_weight_nonneg Y s n)
    (minus_deletion_window_error_nonneg Y eta R Psi s n)

/-- Precisely 2·badClassMass + 4R·deletionMass, with no factor M. -/
theorem minus_deletion_mean_le (Y eta : ℝ) (R : ℕ) (hR : 0 < R)
    (hJ : 0 < J Y eta) (hbreit : 2 * R ≤ ell Y - x0 Y)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (Psi : (Fin R → ℕ) → ℂ) (hPsi : ∀ v, ‖Psi v‖ ≤ 1) :
    minusDeletionMean Y eta R Psi ≤ 2 * badClassMass Y + 4 * R * deletionMass Y eta := by
  have hnorm (s : Fin (Q Y)) : (∑ n ∈ probe Y, sampleWeight Y s n) = 1 :=
    model_coupling_sample_sum Y s (K s)
  unfold minusDeletionMean
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ∑ n ∈ probe Y, sampleWeight Y s n *
          (2 * (if ¬goodClass Y s then 1 else 0) +
            4 * R * deletionSum Y eta s / J Y eta) := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        (minus_deletion_window_error_le Y eta R hR hJ hbreit Psi hPsi s n)
        (sample_weight_nonneg Y s n)
    _ = _ := by
      simp only [← sum_mul, hnorm, one_mul]
      simp only [mul_add, sum_add_distrib, badClassMass, deletionMass, div_eq_mul_inv,
        mul_sum, sum_mul]
      congr 1 <;> apply sum_congr rfl <;> intro s _ <;> ring

#print axioms minus_deletion_window_error_le
#print axioms minus_deletion_mean_le

end LambertDigits.Poisson.Hits
