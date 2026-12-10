import LambertDigits.Poisson.Hits.WindowPlusDeletion
import LambertDigits.Poisson.Hits.WindowMinusBound
import LambertDigits.Arithmetic.Model.RecoveryFinite

/-!
# Averaged costs of good and bad initial classes

For a complex test bounded by one, the actual arithmetic lists are
compared with the full inner lists. The norm precedes the s, n and
window averages. Bad classes retain their original weight and cost
at most two; good classes pay for the incidences actually deleted.
-/

noncomputable section
open scoped BigOperators Classical Topology
open Filter
open Finset

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- Strong pointwise error of retaining versus restoring all inner sources. -/
def plusDeletionWindowError (Y eta : ℝ) (R : ℕ)
    (Psi : (Fin R → ℕ) → ℂ) (s : Fin (Q Y)) (n : ℕ) : ℝ :=
  (∑ w ∈ windowFamily (words Y eta) (x0 Y) (ell Y) R,
    ‖Psi (fun j => LambertDigits.Arithmetic.Model.ReadField.hits (PaperArray.arithList Y eta (goodClass Y) s n) (w j)) -
      Psi (fun j => LambertDigits.Arithmetic.Model.ReadField.hits (PaperArray.fullArithList Y eta s n) (w j))‖) /
    (windowFamily (words Y eta) (x0 Y) (ell Y) R).card

theorem plus_deletion_window_error_nonneg (Y eta : ℝ) (R : ℕ)
    (Psi : (Fin R → ℕ) → ℂ) (s : Fin (Q Y)) (n : ℕ) :
    0 ≤ plusDeletionWindowError Y eta R Psi s n :=
  div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)

theorem plus_deletion_window_error_le (Y eta : ℝ) (R : ℕ) (hR : 0 < R)
    (hJ : 0 < J Y eta) (hbreit : 2 * R ≤ ell Y - x0 Y)
    (Psi : (Fin R → ℕ) → ℂ) (hPsi : ∀ v, ‖Psi v‖ ≤ 1)
    (s : Fin (Q Y)) (n : ℕ) :
    plusDeletionWindowError Y eta R Psi s n ≤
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
    have ht := plus_array_window_deletion_cost Y eta R hR (goodClass Y) s n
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
      (LambertDigits.Arithmetic.Model.ReadField.hits (PaperArray.arithList Y eta (goodClass Y) s n))
      (LambertDigits.Arithmetic.Model.ReadField.hits (PaperArray.fullArithList Y eta s n)) Psi hPsi
    have hdel : 0 ≤ 4 * (R : ℝ) * deletionSum Y eta s / J Y eta := by
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact mul_nonneg (by positivity) (deletionSum_nonneg Y eta s)
    exact htwo.trans (by linarith)

/-- All original class weights and the true conditional samples are retained. -/
def plusDeletionMean (Y eta : ℝ) (R : ℕ) (Psi : (Fin R → ℕ) → ℂ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    ∑ n ∈ probe Y, sampleWeight Y s n * plusDeletionWindowError Y eta R Psi s n

theorem plus_deletion_mean_nonneg (Y eta : ℝ) (R : ℕ) (Psi : (Fin R → ℕ) → ℂ) :
    0 ≤ plusDeletionMean Y eta R Psi := by
  apply sum_nonneg
  intro s _
  apply mul_nonneg (initial_weight_nonneg Y s)
  exact sum_nonneg fun n _ => mul_nonneg (sample_weight_nonneg Y s n)
    (plus_deletion_window_error_nonneg Y eta R Psi s n)

/-- Precisely 2·badClassMass + 4R·deletionMass, with no factor M. -/
theorem plus_deletion_mean_le (Y eta : ℝ) (R : ℕ) (hR : 0 < R)
    (hJ : 0 < J Y eta) (hbreit : 2 * R ≤ ell Y - x0 Y)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (Psi : (Fin R → ℕ) → ℂ) (hPsi : ∀ v, ‖Psi v‖ ≤ 1) :
    plusDeletionMean Y eta R Psi ≤ 2 * badClassMass Y + 4 * R * deletionMass Y eta := by
  have hnorm (s : Fin (Q Y)) : (∑ n ∈ probe Y, sampleWeight Y s n) = 1 :=
    model_coupling_sample_sum Y s (K s)
  unfold plusDeletionMean
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ∑ n ∈ probe Y, sampleWeight Y s n *
          (2 * (if ¬goodClass Y s then 1 else 0) +
            4 * R * deletionSum Y eta s / J Y eta) := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        (plus_deletion_window_error_le Y eta R hR hJ hbreit Psi hPsi s n)
        (sample_weight_nonneg Y s n)
    _ = _ := by
      simp only [← sum_mul, hnorm, one_mul]
      simp only [mul_add, sum_add_distrib, badClassMass, deletionMass, div_eq_mul_inv,
        mul_sum, sum_mul]
      congr 1 <;> apply sum_congr rfl <;> intro s _ <;> ring

#print axioms plus_deletion_window_error_le
#print axioms plus_deletion_mean_le

/-- Absolute plus-deletion costs vanish on the original scale filter. -/
theorem plus_deletion_mean_tendsto (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (eta : ℝ) (heta0 : 0 < eta) (heta : eta ≤ 1 / 2)
    (R : ℕ) (hR : 0 < R)
    (Psi : ℝ → (Fin R → ℕ) → ℂ) (hPsi : ∀ Y v, ‖Psi Y v‖ ≤ 1) :
    Tendsto (fun Y => plusDeletionMean Y eta R (Psi Y)) l (𝓝 0) := by
  obtain ⟨Y0, _, hY0⟩ := h26
  apply squeeze_zero' _ _ ((minus_deletion_majorant_tendsto eta heta0 heta R).mono_left hl)
  · exact Eventually.of_forall (fun Y => plus_deletion_mean_nonneg Y eta R (Psi Y))
  · filter_upwards [(eventually_ge_atTop Y0).filter_mono hl,
      eventually_x0_lt_ell.filter_mono hl,
      (minus_window_width_eventually R).filter_mono hl] with Y hY hx hb
    exact plus_deletion_mean_le Y eta R hR
      (J_pos Y heta0 (by linarith) hx) hb
      (fun s => Classical.choice (hY0 Y hY s)) (Psi Y) (hPsi Y)

#print axioms plus_deletion_mean_tendsto

end LambertDigits.Poisson.Hits
