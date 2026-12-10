import LambertDigits.Poisson.Hits.WindowMarksMean
import LambertDigits.Poisson.Hits.WindowMinusBound
import LambertDigits.Poisson.Hits.MarksDeletion

/-!
# Strong restoration costs of the marked τ windows

All marks of the same height sequence are read simultaneously. The
original class and sample weights remain unchanged. Despite R·G
coordinates per window, a deleted source incidence costs only factor R.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

set_option backward.isDefEq.respectTransparency false

def tauDeletionWindowError (Y eta : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (Psi : (Fin (R * TauArray.G R) → ℕ) → ℂ)
    (s : Fin (Q Y)) (n : ℕ) : ℝ :=
  (∑ v ∈ markedWindowFamily (words Y eta) (x0 Y) (ell Y) R (TauArray.G R),
    ‖Psi (fun j => ReadField.hits (TauArray.arithList Y eta R hR (goodClass Y) s n) (v j)) -
      Psi (fun j => ReadField.hits (TauArray.fullArithList Y eta R hR s n) (v j))‖) /
      (markedWindowFamily (words Y eta) (x0 Y) (ell Y) R (TauArray.G R)).card

theorem tau_deletion_window_error_nonneg (Y eta : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (Psi : (Fin (R * TauArray.G R) → ℕ) → ℂ) (s : Fin (Q Y)) (n : ℕ) :
    0 ≤ tauDeletionWindowError Y eta R hR Psi s n :=
  div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)

theorem tau_deletion_window_error_le (Y eta : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (hJ : 0 < J Y eta) (hbreit : 2 * R ≤ ell Y - x0 Y)
    (Psi : (Fin (R * TauArray.G R) → ℕ) → ℂ) (hPsi : ∀ v, ‖Psi v‖ ≤ 1)
    (s : Fin (Q Y)) (n : ℕ) :
    tauDeletionWindowError Y eta R hR Psi s n ≤
      2 * (if ¬goodClass Y s then 1 else 0) +
        4 * R * deletionSum Y eta s / J Y eta := by
  have hRp : 0 < R := by omega
  have hG := TauArray.G_pos R hR
  have hJr : (0 : ℝ) < J Y eta := by exact_mod_cast hJ
  have hd : (1 / 2 : ℝ) * J Y eta ≤
      ((windowFamily (words Y eta) (x0 Y) (ell Y) R).card : ℝ) :=
    window_family_density (words Y eta) (x0 Y) (ell Y) R hRp hbreit
  have hV : (0 : ℝ) < (windowFamily (words Y eta) (x0 Y) (ell Y) R).card :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * J Y eta) hd
  have hds := deletionSum_nonneg Y eta s
  by_cases hs : goodClass Y s
  · simp only [hs, not_true_eq_false, if_false, mul_zero, zero_add]
    have hsum : (∑ i : Fin (k Y),
        ((TauArray.fullArithList Y eta R hR s n i \
          TauArray.arithList Y eta R hR (goodClass Y) s n i).card : ℝ)) ≤
        deletionSum Y eta s := by
      calc
        _ ≤ ∑ i : Fin (k Y), if retained Y (goodClass Y) s i.val then 0 else
            ((shiftIncidences (words Y eta) (LPrime Y) s.val i.val).card : ℝ) := by
          apply sum_le_sum
          intro i _
          have hh := TauArray.arith_list_difference_le Y eta R hR (goodClass Y) s n i
          exact_mod_cast hh
        _ = _ := by
          simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] using
            deletion_sum_eq_on_good_class Y eta s hs
    have ht := marked_window_deletion_cost (words Y eta) (x0 Y) (ell Y)
      R (TauArray.G R) (k Y) hRp hG
      (TauArray.arithList Y eta R hR (goodClass Y) s n)
      (TauArray.fullArithList Y eta R hR s n)
      (TauArray.arith_list_subset_full Y eta R hR (goodClass Y) s n)
      Psi 1 (by norm_num) hPsi
    simp only [mul_one] at ht
    have hb : tauDeletionWindowError Y eta R hR Psi s n ≤
        2 * R * deletionSum Y eta s /
          (windowFamily (words Y eta) (x0 Y) (ell Y) R).card :=
      ht.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (by positivity)) (Nat.cast_nonneg _))
    apply hb.trans
    apply (div_le_div_iff₀ hV hJr).mpr
    have hm := mul_le_mul_of_nonneg_left hd
      (by positivity : (0 : ℝ) ≤ 4 * R * deletionSum Y eta s)
    nlinarith
  · simp only [hs, not_false_eq_true, if_true, mul_one]
    have htwo := window_test_deviation_mean_le_two
      (markedWindowFamily (words Y eta) (x0 Y) (ell Y) R (TauArray.G R))
      (ReadField.hits (TauArray.arithList Y eta R hR (goodClass Y) s n))
      (ReadField.hits (TauArray.fullArithList Y eta R hR s n)) Psi hPsi
    have hdel : 0 ≤ 4 * (R : ℝ) * deletionSum Y eta s / J Y eta := by
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact mul_nonneg (by positivity) hds
    exact htwo.trans (by linarith)

def tauDeletionMean (Y eta : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (Psi : (Fin (R * TauArray.G R) → ℕ) → ℂ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    ∑ n ∈ probe Y, sampleWeight Y s n * tauDeletionWindowError Y eta R hR Psi s n

theorem tau_deletion_mean_nonneg (Y eta : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (Psi : (Fin (R * TauArray.G R) → ℕ) → ℂ) :
    0 ≤ tauDeletionMean Y eta R hR Psi := by
  apply sum_nonneg
  intro s _
  apply mul_nonneg (initial_weight_nonneg Y s)
  exact sum_nonneg fun n _ => mul_nonneg (sample_weight_nonneg Y s n)
    (tau_deletion_window_error_nonneg Y eta R hR Psi s n)

/-- No number-of-marks or number-of-words factor is introduced. -/
theorem tau_deletion_mean_le (Y eta : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (hJ : 0 < J Y eta) (hbreit : 2 * R ≤ ell Y - x0 Y)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (Psi : (Fin (R * TauArray.G R) → ℕ) → ℂ) (hPsi : ∀ v, ‖Psi v‖ ≤ 1) :
    tauDeletionMean Y eta R hR Psi ≤ 2 * badClassMass Y + 4 * R * deletionMass Y eta := by
  have hnorm (s : Fin (Q Y)) : (∑ n ∈ probe Y, sampleWeight Y s n) = 1 :=
    model_coupling_sample_sum Y s (K s)
  unfold tauDeletionMean
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ∑ n ∈ probe Y, sampleWeight Y s n *
          (2 * (if ¬goodClass Y s then 1 else 0) +
            4 * R * deletionSum Y eta s / J Y eta) := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        (tau_deletion_window_error_le Y eta R hR hJ hbreit Psi hPsi s n)
        (sample_weight_nonneg Y s n)
    _ = _ := by
      simp only [← sum_mul, hnorm, one_mul]
      simp only [mul_add, sum_add_distrib, badClassMass, deletionMass, div_eq_mul_inv,
        mul_sum, sum_mul]
      congr 1 <;> apply sum_congr rfl <;> intro s _ <;> ring

theorem tau_deletion_mean_tendsto (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (eta : ℝ) (heta0 : 0 < eta) (heta : eta ≤ 1 / 2)
    (R : ℕ) (hR : 1 ≤ R)
    (Psi : ℝ → (Fin (R * TauArray.G R) → ℕ) → ℂ)
    (hPsi : ∀ Y v, ‖Psi Y v‖ ≤ 1) :
    Tendsto (fun Y => tauDeletionMean Y eta R hR (Psi Y)) l (𝓝 0) := by
  obtain ⟨Y0, _, hY0⟩ := h26
  apply squeeze_zero' _ _ ((minus_deletion_majorant_tendsto eta heta0 heta R).mono_left hl)
  · exact Eventually.of_forall (fun Y => tau_deletion_mean_nonneg Y eta R hR (Psi Y))
  · filter_upwards [(eventually_ge_atTop Y0).filter_mono hl,
      eventually_x0_lt_ell.filter_mono hl,
      (minus_window_width_eventually R).filter_mono hl] with Y hY hx hb
    exact tau_deletion_mean_le Y eta R hR
      (J_pos Y heta0 (by linarith) hx) hb
      (fun s => Classical.choice (hY0 Y hY s)) (Psi Y) (hPsi Y)

#print axioms tau_deletion_mean_le
#print axioms tau_deletion_mean_tendsto

end LambertDigits.Poisson.Hits
