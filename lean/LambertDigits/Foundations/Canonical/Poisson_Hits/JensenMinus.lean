import LambertDigits.Foundations.Canonical.Poisson_Hits.PositionsWindow
import LambertDigits.Foundations.Canonical.Poisson_Hits.RecoveryMinusBound

/-!
# From restored source windows to the absolute dilation error

The class and initial averages are rearranged within each fixed d.
The absolute value remains inside the final average over all D/2<d≤D.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

theorem full_minus_start_mean_eq (Y : ℝ) (R : ℕ) (theta : Fin R → ℝ)
    (d : {d // d ∈ words Y (1 / 2)}) :
    (∑ s : Fin (Q Y), (initialWeight Y s : ℂ) *
      ((∑ x : {x // x ∈ Ioc (x0 Y) (ell Y - R)},
        fullMinusWindowChar Y (1 / 2) s
          (windowFromPair (words Y (1 / 2)) (x0 Y) (ell Y) R d x) theta) /
          ((ell Y - R - x0 Y : ℕ) : ℂ))) =
      sourcesStartMeanC Y R (LambertDigits.Digits.Laws.testMinus R theta) d.val := by
  unfold sourcesStartMeanC
  simp_rw [← mul_div_assoc, ← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [fullMinusWindowChar, full_minus_test_window]
  exact class_mean_c_eq_assembly Y
    (fun n => LambertDigits.Digits.Laws.testMinus R theta (coverIndex d.val n + x.val))

theorem minus_sources_start_error_le (Y : ℝ) (R : ℕ) (hR : 0 < R)
    (hX : x0 Y < ell Y - R) (theta : Fin R → ℝ) :
    (∑ d : {d // d ∈ words Y (1 / 2)},
      ‖sourcesStartMeanC Y R (LambertDigits.Digits.Laws.testMinus R theta) d.val -
        LambertDigits.Digits.Laws.poissonMinus R theta‖) / M Y (1 / 2) ≤
      minusSourcesPoissonError Y R theta := by
  have hXc : 0 < Fintype.card {x // x ∈ Ioc (x0 Y) (ell Y - R)} := by
    simpa only [Fintype.card_coe, Nat.card_Ioc] using Nat.sub_pos_of_lt hX
  have hj := absolute_dilation_mean_le_classes_mean hXc
    (initialWeight Y) (initial_weight_nonneg Y) (initial_weight_sum Y)
    (fun s (d : {d // d ∈ words Y (1 / 2)}) x =>
      fullMinusWindowChar Y (1 / 2) s
        (windowFromPair (words Y (1 / 2)) (x0 Y) (ell Y) R d x) theta)
    (fun _ => LambertDigits.Digits.Laws.poissonMinus R theta)
  simp only [Fintype.card_coe, Nat.card_Ioc, full_minus_start_mean_eq] at hj
  apply hj.trans_eq
  unfold minusSourcesPoissonError
  apply sum_congr rfl
  intro s _
  congr 1
  rw [sum_window_family _ _ _ _ hR, card_window_family _ _ _ _ hR, Nat.cast_mul]

/-- The complete finite transfer, with the absolute error taken BEFORE
the full average over all dilations. -/
theorem minus_dilation_error_le (Y : ℝ) (hY : 1 ≤ Y)
    (hN : 2 * (Q Y : ℝ) ≤ N Y) (R : ℕ) (hR : 0 < R)
    (hX : x0 Y < ell Y - R) (theta : Fin R → ℝ) :
    LambertDigits.Probability.dilationError (LambertDigits.Digits.Laws.testMinus R theta) (D Y) Y
      (LambertDigits.Digits.Laws.poissonMinus R theta) ≤
      minusSourcesPoissonError Y R theta + positionsErrorFull Y := by
  apply (dilation_error_le_sources_start_error _
    (fun n => (LambertDigits.Digits.Laws.norm_testMinus R theta n).le) hY hN R hX _).trans
  exact add_le_add_left (minus_sources_start_error_le Y R hR hX theta) _

/-- Proposition, unmarked absolute dilation conclusion.
Only Lemma and the budget contracts actually reused remain.
-/
theorem minus_dilation_error_tendsto
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hB : LambertDigits.Arithmetic.Model.kernelContractBudget) (hP : LambertDigits.Arithmetic.Model.kernelContractProjection)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hEx : Tendsto LambertDigits.Sieve.Shared.excessMinus l (𝓝 0))
    (R : ℕ) (hR : 0 < R) (theta : Fin R → ℝ) :
    Tendsto (fun Y => LambertDigits.Probability.dilationError (LambertDigits.Digits.Laws.testMinus R theta)
      (D Y) Y (LambertDigits.Digits.Laws.poissonMinus R theta)) l (𝓝 0) := by
  have hsource := minus_sources_poisson_error_tendsto h26 hB hP hl hEx R hR (fun _ => theta)
  have hpos := positions_error_full_tendsto.mono_left hl
  apply squeeze_zero' (Eventually.of_forall (fun Y =>
    LambertDigits.Probability.dilation_error_nonneg _ _ _ _)) ?_ (by simpa only [add_zero] using hsource.add hpos)
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono hl,
    eventually_four_Q_le_N.filter_mono hl,
    (minus_window_width_eventually R).filter_mono hl] with Y hY hN hbreit
  apply minus_dilation_error_le Y hY (by linarith [Nat.cast_nonneg (α := ℝ) (Q Y)]) R hR
  omega

#print axioms full_minus_start_mean_eq
#print axioms minus_sources_start_error_le
#print axioms minus_dilation_error_le
#print axioms minus_dilation_error_tendsto

end LambertDigits.Poisson.Hits
