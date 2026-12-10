import LambertDigits.Foundations.Canonical.Poisson_Hits.PositionsWindow
import LambertDigits.Foundations.Canonical.Poisson_Hits.RecoveryTauBound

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

theorem full_tau_start_mean_eq (Y : ℝ) (R : ℕ) (theta : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ)
    (d : {d // d ∈ words Y (1 / 2)}) :
    (∑ s : Fin (Q Y), (initialWeight Y s : ℂ) *
      ((∑ x : {x // x ∈ Ioc (x0 Y) (ell Y - R)},
        fullTauWindowChar Y (1 / 2) R s
          (windowWithMarks (windowFromPair (words Y (1 / 2)) (x0 Y) (ell Y) R d x))
          (tauWindowTheta R theta)) /
          ((ell Y - R - x0 Y : ℕ) : ℂ))) =
      sourcesStartMeanC Y R (LambertDigits.Digits.Laws.testTau R theta) d.val := by
  unfold sourcesStartMeanC
  simp_rw [← mul_div_assoc, ← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [fullTauWindowChar, full_tau_test_window]
  exact class_mean_c_eq_assembly Y
    (fun n => LambertDigits.Digits.Laws.testTau R theta (coverIndex d.val n + x.val))

theorem tau_sources_start_error_le (Y : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (hX : x0 Y < ell Y - R) (theta : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    (∑ d : {d // d ∈ words Y (1 / 2)},
      ‖sourcesStartMeanC Y R (LambertDigits.Digits.Laws.testTau R theta) d.val -
        LambertDigits.Digits.Laws.poissonTau LambertDigits.Digits.Laws.elementaryMarkDensity R theta‖) / M Y (1 / 2) ≤
      tauSourcesPoissonError Y R hR theta := by
  have hXc : 0 < Fintype.card {x // x ∈ Ioc (x0 Y) (ell Y - R)} := by
    simpa only [Fintype.card_coe, Nat.card_Ioc] using Nat.sub_pos_of_lt hX
  have hj := absolute_dilation_mean_le_classes_mean hXc
    (initialWeight Y) (initial_weight_nonneg Y) (initial_weight_sum Y)
    (fun s (d : {d // d ∈ words Y (1 / 2)}) x =>
      fullTauWindowChar Y (1 / 2) R s
        (windowWithMarks (windowFromPair (words Y (1 / 2)) (x0 Y) (ell Y) R d x))
        (tauWindowTheta R theta))
    (fun _ => LambertDigits.Digits.Laws.poissonTau LambertDigits.Digits.Laws.elementaryMarkDensity R theta)
  simp only [Fintype.card_coe, Nat.card_Ioc, full_tau_start_mean_eq] at hj
  apply hj.trans_eq
  unfold tauSourcesPoissonError
  apply sum_congr rfl
  intro s _
  congr 1
  erw [show tauWindowFamily Y R =
      markedWindowFamily (words Y (1 / 2)) (x0 Y) (ell Y) R (TauArray.G R) from rfl,
    sum_marked_window_family (words Y (1 / 2)) (x0 Y) (ell Y) R (TauArray.G R)
      (TauArray.G_pos R hR) (fun v =>
        ‖fullTauWindowChar Y (1 / 2) R s v (tauWindowTheta R theta) -
          LambertDigits.Digits.Laws.poissonTau LambertDigits.Digits.Laws.elementaryMarkDensity R theta‖),
    card_marked_window_family (words Y (1 / 2)) (x0 Y) (ell Y) R (TauArray.G R)
      (TauArray.G_pos R hR),
    sum_window_family (words Y (1 / 2)) (x0 Y) (ell Y) R hR,
    card_window_family (words Y (1 / 2)) (x0 Y) (ell Y) R hR, Nat.cast_mul]

/-- The complete finite transfer, with the absolute error taken BEFORE
the full average over all dilations. -/
theorem tau_dilation_error_le (Y : ℝ) (hY : 1 ≤ Y)
    (hN : 2 * (Q Y : ℝ) ≤ N Y) (R : ℕ) (hR : 1 ≤ R)
    (hX : x0 Y < ell Y - R) (theta : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    LambertDigits.Probability.dilationError (LambertDigits.Digits.Laws.testTau R theta) (D Y) Y
      (LambertDigits.Digits.Laws.poissonTau LambertDigits.Digits.Laws.elementaryMarkDensity R theta) ≤
      tauSourcesPoissonError Y R hR theta + positionsErrorFull Y := by
  apply (dilation_error_le_sources_start_error _
    (fun n => (LambertDigits.Digits.Laws.norm_testTau R theta n).le) hY hN R hX _).trans
  exact add_le_add_left (tau_sources_start_error_le Y R hR hX theta) _

/-- Proposition, marked absolute dilation conclusion.
Only Lemma and the budget contracts actually reused remain.
-/
theorem tau_dilation_error_tendsto
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hB : LambertDigits.Arithmetic.Model.kernelContractBudget) (hP : LambertDigits.Arithmetic.Model.kernelContractProjection)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (R : ℕ) (hR : 1 ≤ R)
    (hEx : Tendsto (LambertDigits.Sieve.Shared.excessTau LambertDigits.Digits.Laws.elementaryMarkDensity R) l (𝓝 0)) (theta : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    Tendsto (fun Y => LambertDigits.Probability.dilationError (LambertDigits.Digits.Laws.testTau R theta)
      (D Y) Y (LambertDigits.Digits.Laws.poissonTau LambertDigits.Digits.Laws.elementaryMarkDensity R theta)) l (𝓝 0) := by
  have hsource := tau_sources_poisson_error_for_r_tendsto h26 hB hP R hR hl hEx (fun _ => theta)
  have hpos := positions_error_full_tendsto.mono_left hl
  apply squeeze_zero' (Eventually.of_forall (fun Y =>
    LambertDigits.Probability.dilation_error_nonneg _ _ _ _)) ?_ (by simpa only [add_zero] using hsource.add hpos)
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono hl,
    eventually_four_Q_le_N.filter_mono hl,
    (minus_window_width_eventually R).filter_mono hl] with Y hY hN hbreit
  apply tau_dilation_error_le Y hY (by linarith [Nat.cast_nonneg (α := ℝ) (Q Y)]) R hR
  omega

#print axioms full_tau_start_mean_eq
#print axioms tau_sources_start_error_le
#print axioms tau_dilation_error_le
#print axioms tau_dilation_error_tendsto

end LambertDigits.Poisson.Hits
