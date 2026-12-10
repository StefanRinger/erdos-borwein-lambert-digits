import LambertDigits.Additive.Model.TameWindowPositions
import LambertDigits.Additive.Model.TameCharRecovery
import LambertDigits.Foundations.Canonical.Poisson_Hits.RecoveryMinusBound

/-!
# From the actual H_f-windows to the absolute dilation error

The triangle inequality connects the concrete model to all arithmetic
sources. Afterwards, only finite class and window averages are reordered.
The absolute value stays inside the full word average. The model-window
limit is a separately established input to the adapter.
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped Topology BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

def sourcesPoissonErrorF (f : ℕ → ℕ) (C : ℕ) (Y : ℝ)
    (R : ℕ) (theta : Fin R → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    ((∑ v ∈ windowFamily (words Y (1 / 2)) (TameParameters.x0 C Y) (ell Y) R,
      ‖fullWindowCharF f C Y (1 / 2) s v theta - LambertDigits.Digits.Laws.poissonMinus R theta‖) /
      (windowFamily (words Y (1 / 2)) (TameParameters.x0 C Y) (ell Y) R).card)

theorem sources_poisson_error_f_nonneg (f : ℕ → ℕ) (C : ℕ) (Y : ℝ)
    (R : ℕ) (theta : Fin R → ℝ) : 0 ≤ sourcesPoissonErrorF f C Y R theta := by
  apply sum_nonneg
  intro s _
  exact mul_nonneg (initial_weight_nonneg Y s)
    (div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _))

/-- The generic weighted triangle theorem is applied to the actual C-field. -/
theorem sources_poisson_error_f_le (f : ℕ → ℕ) (C : ℕ) (Y : ℝ)
    (F : poissonField C Y) (hp : ∀ s, F.π s = initialWeight Y s)
    (R : ℕ) (theta : Fin R → ℝ) :
    sourcesPoissonErrorF f C Y R theta ≤
      sourcesWindowErrorF f C Y (1 / 2) F R theta +
      windowErrorFamily (arithToKernel F)
        (fun _ => windowFamily (words Y (1 / 2))
          (TameParameters.x0 C Y) (ell Y) R)
        (fun _ _ => 1) theta := by
  have hpp (s : Fin (Q Y)) : (arithToKernel F).π s = initialWeight Y s := hp s
  have ht := weighted_window_triangle
    (S := Fin (Q Y)) (W := Fin R → Fin (TameParameters.J C Y (1 / 2)))
    (windowFamily (words Y (1 / 2)) (TameParameters.x0 C Y) (ell Y) R)
    (initialWeight Y) (initial_weight_nonneg Y)
    (fun s v => fullWindowCharF f C Y (1 / 2) s v theta)
    (fun s v => (arithToKernel F).windowChar s v theta)
    (LambertDigits.Digits.Laws.poissonMinus R theta)
  simpa only [sourcesPoissonErrorF, sourcesWindowErrorF,
    windowErrorFamily, kernel_poisson_one_eq, hp, hpp, TameParameters.J, M] using ht

theorem sources_poisson_error_f_tendsto {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, poissonField C Y)
    (hF : ∀ᶠ Y in l, isPoissonModel f C Y (F Y))
    (R : ℕ) (hR : 0 < R) (theta : Fin R → ℝ)
    (hmodel : Tendsto (fun Y => windowErrorFamily (arithToKernel (F Y))
      (fun _ => windowFamily (words Y (1 / 2))
        (TameParameters.x0 C Y) (ell Y) R) (fun _ _ => 1) theta) l (𝓝 0)) :
    Tendsto (fun Y => sourcesPoissonErrorF f C Y R theta) l (𝓝 0) := by
  have hrest := sources_window_error_f_tendsto hf C hC1 hC hl F hF R hR (fun _ => theta)
  apply squeeze_zero' (Eventually.of_forall fun Y =>
    sources_poisson_error_f_nonneg f C Y R theta) ?_
    (by simpa only [add_zero] using hrest.add hmodel)
  filter_upwards [hF] with Y hFY
  obtain ⟨K, hK⟩ := hFY
  apply sources_poisson_error_f_le
  intro s
  rw [hK]
  rfl

/-- Exact reordering without interchanging the absolute errors. -/
theorem full_start_mean_f_eq (f : ℕ → ℕ) (C : ℕ) (Y : ℝ)
    (R : ℕ) (theta : Fin R → ℝ)
    (d : {d // d ∈ words Y (1 / 2)}) :
    (∑ s : Fin (Q Y), (initialWeight Y s : ℂ) *
      ((∑ x : {x // x ∈ Ioc (TameParameters.x0 C Y) (ell Y - R)},
        fullWindowCharF f C Y (1 / 2) s
          (windowFromPair (words Y (1 / 2)) (TameParameters.x0 C Y) (ell Y) R d x) theta) /
          ((ell Y - R - TameParameters.x0 C Y : ℕ) : ℂ))) =
      sourcesStartMeanC C Y R (test_f f R theta) d.val := by
  unfold sourcesStartMeanC
  simp_rw [← mul_div_assoc, ← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [fullWindowCharF, full_count_f_window]
  exact class_mean_c_eq_assembly Y
    (fun n => test_f f R theta (coverIndex d.val n + x.val))

theorem sources_start_error_f_le (f : ℕ → ℕ) (C : ℕ) (Y : ℝ)
    (R : ℕ) (hR : 0 < R) (hX : TameParameters.x0 C Y < ell Y - R)
    (theta : Fin R → ℝ) :
    (∑ d : {d // d ∈ words Y (1 / 2)},
      ‖sourcesStartMeanC C Y R (test_f f R theta) d.val -
        LambertDigits.Digits.Laws.poissonMinus R theta‖) / M Y (1 / 2) ≤
      sourcesPoissonErrorF f C Y R theta := by
  have hXc : 0 < Fintype.card {x // x ∈ Ioc (TameParameters.x0 C Y) (ell Y - R)} := by
    simpa only [Fintype.card_coe, Nat.card_Ioc] using Nat.sub_pos_of_lt hX
  have hj := absolute_dilation_mean_le_classes_mean hXc
    (initialWeight Y) (initial_weight_nonneg Y) (initial_weight_sum Y)
    (fun s (d : {d // d ∈ words Y (1 / 2)}) x =>
      fullWindowCharF f C Y (1 / 2) s
        (windowFromPair (words Y (1 / 2)) (TameParameters.x0 C Y) (ell Y) R d x) theta)
    (fun _ => LambertDigits.Digits.Laws.poissonMinus R theta)
  simp only [Fintype.card_coe, Nat.card_Ioc, full_start_mean_f_eq] at hj
  apply hj.trans_eq
  unfold sourcesPoissonErrorF
  apply sum_congr rfl
  intro s _
  congr 1
  rw [sum_window_family _ _ _ _ hR, card_window_family _ _ _ _ hR, Nat.cast_mul]

/-- Finite connection to the actual full arithmetic dilation error. -/
theorem dilation_error_f_le (f : ℕ → ℕ) (C : ℕ) (Y : ℝ) (hY : 1 ≤ Y)
    (hN : 2 * (Q Y : ℝ) ≤ N Y) (R : ℕ) (hR : 0 < R)
    (hX : TameParameters.x0 C Y < ell Y - R) (theta : Fin R → ℝ) :
    LambertDigits.Probability.dilationError (test_f f R theta) (D Y) Y
      (LambertDigits.Digits.Laws.poissonMinus R theta) ≤
      sourcesPoissonErrorF f C Y R theta + positionsErrorFull Y := by
  apply (dilation_error_le_sources_start_error C _
    (fun n => (norm_test_f f R theta n).le) hY hN R hX _).trans
  exact add_le_add_left (sources_start_error_f_le f C Y R hR hX theta) _

/-- The final adapter before general removal of dilation; the
absolute value stays inside the full dilation average over D/2 < d <= D. -/
theorem dilation_error_f_tendsto {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, poissonField C Y)
    (hF : ∀ᶠ Y in l, isPoissonModel f C Y (F Y))
    (R : ℕ) (hR : 0 < R) (theta : Fin R → ℝ)
    (hmodel : Tendsto (fun Y => windowErrorFamily (arithToKernel (F Y))
      (fun _ => windowFamily (words Y (1 / 2))
        (TameParameters.x0 C Y) (ell Y) R) (fun _ _ => 1) theta) l (𝓝 0)) :
    Tendsto (fun Y => LambertDigits.Probability.dilationError (test_f f R theta)
      (D Y) Y (LambertDigits.Digits.Laws.poissonMinus R theta)) l (𝓝 0) := by
  have hsource := sources_poisson_error_f_tendsto hf C hC1 hC hl F hF R hR theta hmodel
  have hpos := positions_error_full_tendsto.mono_left hl
  apply squeeze_zero' (Eventually.of_forall (fun Y =>
    LambertDigits.Probability.dilation_error_nonneg _ _ _ _)) ?_
    (by simpa only [add_zero] using hsource.add hpos)
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono hl,
    eventually_four_Q_le_N.filter_mono hl,
    (poisson_window_width_eventually C R).filter_mono hl] with Y hY hN hbreit
  apply dilation_error_f_le f C Y hY (by linarith [Nat.cast_nonneg (α := ℝ) (Q Y)]) R hR
  omega

#print axioms sources_poisson_error_f_le
#print axioms dilation_error_f_le
#print axioms dilation_error_f_tendsto

end LambertDigits.Additive.Model.TameModel
