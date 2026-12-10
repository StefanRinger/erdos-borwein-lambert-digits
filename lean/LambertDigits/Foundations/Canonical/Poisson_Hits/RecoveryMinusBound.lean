import LambertDigits.Poisson.Hits.RecoveryMinus
import LambertDigits.Foundations.Canonical.Poisson_Hits.MomentsMinusKernel

/-!
# Absolute conditional hit-count law after full restoration

This conclusion retains the original scale filter. The norm is still
taken before averaging over initial classes and windows, and is therefore
strong enough for the subsequent absolute dilation mean.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

set_option backward.isDefEq.respectTransparency false

def minusSourcesErrorMajorant (R : ℕ) (Y : ℝ) : ℝ :=
  2 * (4 / lambda Y ^ 4 + restCapMass Y) + 2 * badClassMass Y +
    4 * R * deletionMass Y (1 / 2) + 4 * R * MinusArray.outsideMean Y (1 / 2)

theorem minus_sources_error_majorant_tendsto (R : ℕ) :
    Tendsto (minusSourcesErrorMajorant R) atTop (𝓝 0) := by
  unfold minusSourcesErrorMajorant
  have hd := deletion_mass_tendsto_half (1 / 2) (by norm_num) (by norm_num)
  simpa only [add_zero, mul_zero] using
    ((((coupling_error_tendsto.add restCapMass_tendsto).const_mul 2).add
      (badClassMass_tendsto.const_mul 2)).add
        (hd.const_mul (4 * (R : ℝ)))).add
          (minus_outside_mean_full_tendsto.const_mul (4 * (R : ℝ)))

/-- Every exact realization of the original model satisfies the full
restoration bound eventually, uniformly in its coupling choices. -/
theorem minus_sources_window_error_eventually_le
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, minusField Y)
    (hF : ∀ᶠ Y in l, isMinusModel Y (F Y))
    (R : ℕ) (hR : 0 < R) (theta : ℝ → Fin R → ℝ) :
    ∀ᶠ Y in l, minusSourcesWindowError Y (1 / 2) (F Y) R (theta Y) ≤
      minusSourcesErrorMajorant R Y := by
  filter_upwards [hF, (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (nu_tendsto.eventually_ge_atTop 1).filter_mono hl,
    eventually_p_le_window_upper.filter_mono hl,
    minus_cell_incidence_pos.filter_mono hl,
    (minus_window_width_eventually R).filter_mono hl] with Y hFY hlam hnu hPU hJ hb
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  have hdsq : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
  apply minus_sources_window_error_le Y (1 / 2) K _ _ _ hPU R hR hJ.1 hb (theta Y)
  · intro d hd
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hd)
      ((dilations_le hd).trans hdsq)
  · intro d hd
    exact (dilations_le hd).trans (hdsq.trans (D_sq_le_P hlam hnu))
  · intro d hd p hp hpP
    exact prime_dvd_Q_div hlam hnu (dilations_pos hd) (dilations_le hd)
      (Nat.mem_primesLE.mpr ⟨hpP, hp⟩)

theorem minus_sources_window_error_tendsto
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, minusField Y)
    (hF : ∀ᶠ Y in l, isMinusModel Y (F Y))
    (R : ℕ) (hR : 0 < R) (theta : ℝ → Fin R → ℝ) :
    Tendsto (fun Y => minusSourcesWindowError Y (1 / 2) (F Y) R (theta Y))
      l (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun Y =>
    minus_sources_window_error_nonneg Y (1 / 2) (F Y) R (theta Y))
    (minus_sources_window_error_eventually_le hl F hF R hR theta)
    ((minus_sources_error_majorant_tendsto R).mono_left hl)

/-- This error involves all positive arithmetic sources and the literal
target from LambertDigits.Digits.Laws. Its norm is taken before every class/window average.
-/
def minusSourcesPoissonError (Y : ℝ) (R : ℕ) (theta : Fin R → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    ((∑ v ∈ windowFamily (words Y (1 / 2)) (x0 Y) (ell Y) R,
      ‖fullMinusWindowChar Y (1 / 2) s v theta - LambertDigits.Digits.Laws.poissonMinus R theta‖) /
      (windowFamily (words Y (1 / 2)) (x0 Y) (ell Y) R).card)

theorem minus_sources_poisson_error_nonneg (Y : ℝ) (R : ℕ) (theta : Fin R → ℝ) :
    0 ≤ minusSourcesPoissonError Y R theta := by
  apply sum_nonneg
  intro s _
  exact mul_nonneg (initial_weight_nonneg Y s)
    (div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _))

theorem weighted_window_triangle {S W : Type*} [Fintype S]
    (V : Finset W) (p : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (a b : S → W → ℂ) (c : ℂ) :
    (∑ s, p s * ((∑ v ∈ V, ‖a s v - c‖) / V.card)) ≤
      (∑ s, p s * ((∑ v ∈ V, ‖b s v - a s v‖) / V.card)) +
      ∑ s, p s * ((∑ v ∈ V, ‖b s v - c‖) / V.card) := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [← mul_add, ← add_div, ← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (hp s)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro v _
  have ht := norm_sub_le_norm_sub_add_norm_sub (a s v) (b s v) c
  simpa only [norm_sub_rev (a s v) (b s v)] using ht

theorem minus_sources_poisson_error_le (Y : ℝ) (F : minusField Y)
    (hp : ∀ s, F.π s = initialWeight Y s) (R : ℕ) (theta : Fin R → ℝ) :
    minusSourcesPoissonError Y R theta ≤
      minusSourcesWindowError Y (1 / 2) F R theta +
      windowErrorFamily (arithToKernel F)
        (fun _ => windowFamily (words Y (1 / 2)) (x0 Y) (ell Y) R)
        (fun _ _ => 1) theta := by
  have hpp (s : Fin (Q Y)) : (arithToKernel F).π s = initialWeight Y s := hp s
  have ht := weighted_window_triangle
    (S := Fin (Q Y)) (W := Fin R → Fin (J Y (1 / 2)))
    (windowFamily (words Y (1 / 2)) (x0 Y) (ell Y) R)
    (initialWeight Y) (initial_weight_nonneg Y)
    (fun s v => fullMinusWindowChar Y (1 / 2) s v theta)
    (fun s v => (arithToKernel F).windowChar s v theta)
    (LambertDigits.Digits.Laws.poissonMinus R theta)
  simpa only [minusSourcesPoissonError, minusSourcesWindowError,
    windowErrorFamily, kernel_poisson_one_eq, hp, hpp, J, M] using ht

/-- Proposition after every arithmetic restoration, up to the
subsequent positions comparison and removal of the dilation average.
-/
theorem minus_sources_poisson_error_tendsto
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto LambertDigits.Sieve.Shared.excessMinus l (𝓝 0))
    (R : ℕ) (hR : 0 < R) (theta : ℝ → Fin R → ℝ) :
    Tendsto (fun Y => minusSourcesPoissonError Y R (theta Y)) l (𝓝 0) := by
  have hF := (minus_model_family_eventually h26).filter_mono hl
  have hrest := minus_sources_window_error_tendsto hl minusModelFamily hF R hR theta
  have hmodel := minus_model_window_from_excess h26 hBudget hProjektion hl hex R hR theta
  apply squeeze_zero' (Eventually.of_forall fun Y =>
    minus_sources_poisson_error_nonneg Y R (theta Y)) _
      (by simpa only [add_zero] using hrest.add hmodel)
  filter_upwards [hF] with Y hFY
  obtain ⟨K, hK⟩ := hFY
  apply minus_sources_poisson_error_le
  intro s
  rw [hK]
  rfl

#print axioms minus_sources_window_error_tendsto
#print axioms minus_sources_poisson_error_tendsto

end LambertDigits.Poisson.Hits
