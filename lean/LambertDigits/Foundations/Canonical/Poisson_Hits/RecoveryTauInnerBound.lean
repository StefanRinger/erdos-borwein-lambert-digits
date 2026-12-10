import LambertDigits.Poisson.Hits.RecoveryTauInner
import LambertDigits.Foundations.Canonical.Poisson_Hits.MomentsTauKernel
import LambertDigits.Foundations.Canonical.Poisson_Hits.MarksKernel
import LambertDigits.Foundations.Canonical.Poisson_Hits.RecoveryMinusBound

/-! # The marked inner hit-count law in absolute conditional mean -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

set_option backward.isDefEq.respectTransparency false

def tauInnerErrorMajorant (R : ℕ) (Y : ℝ) : ℝ :=
  2 * TauArray.comparisonError Y + 2 * badClassMass Y + 4 * R * deletionMass Y (1 / 2)

theorem tau_inner_error_majorant_tendsto (R : ℕ) :
    Tendsto (tauInnerErrorMajorant R) atTop (𝓝 0) := by
  unfold tauInnerErrorMajorant
  have hd := deletion_mass_tendsto_half (1 / 2) (by norm_num) (by norm_num)
  simpa only [mul_zero, add_zero] using
    ((tau_comparison_error_tendsto.const_mul 2).add (badClassMass_tendsto.const_mul 2)).add
      (hd.const_mul (4 * (R : ℝ)))

theorem tau_inner_window_error_eventually_le (R : ℕ) (hR : 1 ≤ R)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, tauField Y R) (hF : ∀ᶠ Y in l, isTauModel Y R hR (F Y))
    (theta : ℝ → Fin (R * TauArray.G R) → ℝ) :
    ∀ᶠ Y in l, tauInnerWindowError Y (1 / 2) R hR (F Y) (theta Y) ≤
      tauInnerErrorMajorant R Y := by
  filter_upwards [hF, (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (nu_tendsto.eventually_ge_atTop 1).filter_mono hl,
    eventually_p_le_window_upper.filter_mono hl,
    minus_cell_incidence_pos.filter_mono hl,
    (minus_window_width_eventually R).filter_mono hl] with Y hFY hlam hnu hPU hJ hb
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  have hdsq : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
  apply tau_inner_window_error_le Y (1 / 2) R hR K _ _ hPU hJ.1 hb (theta Y)
  · intro d hd
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hd)
      ((dilations_le hd).trans hdsq)
  · intro d hd
    exact (dilations_le hd).trans (hdsq.trans (D_sq_le_P hlam hnu))

theorem tau_inner_window_error_tendsto (R : ℕ) (hR : 1 ≤ R)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, tauField Y R) (hF : ∀ᶠ Y in l, isTauModel Y R hR (F Y))
    (theta : ℝ → Fin (R * TauArray.G R) → ℝ) :
    Tendsto (fun Y => tauInnerWindowError Y (1 / 2) R hR (F Y) (theta Y))
      l (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun Y =>
    tau_inner_window_error_nonneg Y (1 / 2) R hR (F Y) (theta Y))
    (tau_inner_window_error_eventually_le R hR hl F hF theta)
    ((tau_inner_error_majorant_tendsto R).mono_left hl)

def tauInnerPoissonError (Y : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (pi : LambertDigits.Digits.Laws.MarkDensity) (theta : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    ((∑ v ∈ tauWindowFamily Y R,
      ‖fullInnerTauWindowChar Y (1 / 2) R hR s v (tauWindowTheta R theta) -
        LambertDigits.Digits.Laws.poissonTau pi R theta‖) / (tauWindowFamily Y R).card)

theorem tau_inner_poisson_error_nonneg (Y : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (pi : LambertDigits.Digits.Laws.MarkDensity) (theta : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    0 ≤ tauInnerPoissonError Y R hR pi theta := by
  apply sum_nonneg
  intro s _
  exact mul_nonneg (initial_weight_nonneg Y s)
    (div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _))

theorem tau_inner_poisson_error_le (Y : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (F : tauField Y R) (hp : ∀ s, F.π s = initialWeight Y s)
    (pi : LambertDigits.Digits.Laws.MarkDensity) (theta : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    tauInnerPoissonError Y R hR pi theta ≤
      tauInnerWindowError Y (1 / 2) R hR F (tauWindowTheta R theta) +
      windowErrorFamily (arithToKernel F) (fun _ => tauWindowFamily Y R)
        (fun _ => TauArray.target pi R) (tauWindowTheta R theta) := by
  have hpp (s : Fin (Q Y)) : (arithToKernel F).π s = initialWeight Y s := hp s
  have hpoisson (s : Fin (Q Y)) (v : Fin (R * TauArray.G R) → Fin (J Y (1 / 2) * TauArray.G R))
      (hv : v ∈ tauWindowFamily Y R) :
      (arithToKernel F).poissonKernel s v (fun _ => TauArray.target pi R)
        (tauWindowTheta R theta) = LambertDigits.Digits.Laws.poissonTau pi R theta :=
    kernel_poisson_tau_eq_image (arithToKernel F) s
      (windowFamily (words Y (1 / 2)) (x0 Y) (ell Y) R) v hv pi theta
  have he : (∑ s : Fin (Q Y), initialWeight Y s *
      ((∑ v ∈ tauWindowFamily Y R,
        ‖(arithToKernel F).windowChar s v (tauWindowTheta R theta) -
          LambertDigits.Digits.Laws.poissonTau pi R theta‖) / (tauWindowFamily Y R).card)) =
      windowErrorFamily (arithToKernel F) (fun _ => tauWindowFamily Y R)
        (fun _ => TauArray.target pi R) (tauWindowTheta R theta) := by
    unfold windowErrorFamily
    apply sum_congr rfl
    intro s _
    rw [hpp]
    congr 1
    congr 1
    apply sum_congr rfl
    intro v hv
    rw [hpoisson s v hv]
  have ht := weighted_window_triangle
    (S := Fin (Q Y)) (W := Fin (R * TauArray.G R) → Fin (J Y (1 / 2) * TauArray.G R))
    (tauWindowFamily Y R) (initialWeight Y) (initial_weight_nonneg Y)
    (fun s v => fullInnerTauWindowChar Y (1 / 2) R hR s v (tauWindowTheta R theta))
    (fun s v => (arithToKernel F).windowChar s v (tauWindowTheta R theta))
    (LambertDigits.Digits.Laws.poissonTau pi R theta)
  rw [he] at ht
  simpa only [tauInnerPoissonError, tauInnerWindowError,
    tauWindowFamily, markedWindowFamily, hp, J, M] using ht

/-- A vanishing strong model error transfers to all retained and restored
inner sources, on exactly the same scale filter. -/
theorem tau_inner_poisson_error_tendsto_of_model (R : ℕ) (hR : 1 ≤ R)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, tauField Y R) (hF : ∀ᶠ Y in l, isTauModel Y R hR (F Y))
    (pi : LambertDigits.Digits.Laws.MarkDensity) (theta : ℝ → Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ)
    (hmodell : Tendsto (fun Y => windowErrorFamily (arithToKernel (F Y))
      (fun _ => tauWindowFamily Y R) (fun _ => TauArray.target pi R)
      (tauWindowTheta R (theta Y))) l (𝓝 0)) :
    Tendsto (fun Y => tauInnerPoissonError Y R hR pi (theta Y)) l (𝓝 0) := by
  have hrest := tau_inner_window_error_tendsto R hR hl F hF
    (fun Y => tauWindowTheta R (theta Y))
  apply squeeze_zero' (Eventually.of_forall fun Y =>
    tau_inner_poisson_error_nonneg Y R hR pi (theta Y)) _
      (by simpa only [add_zero] using hrest.add hmodell)
  filter_upwards [hF] with Y hFY
  obtain ⟨K, hK⟩ := hFY
  apply tau_inner_poisson_error_le
  intro s
  rw [hK]
  rfl

/-- Closed arithmetic inner-window endpoint from the positive marked
collision excess, without any separate moment or pair hypothesis. -/
theorem tau_inner_poisson_error_tendsto
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (R : ℕ) (hR : 1 ≤ R) {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (LambertDigits.Sieve.Shared.excessTau LambertDigits.Digits.Laws.elementaryMarkDensity R) l (𝓝 0))
    (theta : ℝ → Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    Tendsto (fun Y => tauInnerPoissonError Y R hR
      LambertDigits.Digits.Laws.elementaryMarkDensity (theta Y)) l (𝓝 0) :=
  tau_inner_poisson_error_tendsto_of_model R hR hl
    (fun Y => tauModelFamily Y R hR)
    ((tau_model_family_eventually h26 R hR).filter_mono hl)
    LambertDigits.Digits.Laws.elementaryMarkDensity theta
    (tau_model_window_from_excess h26 hBudget hProjektion R hR hl hex
      (fun Y => tauWindowTheta R (theta Y)))

#print axioms tau_inner_window_error_tendsto
#print axioms tau_inner_poisson_error_tendsto_of_model
#print axioms tau_inner_poisson_error_tendsto

end LambertDigits.Poisson.Hits
