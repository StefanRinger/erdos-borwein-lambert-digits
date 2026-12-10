import LambertDigits.Foundations.Canonical.Poisson_Hits.MarksPairs

/-! # The marked pair hypothesis on exactly the prescribed scale filter -/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- The concrete τ pair transfer eventually holds for every model coupling,
under all the original class and dilation weights. -/
theorem tau_pair_transfer_eventually (R : ℕ) (hR : 1 ≤ R) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      (TauArray.kernelField Y (1 / 2) R hR (goodClass Y) K).Ptwo / I Y (1 / 2) ≤
        tauSourcesPairMajorant R Y := by
  filter_upwards [minus_cell_incidence_pos, eventually_four_Q_le_N,
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
    eventually_p_le_window_upper] with Y hJI hN hlam hnu hPU
  intro K
  have hdsq : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
  have hdQ : ∀ d ∈ words Y (1 / 2), d ∣ Q Y := by
    intro d hw
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hw)
      ((dilations_le hw).trans hdsq)
  have hdP : ∀ d ∈ words Y (1 / 2), d ≤ P Y := by
    intro d hw
    exact (dilations_le hw).trans (hdsq.trans (D_sq_le_P hlam hnu))
  exact TauArray.kernel_field_ptwo_transfer_normalized Y R hR K hJI.2 hN hdQ hdP hPU

theorem tau_model_pair_transfer_eventually (R : ℕ) (hR : 1 ≤ R)
    {l : Filter ℝ} (hl : l ≤ atTop) (F : ∀ Y, tauField Y R)
    (hF : ∀ᶠ Y in l, isTauModel Y R hR (F Y)) :
    ∀ᶠ Y in l, (F Y).Ptwo / I Y (1 / 2) ≤ tauSourcesPairMajorant R Y := by
  filter_upwards [hF, (tau_pair_transfer_eventually R hR).filter_mono hl] with Y hFY hpair
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  exact hpair K

/-- Positive excess in the full mean gives the actual pair hypothesis of
the marked window core, without a new assumption. -/
theorem tau_model_positive_pair_error (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ) (hR : 1 ≤ R)
    {l : Filter ℝ} (hl : l ≤ atTop) (F : ∀ Y, tauField Y R)
    (hF : ∀ᶠ Y in l, isTauModel Y R hR (F Y))
    (hex : Tendsto (LambertDigits.Sieve.Shared.excessTau π R) l (𝓝 0)) :
    Tendsto (fun Y => max 0
      (((F Y).Ptwo - (F Y).qTarget (fun _ => TauArray.target π R)) /
        (J Y (1 / 2) * TauArray.G R : ℕ))) l (𝓝 0) :=
  tau_positive_pair_error hl π R F
    (tau_model_pair_transfer_eventually R hR hl F hF) hex

#print axioms tau_pair_transfer_eventually
#print axioms tau_model_positive_pair_error

end LambertDigits.Poisson.Hits
