import LambertDigits.NumberFields.Galois.ResonanceWindowJensen

/-! # Arbitrary scale filters for the actual phase sampling -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical Topology
namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.NumberFields.Galois LambertDigits.NumberFields.Galois.WindowJensen LambertDigits.NumberFields.Galois.PartiallyActiveWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The original phase-Jensen estimate and absolute undilation preserve
any prescribed scale filter below atTop. -/
theorem phaseScaleOfError {q : ℕ} (hq : 0 < q) (C H : ℕ)
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (z : Fin q → ℂ)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (herror : Tendsto (fun Y => error hq C Y H f z) l (𝓝 0))
    (ψ : Fin q) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean (phaseTest q ψ.val f)) l
      (𝓝 (z ψ / (q : ℂ))) := by
  have he : Tendsto (fun Y => centeredSourceError C Y H
      (phaseTest q ψ.val f) (z ψ / (q : ℂ))) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun Y => centeredSourceError_nonneg _ _ _ _ _)
      _ herror
    obtain ⟨Y₀, hY₀⟩ := dvd_q_threshold
    filter_upwards [(initial_phase_mean_eventually hq).filter_mono hl,
      (fixedPeriod_dvd_quotient_eventually q hq).filter_mono hl,
      (eventually_ge_atTop Y₀).filter_mono hl,
      (LambertDigits.Additive.Model.TameModel.poisson_window_width_eventually C (2 * H + 1)).filter_mono hl]
      with Y hphase hperiod hY hwide
    apply centeredSourceError_le hq C Y H (by omega) hphase _ _ f z ψ
    · intro a ha
      apply hY₀ Y hY a (dilations_pos ha)
      have haD := dilations_le ha
      have hD := D_pos Y
      nlinarith
    · intro a ha
      exact hperiod a (dilations_pos ha) (dilations_le ha)
  have hh := centered_dilatations_error_tendsto C H _
    (phaseTest_norm_le q ψ.val f hf) _ hl he
  have hk := LambertDigits.Probability.dilation_absolute_limit
    (phaseTest q ψ.val f) (phaseTest_norm_le q ψ.val f hf)
    (fun Y : ℝ => Y) D (z ψ / (q : ℂ))
    (tendsto_id.mono_left hl) (Eventually.of_forall D_pos) hh
  apply hk.congr'
  filter_upwards [(eventually_ge_atTop (0 : ℝ)).filter_mono hl] with Y hY
  exact kernel_scales_mean_eq_digits _ hY

end LambertDigits.Pairs.Arithmetic
#print axioms LambertDigits.Pairs.Arithmetic.phaseScaleOfError
