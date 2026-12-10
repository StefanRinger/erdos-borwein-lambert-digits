import LambertDigits.Pisot.Rates.LogLogScalars

/-! # The active Mertens transfer for the Pisot reference law

`thm:rate-pisot`: the transfer accepts the actual reference mass
of every word and preserves uniformity over all positive lengths.
-/

noncomputable section
open Real Filter LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Pisot LambertDigits.Rates.Effective
open scoped Classical Topology

namespace LambertDigits.Pisot.Rates

/-- A finite scalar comparison with an arbitrary reference probability. -/
theorem prefix_pisot_loglog_bound_at (seq : ℕ → ℕ) (P : Set ℕ)
    {C density error start mass : ℝ} (hC : 0 ≤ C) (hdensity : 0 < density)
    (n : ℕ) (hn : pisotLogLogScaleThreshold density error start mass ≤ (n : ℝ))
    (hlower : density * log (log (n : ℝ)) - error ≤ activeMass P n)
    (r : ℕ) (w : Fin r → ℕ) (reference : ℝ)
    (hprefix : |prefixWordFrequency seq r n w - reference| ≤
      C * pisotWordRate (prefixNu P n) + 5 / sqrt n) :
    |prefixWordFrequency seq r n w - reference| ≤
      pisotLogLogConstant C * pisotTripleLogRate n := by
  have hcomp := pisot_loglog_mass_and_rate_comparison_at P hdensity hn hlower
  have hmain := mul_le_mul_of_nonneg_left hcomp.2.1 hC
  unfold pisotLogLogConstant
  nlinarith [hcomp.2.2]

/-- Positive active Mertens density gives the printed triple- and
fourth-logarithm rate, with no supplied effective error estimate. -/
theorem prefix_pisot_loglog_rate_of_active_mertens (seq : ℕ → ℕ)
    (reference : ∀ r : ℕ, (Fin r → ℕ) → ℝ) (P : Set ℕ)
    {density C : ℝ} (hdensity : 0 < density) (hC : 0 ≤ C)
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P density)
    (hprefix : ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
      |prefixWordFrequency seq r n w - reference r w| ≤
        C * pisotWordRate (prefixNu P n) + 5 / sqrt n) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
      |prefixWordFrequency seq r n w - reference r w| ≤
        pisotLogLogConstant C * pisotTripleLogRate n := by
  obtain ⟨error, _herror, hM⟩ := hM
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [hprefix, hcast.eventually hM,
    hcast.eventually_ge_atTop (pisotLogLogScaleThreshold density error 0 0)]
    with n hp hm hn
  have hlower : density * log (log (n : ℝ)) - error ≤ activeMass P n := by
    have hh := (abs_le.mp hm).1
    unfold activeMass
    linarith
  intro r hr w
  exact prefix_pisot_loglog_bound_at seq P hC hdensity n hn hlower r w
    (reference r w) (hp r hr w)

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.prefix_pisot_loglog_bound_at
#print axioms LambertDigits.Pisot.Rates.prefix_pisot_loglog_rate_of_active_mertens
