import LambertDigits.Rates.Effective.LogLogScalars

/-! # Finite and asymptotic transfer to the triple-logarithmic rate

`cor:rate-loglog`: the effective statement retains the supplied
lower-bound constants and starting point. The asymptotic statement uses
the existing active Mertens hypothesis without strengthening it.
-/

noncomputable section
open Real Filter LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Arithmetic
open scoped Classical Topology

namespace LambertDigits.Rates.Effective

/-- A supplied explicit lower bound for the active mass, with a stated
positive coefficient, additive error and starting point. -/
structure ActiveMassLowerBound (P : Set ℕ) where
  density : ℝ
  density_pos : 0 < density
  error : ℝ
  start : ℝ
  lower_bound : ∀ X : ℝ, start ≤ X →
    density * log (log X) - error ≤ activeMass P X

/-- The literal effective threshold specialized to a supplied mass datum. -/
def ActiveMassLowerBound.rateThreshold {P : Set ℕ}
    (lower : ActiveMassLowerBound P) (mass : ℝ) : ℝ :=
  logLogScaleThreshold lower.density lower.error lower.start mass

/-- The finite scalar comparison applied to any concrete prefix estimate. -/
theorem prefix_loglog_bound_at (seq : ℕ → ℕ) (P : Set ℕ)
    {B : ℕ} {C density error start mass : ℝ}
    (hC : 0 ≤ C) (hdensity : 0 < density) (n : ℕ)
    (hn : logLogScaleThreshold density error start mass ≤ (n : ℝ))
    (hlower : density * log (log (n : ℝ)) - error ≤ activeMass P n)
    (r : ℕ) (w : Fin r → ℕ)
    (hprefix : |prefixWordFrequency seq r n w - 1 / (B : ℝ)^r| ≤
      C * wordRate (prefixNu P n) + 5 / sqrt n) :
    |prefixWordFrequency seq r n w - 1 / (B : ℝ)^r| ≤
      logLogConstant C * tripleLogRate n := by
  have hcomp := loglog_mass_and_rate_comparison_at P hdensity hn hlower
  have hmain := mul_le_mul_of_nonneg_left hcomp.2.1 hC
  unfold logLogConstant
  nlinarith [hcomp.2.2]

/-- All sufficiently massive prefix estimates transfer at the displayed
scale threshold when a lower mass estimate is supplied as explicit data. -/
theorem prefix_loglog_rate_of_lower_bound (seq : ℕ → ℕ) (P : Set ℕ)
    {B : ℕ} {C mass : ℝ} (hC : 0 ≤ C) (lower : ActiveMassLowerBound P)
    (hprefix : ∀ n : ℕ, mass ≤ activeMass P n →
      ∀ r, 0 < r → ∀ w : Fin r → ℕ, (∀ j, w j < B) →
        |prefixWordFrequency seq r n w - 1 / (B : ℝ)^r| ≤
          C * wordRate (prefixNu P n) + 5 / sqrt n)
    (n : ℕ) (hn : lower.rateThreshold mass ≤ (n : ℝ))
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |prefixWordFrequency seq r n w - 1 / (B : ℝ)^r| ≤
      logLogConstant C * tripleLogRate n := by
  have hstart : lower.start ≤ (n : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hlower := lower.lower_bound n hstart
  have hmass := (loglog_mass_and_rate_comparison_at P lower.density_pos hn hlower).1
  exact prefix_loglog_bound_at seq P hC lower.density_pos n hn hlower r w
    (hprefix n hmass r hr w hw)

/-- The existing active Mertens hypothesis yields the printed
triple-logarithmic rate asymptotically, with no supplied effective error
constant or starting point required. -/
theorem prefix_loglog_rate_of_active_mertens (seq : ℕ → ℕ) (P : Set ℕ)
    {B : ℕ} {density C : ℝ} (hdensity : 0 < density) (hC : 0 ≤ C)
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P density)
    (hprefix : ∀ᶠ n : ℕ in atTop,
      ∀ r, 0 < r → ∀ w : Fin r → ℕ, (∀ j, w j < B) →
        |prefixWordFrequency seq r n w - 1 / (B : ℝ)^r| ≤
          C * wordRate (prefixNu P n) + 5 / sqrt n) :
    ∀ᶠ n : ℕ in atTop,
      ∀ r, 0 < r → ∀ w : Fin r → ℕ, (∀ j, w j < B) →
        |prefixWordFrequency seq r n w - 1 / (B : ℝ)^r| ≤
          logLogConstant C * tripleLogRate n := by
  obtain ⟨error, _herror, hM⟩ := hM
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [hprefix, hcast.eventually hM,
    hcast.eventually_ge_atTop (logLogScaleThreshold density error 0 0)]
    with n hp hm hn
  have hlower : density * log (log (n : ℝ)) - error ≤ activeMass P n := by
    have hh := (abs_le.mp hm).1
    unfold activeMass
    linarith
  intro r hr w hw
  exact prefix_loglog_bound_at seq P hC hdensity n hn hlower r w (hp r hr w hw)

end LambertDigits.Rates.Effective
