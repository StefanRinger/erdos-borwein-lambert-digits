import LambertDigits.Poisson.Hits.WindowMinusMean
import LambertDigits.Poisson.Hits.WindowAdapter

/-!
# Vanishing absolute restoration error for minus windows

The finite cost comparison transfers to arbitrary scale filters
below `atTop`. Bounded tests may depend on the scale; only their
norm bound must be uniformly one.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

theorem deletion_mass_tendsto_half (eta : ℝ) (heta0 : 0 < eta)
    (heta : eta ≤ 1 / 2) :
    Tendsto (fun Y => deletionMass Y eta) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall (fun Y => ha.trans_le (deletionMass_nonneg Y eta))
  · intro b hb
    obtain ⟨Y0, hY0⟩ := deletion_mass_threshold_half eta heta0 heta (b / 2) (by linarith)
    filter_upwards [eventually_ge_atTop Y0] with Y hY
    exact (hY0 Y hY).trans_lt (by linarith)

theorem minus_deletion_majorant_tendsto (eta : ℝ) (heta0 : 0 < eta)
    (heta : eta ≤ 1 / 2) (R : ℕ) :
    Tendsto (fun Y => 2 * badClassMass Y + 4 * R * deletionMass Y eta)
      atTop (𝓝 0) := by
  simpa using (badClassMass_tendsto.const_mul 2).add
    ((deletion_mass_tendsto_half eta heta0 heta).const_mul (4 * (R : ℝ)))

/-- Absolute, samplewise restoration tends to zero on the original scale
filter. No arithmetic kernel contract is used here. -/
theorem minus_deletion_mean_tendsto (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (eta : ℝ) (heta0 : 0 < eta) (heta : eta ≤ 1 / 2)
    (R : ℕ) (hR : 0 < R)
    (Psi : ℝ → (Fin R → ℕ) → ℂ) (hPsi : ∀ Y v, ‖Psi Y v‖ ≤ 1) :
    Tendsto (fun Y => minusDeletionMean Y eta R (Psi Y)) l (𝓝 0) := by
  obtain ⟨Y0, _, hY0⟩ := h26
  apply squeeze_zero' _ _ ((minus_deletion_majorant_tendsto eta heta0 heta R).mono_left hl)
  · exact Eventually.of_forall (fun Y => minus_deletion_mean_nonneg Y eta R (Psi Y))
  · filter_upwards [(eventually_ge_atTop Y0).filter_mono hl,
      eventually_x0_lt_ell.filter_mono hl,
      (minus_window_width_eventually R).filter_mono hl] with Y hY hx hb
    exact minus_deletion_mean_le Y eta R hR
      (J_pos Y heta0 (by linarith) hx) hb
      (fun s => Classical.choice (hY0 Y hY s)) (Psi Y) (hPsi Y)

#print axioms deletion_mass_tendsto_half
#print axioms minus_deletion_mean_tendsto

end LambertDigits.Poisson.Hits
