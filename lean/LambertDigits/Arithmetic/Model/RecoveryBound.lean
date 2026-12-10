import LambertDigits.Arithmetic.Model.RecoveryFinite
import LambertDigits.Arithmetic.Model.ModelAssumptions

/-! # All restoration costs vanish for fixed η

The five concrete error quantities are placed under a common threshold before
the position comparison. No arithmetic cost contract remains in the theorem
statement. It holds for every actual coupling.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Arithmetic.Model

open PaperParameter PaperArray

theorem restoration_cost : restorationCost := by
  intro η hη hη4 ε hε
  have hε5 : 0 < ε / 5 := by positivity
  obtain ⟨Ya, ha⟩ := outside_mean_threshold (ε / 5) hε5
  obtain ⟨Yk, _, hk⟩ := coupling_error_threshold (ε / 5) hε5
  obtain ⟨Yb, _, hb⟩ := bad_class_mass_threshold (ε / 5) hε5
  obtain ⟨Yr, _, hr⟩ := remainder_cap_mass_threshold (ε / 5) hε5
  obtain ⟨Yd, hd⟩ := deletion_mass_threshold η hη hη4.le (ε / 5) hε5
  have hready : ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        (kernelField Y η (goodClass Y) K).empty ≤
          arithCellMean emptyIndicator Y η + ε := by
    filter_upwards [eventually_ge_atTop Ya, eventually_ge_atTop Yk,
      eventually_ge_atTop Yb, eventually_ge_atTop Yr, eventually_ge_atTop Yd,
      lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
      eventually_p_le_window_upper] with Y hYa hYk hYb hYr hYd hlam hnu hPU
    intro K
    have hdsq : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
    have hdQ : ∀ d ∈ words Y η, d ∣ Q Y := by
      intro d hword
      exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hword)
        ((dilations_le hword).trans hdsq)
    have hdP : ∀ d ∈ words Y η, d ≤ P Y := by
      intro d hword
      exact (dilations_le hword).trans (hdsq.trans (D_sq_le_P hlam hnu))
    have hcover : ∀ d ∈ words Y η, ∀ p : ℕ,
        p.Prime → p ≤ P Y → p ∣ Q Y / d := by
      intro d hword p hp hpP
      exact prime_dvd_Q_div hlam hnu (dilations_pos hword)
        (dilations_le hword) (Nat.mem_primesLE.mpr ⟨hpP, hp⟩)
    have hfinite := recovery_finite Y η K hdQ hdP hcover hPU
    have haY := ha Y hYa η hη hη4.le
    have hkY := hk Y hYk
    have hbY := hb Y hYb
    have hrY := hr Y hYr
    have hdY := hd Y hYd
    linarith
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp hready
  exact ⟨max 1 Y0, le_max_left _ _, fun Y hY => hY0 Y ((le_max_right _ _).trans hY)⟩

#print axioms restoration_cost

end LambertDigits.Arithmetic.Model
