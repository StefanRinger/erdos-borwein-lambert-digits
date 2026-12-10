import LambertDigits.Foundations.Analytic.RealActiveStatistics

/-! The literal common center satisfies the cell geometry at every real
active scale. Its value is unchanged from the real-source the corresponding statement head.
-/
namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset Filter Real LambertDigits.Normality.Divergence
open LambertDigits.Normality.Divergence.Exponential.PaperVariance
open scoped Classical Topology

/-- Paper: lem:coverage (Lemma F.18), the actual common center is nonnegative.
-/
theorem realActiveVarianceCenterNonneg {a : ℕ} (d : MStarDataDiv a) (Y : ℝ) :
    0 ≤ realActiveVarianceCenter d Y := by
  have hm : 0 ≤ realActiveVarianceMean d Y := by
    unfold realActiveVarianceMean outsideMean
    exact LambertDigits.Resonance.Geometry.Converse.APVariance.reciprocalMean_nonneg _
  unfold realActiveVarianceCenter roundedCenter
  exact Int.floor_nonneg.mpr (by linarith)

/-- Paper: lem:coverage (Lemma F.18), the genuine real-source center retains the the corresponding statement bound.
-/
theorem realActiveVarianceCenterLeSixNu {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y : ℝ in atTop, (realActiveVarianceCenter d Y : ℝ) ≤ 6 * d.activeNu Y := by
  obtain ⟨C,hC,hstats⟩ := realActiveOmittedPrimeStatistics
  filter_upwards [hstats d] with Y hY
  obtain ⟨hN,hY⟩ := hY
  exact (hY ⟨0,LambertDigits.Foundations.Entropy.framework_modulus_pos _⟩ 0 (by simp)).2.2.2.2

/-- Paper: lem:coverage (Lemma F.18), the same common center lies strictly below the true Poisson mean.
-/
theorem realActiveVarianceCenterLtWindowMass {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y : ℝ in atTop, (realActiveVarianceCenter d Y : ℝ) < d.activeWindowMass Y := by
  have hratio := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp d.activeScale_tendsto
  filter_upwards [realActiveVarianceCenterLeSixNu d, d.eventually_activeWindowMass_bounds,
    hratio.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 12)] with Y hcenter hmass hratio
  change log (d.activeScale Y) / d.activeScale Y < 1 / 12 at hratio
  have hlog := (div_lt_iff₀ (d.activeScale_pos Y)).mp hratio
  rw [d.activeNu_eq Y] at hcenter
  linarith [hmass.1]

end
end LambertDigits.Foundations.Analytic
