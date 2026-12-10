/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.Correlation.Interface.PartiallyActive
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ScaleGeometry

/-!
# Choice of the auxiliary scale for partially active data

The density enters only the exponential scale. The distance criterion and
the eventual final multiplicative constant remain absolute.
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface Filter
open scoped Topology

noncomputable section

/-- Paper: thm:AS (Theorem E.1), auxiliary exponent from dκ=κ/8. -/
def partialScaleExponent (κ : ℝ) : ℝ := κ / 192

/-- Paper: thm:AS (Theorem E.1), positivity of the auxiliary exponent. -/
theorem partialScaleExponent_pos {κ : ℝ} (hκ : 0 < κ) :
    0 < partialScaleExponent κ := by
  unfold partialScaleExponent
  positivity

/-- Paper: as:half-cutoff (Lemma E.13), exact distance budget for E.12. -/
theorem partialScale_distance_budget (κ X : ℝ) :
    24 * Real.log (siScale (partialScaleExponent κ) X) =
      (κ / 8) * Real.sqrt (lam X) := by
  rw [siScale, Real.log_exp]
  unfold partialScaleExponent
  ring

/-- Paper: thm:AS (Theorem E.1), all numerical conditions hold eventually
with the threshold after the density and the absolute criterion parameters. -/
theorem partialScale_eventually {κ : ℝ} (hκ : 0 < κ)
    (A₀ : ℕ) (L₀ : ℝ) :
    ∀ᶠ X : ℝ in atTop,
      L₀ ≤ siScale (partialScaleExponent κ) X ∧
      ShortIntervalRange X (siScale (partialScaleExponent κ) X) ∧
      (siScale (partialScaleExponent κ) X) ^ A₀ ≤ Real.log X / 3 := by
  have hb := partialScaleExponent_pos hκ
  filter_upwards [(tendsto_siScale hb).eventually (eventually_ge_atTop L₀),
    shortIntervalRange_eventually hb,
    siScale_power_le_third_log (partialScaleExponent κ) (A₀ : ℝ)]
    with X hL hgeom hscale
  exact ⟨hL, hgeom, by simpa only [Real.rpow_natCast] using hscale⟩

/-- Paper: prop:AS-distance (Proposition E.12), restricting the twist
modulus range and lowering the required distance preserves the input. -/
theorem distanceLowerBound_mono {g : ℕ → ℂ} {R Q Q' M M' : ℝ}
    (hd : DistanceLowerBound g R Q M) (hQ : Q' ≤ Q) (hM : M' ≤ M) :
    DistanceLowerBound g R Q' M' := by
  intro q hq hqQ χ t ht
  exact hM.trans (hd q hq (hqQ.trans hQ) χ t ht)

/-- Paper: thm:AS (Theorem E.1), the half-cutoff distance pays for the
free criterion at the chosen scale. -/
theorem partialDistance_at_scale {κ X : ℝ} {g : ℕ → ℂ}
    (hgeom : ShortIntervalRange X (siScale (partialScaleExponent κ) X))
    (hd : DistanceLowerBound g (X ^ (2 : ℕ))
      (Real.log X ^ (1 / 125 : ℝ)) ((κ / 8) * Real.sqrt (lam X))) :
    DistanceLowerBound g (X ^ (2 : ℕ))
      ((2 * siScale (partialScaleExponent κ) X) ^ (5 : ℕ))
      (24 * Real.log (siScale (partialScaleExponent κ) X)) := by
  apply distanceLowerBound_mono hd hgeom.modulus_upper
  exact le_of_eq (partialScale_distance_budget κ X)

#check @partialScale_eventually
#print axioms partialScale_eventually
#print axioms partialDistance_at_scale

end
end LambertDigits.Correlation.Construction
