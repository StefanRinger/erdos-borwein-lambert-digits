import LambertDigits.Pairs.FixedGap.GoodEvent
import LambertDigits.Pairs.FixedGap.ExceptionRates

/-! # The uniform two-site bad mass β_W ≤ 14 λ⁻⁵ -/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap

/-- Paper: lem:sg-progressions (Lemma C.2), the complete actual
one-site bad mass has a uniform λ⁻⁵ bound. -/
theorem badSiteMassEventually (h : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ W s : ℕ, 0 < W → W ∣ modelPeriod u →
      (W : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ 25 →
      (W : ℝ) / u * ((badSite u W s h).card : ℝ) ≤
        7 / LambertDigits.Correlation.Interface.lam u ^ 5 := by
  filter_upwards [capExceptionRateEventually, squareExceptionRateEventually h,
    outsideOmegaExceptionMassEventually h, eventually_gt_atTop (0 : ℝ)]
      with u hcap hsquare hout hu
  intro W s hW hWQ hWbound
  have hc : ((badSite u W s h).card : ℝ) ≤
      (squareException u W s h).card + (capException u W s h).card +
        (outsideOmegaException u W s h).card := by exact_mod_cast badSiteCardLe u W s h
  have hcap' := (capExceptionMassLeSum hu W s h).trans (hcap W s h hW hWbound)
  have hout' : (W : ℝ) / u * ((outsideOmegaException u W s h).card : ℝ) ≤
      1 / LambertDigits.Correlation.Interface.lam u ^ 5 := by simpa only [one_div] using hout W s hWbound
  calc
    _ ≤ (W : ℝ) / u * ((squareException u W s h).card +
        (capException u W s h).card + (outsideOmegaException u W s h).card) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (W : ℝ) / u * (squareException u W s h).card +
        (W : ℝ) / u * (capException u W s h).card +
        (W : ℝ) / u * (outsideOmegaException u W s h).card := by ring
    _ ≤ (2 / LambertDigits.Correlation.Interface.lam u ^ 5) + (4 / LambertDigits.Correlation.Interface.lam u ^ 5) +
        (1 / LambertDigits.Correlation.Interface.lam u ^ 5) :=
      add_le_add (add_le_add (hsquare W s hW hWQ hWbound) hcap') hout'
    _ = _ := by ring

/-- Paper: lem:sg-progressions (Lemma C.2), the actual two-site
good event has uniform bad mass β_W≤14λ⁻⁵. Both sites share the same
event before the unconditioned Poisson coupling is applied. -/
theorem badSourceMassEventually (b : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ W s : ℕ, 0 < W → W ∣ modelPeriod u →
      (W : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ 25 →
      (W : ℝ) / u * ((badSource u W s b).card : ℝ) ≤
        14 / LambertDigits.Correlation.Interface.lam u ^ 5 := by
  filter_upwards [badSiteMassEventually 0, badSiteMassEventually b,
    eventually_gt_atTop (0 : ℝ)] with u hzero hb hu
  intro W s hW hWQ hWbound
  have hc : ((badSource u W s b).card : ℝ) ≤
      (badSite u W s 0).card + (badSite u W s b).card := by
    exact_mod_cast badSourceCardLe u W s b
  calc
    _ ≤ (W : ℝ) / u * ((badSite u W s 0).card + (badSite u W s b).card) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (W : ℝ) / u * (badSite u W s 0).card +
        (W : ℝ) / u * (badSite u W s b).card := by ring
    _ ≤ 7 / LambertDigits.Correlation.Interface.lam u ^ 5 + 7 / LambertDigits.Correlation.Interface.lam u ^ 5 :=
      add_le_add (hzero W s hW hWQ hWbound) (hb W s hW hWQ hWbound)
    _ = _ := by ring

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.badSourceMassEventually
