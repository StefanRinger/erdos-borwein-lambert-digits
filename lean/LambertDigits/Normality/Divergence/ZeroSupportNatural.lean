import LambertDigits.Normality.Divergence.ZeroSupportArithmetic
import LambertDigits.Resonance.ZeroBlocks.SupportNaturalDensity

/-! # The actual support density for the divergence data -/

noncomputable section
open Filter Finset LambertDigits.Resonance.ZeroBlocks
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem exceptional_primes_eventually_below {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ w : ℕ in atTop, ∀ p ∈ d.S₀, p ≤ w := by
  filter_upwards [eventually_ge_atTop (d.S₀.sup id)] with w hw
  intro p hp
  exact (Finset.le_sup (f := id) hp).trans hw

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem supportProportion_tendsto_of_isMStar {a : ℕ} {g : ℕ → ℤ}
    (hg : IsMStarDiv a g) :
    Tendsto (supportProportion g) atTop (𝓝 (supportDensity g)) := by
  obtain ⟨d, hd⟩ := hg
  change Tendsto (supportProportion g) atTop
    (𝓝 (Filter.liminf (supportProportion g) atTop))
  apply tendsto_liminf_of_approximate_limits
    (supportProportion g) (truncatedSupportProportion d)
    (truncatedSupportDensity d) (fun w : ℕ => (2 : ℝ) / w)
    (isBoundedUnder_of ⟨0, supportProportion_nonneg g⟩)
    (isCoboundedUnder_ge_of_le atTop (supportProportion_le_one g))
    two_div_nat_tendsto_zero (truncatedSupportProportion_tendsto d)
  filter_upwards [eventually_ge_atTop 1, exceptional_primes_eventually_below d] with w hw hS
  exact Eventually.of_forall (fun _ => supportProportion_truncated_error d hd hw hS)

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem supportDensity_truncated_error {a : ℕ} (d : MStarDataDiv a)
    {w : ℕ} (hw : 0 < w) (hS : ∀ p ∈ d.S₀, p ≤ w) :
    |supportDensity d.coeff - truncatedSupportDensity d w| ≤ 2 / (w : ℝ) := by
  have hactual := supportProportion_tendsto_of_isMStar
    (show IsMStarDiv a d.coeff from ⟨d, fun _ _ => rfl⟩)
  have hlim := (hactual.sub (truncatedSupportProportion_tendsto d w)).abs
  apply le_of_tendsto hlim
  exact Eventually.of_forall (fun _ =>
    supportProportion_truncated_error d (fun _ _ => rfl) hw hS)

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem truncatedSupportDensity_tendsto {a : ℕ} (d : MStarDataDiv a) :
    Tendsto (truncatedSupportDensity d) atTop (𝓝 (supportDensity d.coeff)) := by
  have hbound : ∀ᶠ w : ℕ in atTop,
      |truncatedSupportDensity d w - supportDensity d.coeff| ≤ 2 / (w : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, exceptional_primes_eventually_below d] with w hw hS
    rw [abs_sub_comm]
    exact supportDensity_truncated_error d hw hS
  have hzero := squeeze_zero' (Eventually.of_forall (fun w =>
    abs_nonneg (truncatedSupportDensity d w - supportDensity d.coeff)))
    hbound two_div_nat_tendsto_zero
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using hzero

#check @exceptional_primes_eventually_below
#print axioms exceptional_primes_eventually_below
#check @supportProportion_tendsto_of_isMStar
#print axioms supportProportion_tendsto_of_isMStar
#check @supportDensity_truncated_error
#print axioms supportDensity_truncated_error
#check @truncatedSupportDensity_tendsto
#print axioms truncatedSupportDensity_tendsto

end LambertDigits.Normality.Divergence
