import LambertDigits.Resonance.ZeroBlocks.SupportDensityArithmetic

/-!
# Existence of the natural support density

The periodic approximations alone prove existence. The Euler-product
identification can then use uniqueness of this limit; it is not needed
as an assumption here.
-/

noncomputable section
open Filter Finset
open scoped Topology

namespace LambertDigits.Resonance.ZeroBlocks

theorem two_div_nat_tendsto_zero :
    Tendsto (fun w : ℕ => (2 : ℝ) / w) atTop (𝓝 0) := by
  simpa only [mul_one_div, mul_zero] using
    tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 : ℝ)

theorem exceptional_primes_eventually_below {a : ℕ} (d : MStarData a) :
    ∀ᶠ w : ℕ in atTop, ∀ p ∈ d.S₀, p ≤ w := by
  filter_upwards [eventually_ge_atTop (d.S₀.sup id)] with w hw
  intro p hp
  exact (Finset.le_sup (f := id) hp).trans hw

/-- Existence of the genuine natural density for every sequence in M_a*. -/
theorem supportProportion_tendsto_of_isMStar {a : ℕ} {g : ℕ → ℤ}
    (hg : IsMStar a g) :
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

/-- The exact paper error bound between the periodic mean D_w and the
actual natural density, before its Euler-product evaluation. -/
theorem supportDensity_truncated_error {a : ℕ} (d : MStarData a)
    {w : ℕ} (hw : 0 < w) (hS : ∀ p ∈ d.S₀, p ≤ w) :
    |supportDensity d.coeff - truncatedSupportDensity d w| ≤ 2 / (w : ℝ) := by
  have hactual := supportProportion_tendsto_of_isMStar
    (show IsMStar a d.coeff from ⟨d, fun _ _ => rfl⟩)
  have hlim := (hactual.sub (truncatedSupportProportion_tendsto d w)).abs
  apply le_of_tendsto hlim
  exact Eventually.of_forall (fun _ =>
    supportProportion_truncated_error d (fun _ _ => rfl) hw hS)

theorem truncatedSupportDensity_tendsto {a : ℕ} (d : MStarData a) :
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

#print axioms supportProportion_tendsto_of_isMStar
#print axioms supportDensity_truncated_error

end LambertDigits.Resonance.ZeroBlocks
