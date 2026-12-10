import LambertDigits.Normality.Divergence.ZeroSupportLocal
import LambertDigits.Normality.Divergence.ZeroSupportNatural
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.SupportDensityFormula

/-! # Exact support formula for the divergence class -/

noncomputable section
open Filter Finset LambertDigits.Resonance.ZeroBlocks
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence

/-- Paper: lem:zero:support (Lemma 6.1). Copied local support argument for the divergence data. -/
def finiteSupportEuler {a : ℕ} (d : MStarDataDiv a) (w : ℕ) : ℝ :=
  ∏ p ∈ w.primesLE, localSupportFactor d p

/-- Paper: lem:zero:support (Lemma 6.1). Copied local support argument for the divergence data. -/
theorem truncatedSupportDensity_euler_error {a : ℕ} (d : MStarDataDiv a)
    {w : ℕ} (hw : 0 < w) :
    |truncatedSupportDensity d w - finiteSupportEuler d w| ≤ (1 : ℝ) / w := by
  rw [truncatedSupportDensity_eq_prod, finiteSupportEuler]
  apply (abs_prod_sub_prod_le_sum w.primesLE
    (truncatedLocalSupportFactor d w) (localSupportFactor d)
    (fun p hp => ⟨truncatedLocalSupportFactor_nonneg d w p,
      truncatedLocalSupportFactor_le_one d w (Nat.prime_of_mem_primesLE hp)⟩)
    (fun p hp => ⟨(localSupportFactor_pos d (Nat.prime_of_mem_primesLE hp)).le,
      localSupportFactor_le_one d (Nat.prime_of_mem_primesLE hp)⟩)).trans
  calc
    _ ≤ ∑ p ∈ w.primesLE, ((p : ℝ)⁻¹) ^ supportExponent w p :=
      sum_le_sum (fun p hp => truncatedLocalSupportFactor_error d w (Nat.prime_of_mem_primesLE hp))
    _ = ∑ p ∈ w.primesLE, (1 : ℝ) / (p ^ supportExponent w p : ℕ) := by
      simp only [Nat.cast_pow, one_div, inv_pow]
    _ ≤ _ := supportSmallPowerMass_le hw

/-- Paper: lem:zero:support (Lemma 6.1). Copied local support argument for the divergence data. -/
def supportPrimeWindow (w : ℕ) : Finset Nat.Primes :=
  (range (w + 1)).subtype Nat.Prime

/-- Paper: lem:zero:support (Lemma 6.1). Copied local support argument for the divergence data. -/
theorem supportPrimeWindow_tendsto :
    Tendsto supportPrimeWindow atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro v w hvw p hp
    have hpv : p.val < v + 1 := mem_range.mp (mem_subtype.mp hp)
    apply mem_subtype.mpr
    exact mem_range.mpr (by omega)
  · intro p
    exact ⟨p.val, mem_subtype.mpr (mem_range.mpr (by omega))⟩

/-- Paper: lem:zero:support (Lemma 6.1). Copied local support argument for the divergence data. -/
theorem finiteSupportEuler_tendsto {a : ℕ} (d : MStarDataDiv a) :
    Tendsto (finiteSupportEuler d) atTop (𝓝 (eulerSupportDensity d)) := by
  have h := (supportEuler_hasProd d).multipliable.hasProd.comp supportPrimeWindow_tendsto
  unfold eulerSupportDensity
  convert h using 1
  funext w
  simp only [Function.comp_apply, supportPrimeWindow,
    finiteSupportEuler, Nat.primesLE, Nat.primesBelow]
  exact (prod_subtype_eq_prod_filter (s := range (w + 1))
    (p := Nat.Prime) (localSupportFactor d)).symm

/-- Paper: lem:zero:support (Lemma 6.1). Copied local support argument for the divergence data. -/
theorem truncatedSupportDensity_tendsto_euler {a : ℕ} (d : MStarDataDiv a) :
    Tendsto (truncatedSupportDensity d) atTop (𝓝 (eulerSupportDensity d)) := by
  have hbound : ∀ᶠ w : ℕ in atTop,
      |truncatedSupportDensity d w - finiteSupportEuler d w| ≤ (1 : ℝ) / w := by
    filter_upwards [eventually_ge_atTop 1] with w hw
    exact truncatedSupportDensity_euler_error d hw
  have hzero := squeeze_zero' (Eventually.of_forall (fun w =>
    abs_nonneg (truncatedSupportDensity d w - finiteSupportEuler d w)))
    hbound tendsto_one_div_atTop_nhds_zero_nat
  have hdiff : Tendsto (fun w => truncatedSupportDensity d w - finiteSupportEuler d w)
      atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa only [Real.norm_eq_abs] using hzero)
  have hsum := hdiff.add (finiteSupportEuler_tendsto d)
  simpa only [sub_add_cancel, zero_add] using hsum

/-- Paper: lem:zero:support (Lemma 6.1). Copied local support argument for the divergence data. -/
theorem supportDensity_eq_euler {a : ℕ} {g : ℕ → ℤ}
    (d : MStarDataDiv a) (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    supportDensity g = eulerSupportDensity d := by
  rw [supportDensity_congr hg]
  exact tendsto_nhds_unique (truncatedSupportDensity_tendsto d)
    (truncatedSupportDensity_tendsto_euler d)

/-- Paper: lem:zero:support (Lemma 6.1). Copied local support argument for the divergence data. -/
theorem supportProportion_tendsto_euler {a : ℕ} {g : ℕ → ℤ}
    (d : MStarDataDiv a) (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    Tendsto (supportProportion g) atTop (𝓝 (eulerSupportDensity d)) := by
  rw [← supportDensity_eq_euler d hg]
  exact supportProportion_tendsto_of_isMStar ⟨d, hg⟩

/-- Paper: lem:zero:support (Lemma 6.1). Copied local support argument for the divergence data. -/
theorem supportDensity_pos {a : ℕ} {g : ℕ → ℤ} (hg : IsMStarDiv a g) :
    0 < supportDensity g := by
  obtain ⟨d, hd⟩ := hg
  rw [supportDensity_eq_euler d hd]
  exact eulerSupportDensity_pos d

#check @finiteSupportEuler
#print axioms finiteSupportEuler
#check @truncatedSupportDensity_euler_error
#print axioms truncatedSupportDensity_euler_error
#check @supportPrimeWindow
#print axioms supportPrimeWindow
#check @supportPrimeWindow_tendsto
#print axioms supportPrimeWindow_tendsto
#check @finiteSupportEuler_tendsto
#print axioms finiteSupportEuler_tendsto
#check @truncatedSupportDensity_tendsto_euler
#print axioms truncatedSupportDensity_tendsto_euler
#check @supportDensity_eq_euler
#print axioms supportDensity_eq_euler
#check @supportProportion_tendsto_euler
#print axioms supportProportion_tendsto_euler
#check @supportDensity_pos
#print axioms supportDensity_pos

end LambertDigits.Normality.Divergence
