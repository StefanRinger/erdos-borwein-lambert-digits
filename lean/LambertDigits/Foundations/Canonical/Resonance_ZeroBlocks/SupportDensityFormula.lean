import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.SupportDensityLocal
import LambertDigits.Resonance.ZeroBlocks.SupportNaturalDensity

/-!
# The genuine support density equals the Euler product

The exact periodic CRT means are uniformly close to their finite Euler
products. Their natural-density limit and their Euler-product limit are
therefore the same. This closes the representation-independent definition
of delta against the formula in `lem:zero:support`.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Resonance.ZeroBlocks

theorem abs_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1)
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ 1) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  revert hf hg
  induction s using Finset.induction_on with
  | empty => intros; simp
  | @insert i s hi ih =>
    intro hf hg
    have hfi := hf i (mem_insert_self i s)
    have hgi := hg i (mem_insert_self i s)
    have hfs : ∀ j ∈ s, 0 ≤ f j ∧ f j ≤ 1 := fun j hj => hf j (mem_insert_of_mem hj)
    have hgs : ∀ j ∈ s, 0 ≤ g j ∧ g j ≤ 1 := fun j hj => hg j (mem_insert_of_mem hj)
    have hG0 : 0 ≤ ∏ j ∈ s, g j := prod_nonneg (fun j hj => (hgs j hj).1)
    have hG1 : (∏ j ∈ s, g j) ≤ 1 :=
      prod_le_one₀ (fun j hj => (hgs j hj).1) (fun j hj => (hgs j hj).2)
    have hS0 : 0 ≤ ∑ j ∈ s, |f j - g j| := sum_nonneg (fun j hj => abs_nonneg _)
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have heq : f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
        f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) +
          (f i - g i) * (∏ j ∈ s, g j) := by ring
    rw [heq]
    calc
      _ ≤ |f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j)| +
          |(f i - g i) * (∏ j ∈ s, g j)| := abs_add_le _ _
      _ = f i * |(∏ j ∈ s, f j) - ∏ j ∈ s, g j| +
          |f i - g i| * (∏ j ∈ s, g j) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hfi.1, abs_of_nonneg hG0]
      _ ≤ (∑ j ∈ s, |f j - g j|) + |f i - g i| := by
        apply add_le_add
        · exact (mul_le_mul_of_nonneg_left (ih hfs hgs) hfi.1).trans
            (mul_le_of_le_one_left hS0 hfi.2)
        · exact mul_le_of_le_one_right (abs_nonneg _) hG1
      _ = _ := add_comm _ _

/-- A finite product over the actual primes up to w. -/
def finiteSupportEuler {a : ℕ} (d : MStarData a) (w : ℕ) : ℝ :=
  ∏ p ∈ w.primesLE, localSupportFactor d p

theorem truncatedSupportDensity_euler_error {a : ℕ} (d : MStarData a)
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

private def supportPrimeWindow (w : ℕ) : Finset Nat.Primes :=
  (range (w + 1)).subtype Nat.Prime

private theorem supportPrimeWindow_tendsto :
    Tendsto supportPrimeWindow atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro v w hvw p hp
    have hpv : p.val < v + 1 := mem_range.mp (mem_subtype.mp hp)
    apply mem_subtype.mpr
    exact mem_range.mpr (by omega)
  · intro p
    exact ⟨p.val, mem_subtype.mpr (mem_range.mpr (by omega))⟩

/-- Ordinary finite-prime Euler products exhaust the convergent prime product. -/
theorem finiteSupportEuler_tendsto {a : ℕ} (d : MStarData a) :
    Tendsto (finiteSupportEuler d) atTop (𝓝 (eulerSupportDensity d)) := by
  have h := (supportEuler_hasProd d).multipliable.hasProd.comp supportPrimeWindow_tendsto
  unfold eulerSupportDensity
  convert h using 1
  funext w
  simp only [Function.comp_apply, supportPrimeWindow,
    finiteSupportEuler, Nat.primesLE, Nat.primesBelow]
  exact (prod_subtype_eq_prod_filter (s := range (w + 1))
    (p := Nat.Prime) (localSupportFactor d)).symm

/-- The periodic means converge to the same Euler product as their uniformly
close finite local factors. -/
theorem truncatedSupportDensity_tendsto_euler {a : ℕ} (d : MStarData a) :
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

/-- `lem:zero:support`: the actual lower density is its representation's
positive convergent Euler product. No density formula is assumed. -/
theorem supportDensity_eq_euler {a : ℕ} {g : ℕ → ℤ}
    (d : MStarData a) (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    supportDensity g = eulerSupportDensity d := by
  rw [supportDensity_congr hg]
  exact tendsto_nhds_unique (truncatedSupportDensity_tendsto d)
    (truncatedSupportDensity_tendsto_euler d)

/-- The actual support proportions converge to the formula printed in the paper. -/
theorem supportProportion_tendsto_euler {a : ℕ} {g : ℕ → ℤ}
    (d : MStarData a) (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    Tendsto (supportProportion g) atTop (𝓝 (eulerSupportDensity d)) := by
  rw [← supportDensity_eq_euler d hg]
  exact supportProportion_tendsto_of_isMStar ⟨d, hg⟩

theorem supportDensity_pos {a : ℕ} {g : ℕ → ℤ} (hg : IsMStar a g) :
    0 < supportDensity g := by
  obtain ⟨d, hd⟩ := hg
  rw [supportDensity_eq_euler d hd]
  exact eulerSupportDensity_pos d

#print axioms supportDensity_eq_euler
#print axioms supportProportion_tendsto_euler
#print axioms supportDensity_pos

end LambertDigits.Resonance.ZeroBlocks
