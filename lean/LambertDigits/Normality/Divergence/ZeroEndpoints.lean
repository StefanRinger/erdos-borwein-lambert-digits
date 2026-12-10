import LambertDigits.Normality.Divergence.ZeroApproximation
import LambertDigits.Normality.Divergence.ZeroSupportFormula
import LambertDigits.Resonance.ZeroBlocks.Exponential
import LambertDigits.Resonance.ZeroBlocks.Normality
import LambertDigits.Resonance.ZeroBlocks.RealScales

/-! # Resonant zero blocks for the divergence coefficient class -/

noncomputable section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence
open LambertDigits.Resonance.ZeroBlocks

/-- Paper: thm:zero (Theorem 6.2). Natural dyadic scales, with one common
length threshold for signed and nonnegative coefficients. -/
theorem theoremZero_nat {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    {g : ℕ → ℤ} (hg : IsMStarDiv (c ^ r) g) {ε : ℝ} (hε : 0 < ε) :
    ∃ Lε : ℕ, ∀ L : ℕ, Lε ≤ L →
      Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
        lowerFrequency (zeroEvent (c ^ t) (seriesValue (c ^ t) g) L) ∧
      ((∀ n : ℕ, 0 < n → 0 ≤ g n) →
        Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
          lowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) g) L)) := by
  obtain ⟨A, hA, err, herr, hbound⟩ := zeroApproximation c r t hc hr ht g hg ε hε
  have htwo := eventual_exp_lower_of_relative_error hε hA err
    (fun L => lowerFrequency (zeroEvent (c ^ t) (seriesValue (c ^ t) g) L))
    herr (hbound.mono fun L hL => hL.1)
  have hone : ∀ᶠ L : ℕ in atTop,
      (∀ n : ℕ, 0 < n → 0 ≤ g n) →
        Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
          lowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) g) L) := by
    by_cases hg0 : ∀ n : ℕ, 0 < n → 0 ≤ g n
    · have hh := eventual_exp_lower_of_relative_error hε hA err
        (fun L => lowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) g) L))
        herr (hbound.mono fun L hL => hL.2 hg0)
      exact hh.mono fun L hL _ => hL
    · exact Eventually.of_forall (fun L hn => (hg0 hn).elim)
  exact Filter.eventually_atTop.mp (htwo.and hone)
/-- Paper: thm:zero (Theorem 6.2). Exact conclusion for the divergence class. -/
theorem theoremZero 
    {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    {g : ℕ → ℤ} (hg : IsMStarDiv (c ^ r) g) {ε : ℝ} (hε : 0 < ε) :
    ∃ Lε : ℕ, ∀ L : ℕ, Lε ≤ L →
      Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
        realLowerFrequency (zeroEvent (c ^ t) (seriesValue (c ^ t) g) L) ∧
      ((∀ n : ℕ, 0 < n → 0 ≤ g n) →
        Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
          realLowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) g) L)) := by
  simpa only [realLowerFrequency_eq] using theoremZero_nat hc hr ht hg hε

/-- Paper: thm:zero (Theorem 6.2). Exact conclusion for the divergence class. -/
theorem notNormalOfSupport 
    {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    {g : ℕ → ℤ} (hg : IsMStarDiv (c ^ r) g)
    (hδ : supportDensity g < Real.log (c ^ t : ℕ)) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ t) (seriesValue (c ^ t) g) := by
  have hB : 2 ≤ c ^ t := le_trans hc (Nat.le_pow (by omega))
  obtain ⟨ε, hε, hlarge⟩ := exponential_comparison hB hδ
  obtain ⟨Lε, hLε⟩ := theoremZero_nat hc hr ht hg hε
  obtain ⟨L, hL, hL1, hgap⟩ :=
    ((eventually_ge_atTop Lε).and ((eventually_ge_atTop 1).and hlarge)).exists
  intro hnormal
  exact (not_lt_of_ge ((hLε L hL).1.trans
    (normal_lowerFrequency_zeroEvent_le hB hL1 hnormal))) hgap

/-- Paper: thm:zero (Theorem 6.2). Exact conclusion for the divergence class. -/
theorem notNormalOfBaseThree 
    {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hB : 3 ≤ c ^ t) {g : ℕ → ℤ} (hg : IsMStarDiv (c ^ r) g) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ t) (seriesValue (c ^ t) g) :=
  notNormalOfSupport hc hr ht hg ((supportDensity_le_one g).trans_lt (one_lt_log_of_three_le hB))

/-- Paper: cor:dichotomy (Corollary 6.3). Exact conclusion for the divergence class. -/
theorem notNormalOfCommonPower 
    {a B c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (ha : a = c ^ r) (hBpow : B = c ^ t) (hB : 3 ≤ B)
    {g : ℕ → ℤ} (hg : IsMStarDiv a g) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) := by
  subst a
  subst B
  exact notNormalOfBaseThree hc hr ht hB hg

/-- Paper: thm:zero (Theorem 6.2). The explicit support Euler product in the lower bound. -/
theorem theoremZero_euler 
    {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (d : MStarDataDiv (c ^ r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Lε : ℕ, ∀ L : ℕ, Lε ≤ L →
      Real.exp (-(eulerSupportDensity d + ε) * (L : ℝ)) ≤
        realLowerFrequency (zeroEvent (c ^ t) (seriesValue (c ^ t) d.coeff) L) ∧
      ((∀ n : ℕ, 0 < n → 0 ≤ d.coeff n) →
        Real.exp (-(eulerSupportDensity d + ε) * (L : ℝ)) ≤
          realLowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) d.coeff) L)) := by
  have hg : IsMStarDiv (c ^ r) d.coeff := ⟨d, fun _ _ => rfl⟩
  have heq := supportDensity_eq_euler d (fun _ _ => rfl)
  simpa only [heq] using theoremZero hc hr ht hg hε

/-- Paper: cor:dichotomy (Corollary 6.3). The class-free common-power reduction. -/
theorem commonPowerOfEqualPowers {a B u v : ℕ}
    (ha : 2 ≤ a) (hB : 2 ≤ B) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hpow : a ^ u = B ^ v) :
    ∃ c r t : ℕ, 2 ≤ c ∧ 1 ≤ r ∧ 1 ≤ t ∧ a = c ^ r ∧ B = c ^ t :=
  LambertDigits.Resonance.ZeroBlocks.common_power_of_equal_powers ha hB hu hv hpow

/-- Paper: cor:dichotomy (Corollary 6.3). Nonnormality in every dependent base at least three. -/
theorem notNormalOfDependent 
    {a B : ℕ} (ha : 2 ≤ a) (hB : 3 ≤ B) {g : ℕ → ℤ} (hg : IsMStarDiv a g)
    (hdep : ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ a ^ u = B ^ v) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) := by
  obtain ⟨u, v, hu, hv, hpow⟩ := hdep
  obtain ⟨c, r, t, hc, hr, ht, hca, hcB⟩ :=
    commonPowerOfEqualPowers ha (by omega) hu hv hpow
  exact notNormalOfCommonPower hc hr ht hca hcB hB hg

/-- Paper: cor:dichotomy (Corollary 6.3). The necessary independence
condition in the same predicate as the independent-base theorem. -/
theorem independentOfNormal {a B : ℕ} (ha : 2 ≤ a) (hB : 3 ≤ B)
    {g : ℕ → ℤ} (hg : IsMStarDiv a g)
    (hnormal : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g)) :
    LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B := by
  intro u v hu hv hpow
  exact notNormalOfDependent ha hB hg ⟨u, v, hu, hv, hpow⟩ hnormal

/-- Paper: lem:zero:support (Lemma 6.1). Natural support density,
positive convergent Euler product, and the exact truncated residue error. -/
theorem supportDensityFormula {a : ℕ} {g : ℕ → ℤ}
    (d : MStarDataDiv a) (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    Tendsto (supportProportion g) atTop (𝓝 (supportDensity g)) ∧
    0 < supportDensity g ∧ supportDensity g ≤ 1 ∧
    supportDensity g = eulerSupportDensity d ∧
    ∀ w : ℕ, 2 ≤ w → (∀ p ∈ d.S₀, p ≤ w) →
      |truncatedSupportDensity d w - supportDensity g| ≤ 2 / (w : ℝ) := by
  refine ⟨supportProportion_tendsto_of_isMStar ⟨d, hg⟩,
    supportDensity_pos ⟨d, hg⟩, supportDensity_le_one g,
    supportDensity_eq_euler d hg, ?_⟩
  intro w hw hS
  rw [supportDensity_congr hg, abs_sub_comm]
  exact supportDensity_truncated_error d (by omega) hS

#check @theoremZero_nat
#print axioms theoremZero_nat
#check @theoremZero
#print axioms theoremZero
#check @notNormalOfSupport
#print axioms notNormalOfSupport
#check @notNormalOfBaseThree
#print axioms notNormalOfBaseThree
#check @notNormalOfCommonPower
#print axioms notNormalOfCommonPower
#check @theoremZero_euler
#print axioms theoremZero_euler
#check @commonPowerOfEqualPowers
#print axioms commonPowerOfEqualPowers
#check @notNormalOfDependent
#print axioms notNormalOfDependent
#check @independentOfNormal
#print axioms independentOfNormal
#check @supportDensityFormula
#print axioms supportDensityFormula

end LambertDigits.Normality.Divergence
