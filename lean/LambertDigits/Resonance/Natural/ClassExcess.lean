import LambertDigits.Resonance.Natural.HighFrequency
import LambertDigits.Foundations.Canonical.Binary.ProxyIntegratedCollision
import LambertDigits.Foundations.Canonical.Binary.ProxyPairClosure
import LambertDigits.Correlation.Natural.Dilation

noncomputable section
namespace LambertDigits.Resonance.Natural

open Filter Finset
open LambertDigits.Collision LambertDigits.Binary LambertDigits.Binary.FiniteEncoding
open LambertDigits.Binary.ProxyIntegratedCollision LambertDigits.Binary.ProxyCollisionClosure
open LambertDigits.Binary.ProxyClassScaleTransfer LambertDigits.Binary.ProxyDistantPairs
open scoped BigOperators Classical Topology

/-- Paper: prop:res-collision-upper (Proposition 3.4),
the actual finite-class high-frequency sum on every inner scale. -/
theorem finiteClassHigh_uniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {sites S₀ : Finset ℕ} {k c t : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
      ‖finiteClassHigh tags x ξ X u‖ ≤ ε := by
  have ht : 0 < t := Nat.zero_lt_of_lt ξ.isLt
  have hcard : ∀ᶠ X : ℝ in atTop, (Icc 1 (H X / t)).card ≤ H X :=
    Eventually.of_forall fun X => by
      simpa using Nat.div_le_self (H X) t
  have hgap : ∀ᶠ X : ℝ in atTop, ∀ q ∈ Icc 1 (H X / t),
      1 ≤ t * q ∧ t * q ≤ H X :=
    Eventually.of_forall fun X q hq => by
      have hq' := mem_Icc.mp hq
      exact ⟨Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (Nat.ne_of_gt ht) (Nat.ne_of_gt hq'.1)),
        (Nat.mul_le_mul_left t hq'.2).trans (Nat.mul_div_le _ _)⟩
  have hh := finiteClasses_highSum_uniform hAS tags
    (configurationUnit tags tags.bound x) (configurationUnit tags tags.bound x)
    t ht (fun X => Icc 1 (H X / t)) (fun _ q => t * q) hcard hgap ε hε
  filter_upwards [hh] with X hX
  intro u hu huX
  simpa only [finiteClassHigh, finiteHighSum,
    LambertDigits.Binary.ProxyHighFrequency.highSum] using hX (ξ.val : ℤ) u hu huX

/-- Paper: prop:res-collision-upper (Proposition 3.4),
the positive finite-class collision excess vanishes on all scales. -/
theorem finiteClassExcess_tendsto (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {sites S₀ : Finset ℕ} {k t : ℕ}
    (hprime : ∀ p ∈ sites, Nat.Prime p)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) :
    Tendsto (finiteClassExcess sites S₀ k t x ξ) atTop (𝓝 0) := by
  obtain ⟨tags⟩ := exists_primeTags (ValuationActiveTag sites S₀ k) 2
  have ht : 0 < t := Nat.zero_lt_of_lt ξ.isLt
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have htε3 : 0 < (t : ℝ) * ε / 3 := by positivity
  filter_upwards [
    finiteClass_low_uniform LambertDigits.Sieve.model_lemma26_uniform tags
      (by norm_num) hprime x ξ (ε / 3) hε3,
    finiteClassHigh_uniform hAS tags x ξ ((t : ℝ) * ε / 3) htε3,
    (farError_tendsto ht).eventually (gt_mem_nhds hε3),
    eventually_ge_atTop (1 : ℝ), L₀_tendsto.eventually_ge_atTop 4]
      with X hlow hhigh hfar hX hL
  have hsqrt : Real.sqrt X ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hX)
  have hhighX := hhigh X hsqrt le_rfl
  have hscaled : (1 / (t : ℝ)) * ‖finiteClassHigh tags x ξ X X‖ ≤ ε / 3 := by
    calc
      _ ≤ (1 / (t : ℝ)) * ((t : ℝ) * ε / 3) :=
        mul_le_mul_of_nonneg_left hhighX (by positivity)
      _ = ε / 3 := by field_simp
  have hb := finiteClassExcess_pointwise_le tags (by norm_num) x ξ
    hX hX le_rfl hε3.le hL (hlow X ⟨hsqrt, le_rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (finiteClassExcess_nonneg sites S₀ k t x ξ X)]
  linarith

/-- Paper: prop:res-collision-upper (Proposition 3.4),
the finite sum of genuine class excesses on all scales. -/
theorem finiteClassExcessSum_tendsto (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (sites S₀ : Finset ℕ) (k t : ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) :
    Tendsto (finiteClassExcessSum sites S₀ k t) atTop (𝓝 0) := by
  change Tendsto (fun u : ℝ =>
    ∑ γ : FiniteValuationConfig sites S₀ k × Fin t,
      finiteClassExcess sites S₀ k t γ.1 γ.2 u) atTop (𝓝 0)
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.univ :
      Finset (FiniteValuationConfig sites S₀ k × Fin t))
      (fun γ _ => finiteClassExcess_tendsto hAS hprime γ.1 γ.2)

/-- Paper: prop:res-collision-upper (Proposition 3.4),
the full class excess on the actual source dilations. -/
theorem classExcessMean_tendsto (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k : ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) :
    Tendsto (LambertDigits.Binary.ProxyPairClosure.classExcessMean (q := q) d sites k)
      atTop (𝓝 0) := by
  exact LambertDigits.Correlation.Natural.dilation_mean_tendsto_zero
    (finiteClassExcessSum_tendsto hAS sites d.S₀ k q hprime)

#check @finiteClassHigh_uniform
#print axioms finiteClassHigh_uniform

#check @finiteClassExcess_tendsto
#print axioms finiteClassExcess_tendsto

#check @finiteClassExcessSum_tendsto
#print axioms finiteClassExcessSum_tendsto

#check @classExcessMean_tendsto
#print axioms classExcessMean_tendsto

end LambertDigits.Resonance.Natural
