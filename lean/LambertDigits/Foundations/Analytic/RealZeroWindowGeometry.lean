import LambertDigits.Foundations.Analytic.RealRankinBudget

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry

/-- Paper: zero:onepoint, the original real prime window eventually lies above the small cutoff.
-/
theorem realZeroWindowGeometry (P : Set ℕ) {u : ℝ} (hu : 1 ≤ u) :
    ∀ᶠ N : ℝ in atTop,
      Real.exp (Real.sqrt (activeMass P (N : ℝ))) ≤ (N : ℝ) ^ (1 / u) ∧
      (N : ℝ) ^ (1 / u) ≤ (N : ℝ) := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hupper : ∀ᶠ N : ℝ in atTop,
      activeMass P (N : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
    simpa only [primeIndicatorMass_eq] using
      (LambertDigits.Pisot.Transfer.eventually_active_mass_le_two_log_log (primeIndicator P))
  have hratio : Tendsto (fun N : ℝ =>
      (2 * u) * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, id_eq] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        Real.tendsto_log_atTop).const_mul
          (2 * u)
  filter_upwards [hupper, eventually_gt_atTop (1 : ℝ),
    hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with N hupperN hN hratioN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hA1 : 1 ≤ activeMass P (N : ℝ) :=
    (by norm_num : (1 : ℝ) ≤ 2).trans (activeMass_ge_two P (N : ℝ))
  have hsqrt : Real.sqrt (activeMass P (N : ℝ)) ≤ activeMass P (N : ℝ) :=
    Real.sqrt_le_self_iff.mpr (Or.inr hA1)
  have hprod : 2 * u * Real.log (Real.log (N : ℝ)) < Real.log (N : ℝ) := by
    rw [← mul_div_assoc] at hratioN
    exact (div_lt_one (Real.log_pos hN1)).mp hratioN
  constructor
  · rw [Real.rpow_def_of_pos hN0]
    apply Real.exp_le_exp.mpr
    rw [mul_one_div]
    apply (le_div_iff₀ hu0).mpr
    have h := mul_le_mul_of_nonneg_right (hsqrt.trans hupperN) hu0.le
    nlinarith
  · calc
      (N : ℝ) ^ (1 / u) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1.le ((div_le_one hu0).mpr hu)
      _ = _ := Real.rpow_one _

/-- Paper: zero:onepoint, all exceptional primes and both original real endpoints satisfy the required geometry.
-/
theorem realPaperWindowGeometry {a : ℕ} (d : MStarDataDiv a) (c r t : ℕ)
    (ε η : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℝ in atTop,
      (realPaperWindow d c r t ε η L N).w ≤ (realPaperWindow d c r t ε η L N).z ∧
      ∀ p ∈ d.S₀, p ≤ (realPaperWindow d c r t ε η L N).w := by
  have hu : (1 : ℝ) ≤ Parameter.level L := by
    exact_mod_cast (show 1 ≤ Parameter.level L by unfold Parameter.level Parameter.order; exact one_le_pow₀ (one_le_pow₀ hL))
  filter_upwards [realZeroWindowGeometry d.P₀ hu,
    (realZeroSmallCutoffTendsto d.active_divergence).eventually
      (exceptional_primes_eventually_below d)] with N hgeom hS
  refine ⟨?_, hS⟩
  have h := Nat.floor_mono hgeom.1
  simpa only [realPaperWindow, realZeroSmallCutoff, exponentialSqrtCutoff, one_div] using h

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.realZeroWindowGeometry
#print axioms LambertDigits.Foundations.Analytic.realPaperWindowGeometry
