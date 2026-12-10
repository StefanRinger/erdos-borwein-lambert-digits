import LambertDigits.Foundations.Analytic.RealZeroFirstException
import LambertDigits.Foundations.Analytic.RealZeroOnePoint
import LambertDigits.Normality.Divergence.ZeroExceptionClosure

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry
set_option backward.isDefEq.respectTransparency false

/-- Paper: zero:exc, the original four exceptions with a common tail exponent on every real scale.
-/
theorem realZeroExceptionUpper {c r t : ℕ} (d : MStarDataDiv (c ^ r))
    (hc : 2 ≤ c) (ht : 1 ≤ t) (ε : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ∀ τ : ℝ, 0 < τ → ∀ᶠ N : ℝ in atTop,
      realDyadicFrequency ((realPaperWindow d c r t ε d.tailExponent L N).exceptional d t) N ≤
        Parameter.beta (c ^ t) ε (heightBudget d c) t r L + τ := by
  intro τ hτ
  have hB : 2 ≤ c ^ t := hc.trans (Nat.le_pow (by omega))
  have hfirst := (realZeroFirstExceptionFloorTendsto d hc ht ε L).eventually
    (gt_mem_nhds (by linarith : (0 : ℝ) < τ / 2))
  have hedge : Tendsto (fun N : ℝ => 2 / N) atTop (𝓝 0) :=
    (tendsto_id : Tendsto (fun N : ℝ => N) atTop atTop).const_div_atTop 2
  filter_upwards [realPaperWindowGeometry d c r t ε d.tailExponent hL,
    hfirst, realZeroSitesBelowFloor d.P₀ hB d.tailExponent_pos,
    realFactorialTailBudget ε t r hL, realZeroRankinTailBudget hL,
    hedge.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < τ / 2)),
    eventually_ge_atTop (2 : ℝ)] with N hgeo hx hSN hfact hrank hedgeN hN
  let f := realPaperWindow d c r t ε d.tailExponent L N
  have hNp : 0 < N := by linarith
  have hM : 0 < ⌊N⌋₊ := Nat.floor_pos.mpr (by linarith)
  have h3 : 3 * ⌊N⌋₊ ≤ ⌊3 * N⌋₊ := by
    apply (Nat.le_floor_iff (by positivity : 0 ≤ 3 * N)).mpr
    push_cast
    nlinarith [Nat.floor_le hNp.le]
  have hf : f.factorialTail d (3 * ⌊N⌋₊) ≤ Parameter.rho1 ε t r L := by
    apply hfact (f.upperPrimes d (3 * ⌊N⌋₊))
    intro p hp
    obtain ⟨hp0, hp1⟩ := mem_filter.mp hp
    obtain ⟨hpX, hprime⟩ := Nat.mem_primesLE.mp hp0
    refine ⟨hprime, ?_, hpX.trans h3⟩
    simpa only [f, realPaperWindow, realZeroPrimeCutoff, realZeroUpperCutoff, one_div] using hp1.2
  have hk : f.rankinTail d (realZeroRankinTilt L N) ≤ Parameter.rho2 L := by
    apply hrank (f.middlePrimes d)
    intro p hp
    simpa only [f, realPaperWindow, realZeroPrimeCutoff, realZeroUpperCutoff, one_div]
      using (mem_filter.mp hp).1
  have hbound := f.exceptional_frequency_le d hc hM hSN hgeo.1 hgeo.2 t
    (by omega) (realZeroRankinTiltNonnegative hL hN)
    (Real.rpow_pos_of_pos hNp (Parameter.theta L))
  have hcoef : 0 ≤ 3 * (((f.L + f.L₀ : ℕ) : ℝ) + (r : ℝ) / t * f.Δ + 6) *
      d.residueHeightMeanBound c := by
    have hH := f.one_le_heightMeanBound d hc
    positivity
  have herror := mul_le_mul_of_nonneg_left (add_le_add hf hk) hcoef
  have hpaper : 3 * (((f.L + f.L₀ : ℕ) : ℝ) + (r : ℝ) / t * f.Δ + 6) *
      d.residueHeightMeanBound c * (f.factorialTail d (3 * ⌊N⌋₊) +
        f.rankinTail d (realZeroRankinTilt L N)) ≤
      Parameter.beta (c ^ t) ε (heightBudget d c) t r L := by
    simpa only [f, realPaperWindow, Parameter.beta, Parameter.extendedLength,
      LambertDigits.Normality.Divergence.residueHeightMeanBound_eq] using herror
  have hreal := realDyadicFrequencyFloorBound (f.exceptional d t) (by linarith : 1 ≤ N)
  change dyadicFrequency (f.x1 d t) ⌊N⌋₊ < τ / 2 at hx
  change realDyadicFrequency (f.exceptional d t) N ≤ _
  linarith

/-- Paper: zero:exc, the literal real-source limsup is bounded by the printed beta_L.
-/
theorem realZeroExceptionLimsup {c r t : ℕ} (d : MStarDataDiv (c ^ r))
    (hc : 2 ≤ c) (ht : 1 ≤ t) (ε : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    Filter.limsup (fun N : ℝ => realDyadicFrequency
      ((realPaperWindow d c r t ε d.tailExponent L N).exceptional d t) N) atTop ≤
        Parameter.beta (c ^ t) ε (heightBudget d c) t r L := by
  have hnonneg : ∀ᶠ N : ℝ in atTop, 0 ≤ realDyadicFrequency
      ((realPaperWindow d c r t ε d.tailExponent L N).exceptional d t) N := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
    exact div_nonneg (Nat.cast_nonneg _) hN
  have hco := Filter.IsCoboundedUnder.of_frequently_ge hnonneg.frequently
  apply le_of_forall_pos_le_add
  intro τ hτ
  exact limsup_le_of_le hco (realZeroExceptionUpper d hc ht ε hL τ hτ)

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.realZeroExceptionUpper
#print axioms LambertDigits.Foundations.Analytic.realZeroExceptionLimsup
