import LambertDigits.Foundations.Analytic.LiteralWindowOnePoint
import LambertDigits.Foundations.Analytic.RealZeroWindowGeometry
import LambertDigits.Normality.Divergence.ZeroGlobal

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry
set_option backward.isDefEq.respectTransparency false

/-- Paper: zero:onepoint, both printed tails in the unchanged real prime window.
-/
theorem realZeroWindowTailBudgets {a : ℕ} (d : MStarDataDiv a) (c r t : ℕ)
    (ε η : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℝ in atTop,
      (realPaperWindow d c r t ε η L N).factorialTail d ⌊3 * N⌋₊ ≤
        Parameter.rho1 ε t r L ∧
      (realPaperWindow d c r t ε η L N).rankinTail d (realZeroRankinTilt L N) ≤
        Parameter.rho2 L := by
  filter_upwards [realFactorialTailBudget ε t r hL, realZeroRankinTailBudget hL]
    with N hfac hrank
  let f := realPaperWindow d c r t ε η L N
  constructor
  · have hh := hfac (f.upperPrimes d ⌊3 * N⌋₊) (by
      intro p hp
      obtain ⟨hp0, hp1⟩ := mem_filter.mp hp
      obtain ⟨hpX, hprime⟩ := Nat.mem_primesLE.mp hp0
      exact ⟨hprime, by simpa only [f, realPaperWindow, realZeroPrimeCutoff,
        realZeroUpperCutoff, one_div] using hp1.2, hpX⟩)
    exact hh
  · exact hrank (f.middlePrimes d) (by
      intro p hp
      simpa only [f, realPaperWindow, realZeroPrimeCutoff, realZeroUpperCutoff, one_div]
        using (mem_filter.mp hp).1)

/-- Paper: zero:onepoint, the two literal weighted one-point estimates for all sufficiently large real N.
-/
theorem realZeroWeightedOnePoint {a c : ℕ} (d : MStarDataDiv a) (hc : 2 ≤ c)
    (r t : ℕ) (ε η : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℝ in atTop, let f := realPaperWindow d c r t ε η L N
      (∑ m ∈ (Ioc 0 ⌊3 * N⌋₊).filter (fun m => f.Δ < d.upperActiveCount f.z m),
        (1 + literalZeroHeight d c f.w m)) ≤
        3 * N * (1 + heightBudget d c) * Parameter.rho1 ε t r L ∧
      (∑ m ∈ (Ioc 0 ⌊3 * N⌋₊).filter
        (fun m => N ^ Parameter.theta L < (d.activeCore f.w f.z m : ℝ)),
        (1 + literalZeroHeight d c f.w m)) ≤
        3 * N * (1 + heightBudget d c) * Parameter.rho2 L := by
  filter_upwards [realPaperWindowGeometry d c r t ε η hL,
    realZeroWindowTailBudgets d c r t ε η hL, eventually_ge_atTop (2 : ℝ)]
    with N hgeom htail hN
  let f := realPaperWindow d c r t ε η L N
  have hNp : 0 < N := by linarith
  have hX : 0 < ⌊3 * N⌋₊ := by
    have hh : 1 ≤ ⌊3 * N⌋₊ := (Nat.le_floor_iff (by positivity : 0 ≤ 3 * N)).mpr (by norm_num; linarith)
    omega
  have hXle : (⌊3 * N⌋₊ : ℝ) ≤ 3 * N := Nat.floor_le (by positivity)
  have hH : 0 ≤ 1 + heightBudget d c := by linarith [heightBudget_nonneg d hc]
  have hscale : (⌊3 * N⌋₊ : ℝ) * (1 + heightBudget d c) ≤ 3 * N * (1 + heightBudget d c) :=
    mul_le_mul_of_nonneg_right hXle hH
  have h1 := literalWindowPrimeOverflow f d hc hgeom.1 hgeom.2 ⌊3 * N⌋₊
  have h2 := literalWindowCoreTail f d hc hgeom.2 hX
    (realZeroRankinTiltNonnegative hL hN)
    (Real.rpow_pos_of_pos hNp (Parameter.theta L))
  rw [LambertDigits.Normality.Divergence.residueHeightMeanBound_eq] at h1 h2
  constructor
  · exact h1.trans ((mul_le_mul_of_nonneg_right hscale (f.factorialTail_nonneg d _)).trans
      (mul_le_mul_of_nonneg_left htail.1 (by positivity)))
  · exact h2.trans ((mul_le_mul_of_nonneg_right hscale (f.rankinTail_nonneg d _)).trans
      (mul_le_mul_of_nonneg_left htail.2 (by positivity)))

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.realZeroWindowTailBudgets
#print axioms LambertDigits.Foundations.Analytic.realZeroWeightedOnePoint
