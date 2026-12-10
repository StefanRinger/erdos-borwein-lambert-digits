import LambertDigits.Foundations.Analytic.RealZeroOnePoint

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry
set_option backward.isDefEq.respectTransparency false

/-- Paper: zero:onepoint, both unweighted estimates with the factors 1+hat h and 1+H omitted.
-/
theorem realZeroUnweightedOnePoint {a : ℕ} (d : MStarDataDiv a) (c r t : ℕ)
    (ε η : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℝ in atTop, let f := realPaperWindow d c r t ε η L N
      (((Ioc 0 ⌊3 * N⌋₊).filter (fun m => f.Δ < d.upperActiveCount f.z m)).card : ℝ) ≤
        3 * N * Parameter.rho1 ε t r L ∧
      (((Ioc 0 ⌊3 * N⌋₊).filter
        (fun m => N ^ Parameter.theta L < (d.activeCore f.w f.z m : ℝ))).card : ℝ) ≤
        3 * N * Parameter.rho2 L := by
  filter_upwards [realZeroWindowTailBudgets d c r t ε η hL,
    eventually_ge_atTop (2 : ℝ)] with N htail hN
  let f := realPaperWindow d c r t ε η L N
  have hNp : 0 < N := by linarith
  have hX : 0 < ⌊3 * N⌋₊ := by
    have hh : 1 ≤ ⌊3 * N⌋₊ := (Nat.le_floor_iff (by positivity : 0 ≤ 3 * N)).mpr (by norm_num; linarith)
    omega
  have hXle : (⌊3 * N⌋₊ : ℝ) ≤ 3 * N := Nat.floor_le (by positivity)
  have h1 := f.upper_count_le d ⌊3 * N⌋₊
  have h2 := f.core_count_le d hX (realZeroRankinTiltNonnegative hL hN)
    (Real.rpow_pos_of_pos hNp (Parameter.theta L))
  constructor
  · exact h1.trans ((mul_le_mul_of_nonneg_right hXle (f.factorialTail_nonneg d _)).trans
      (mul_le_mul_of_nonneg_left htail.1 (by positivity)))
  · exact h2.trans ((mul_le_mul_of_nonneg_right hXle (f.rankinTail_nonneg d _)).trans
      (mul_le_mul_of_nonneg_left htail.2 (by positivity)))

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.realZeroUnweightedOnePoint
