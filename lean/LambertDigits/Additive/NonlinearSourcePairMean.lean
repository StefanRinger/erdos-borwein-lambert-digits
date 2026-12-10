import LambertDigits.Additive.NonlinearCollisionRates
import LambertDigits.Additive.NonlinearPairExpectation

/-! # Exact AP source-pair transfer for arbitrary bounded nonlinear shifts -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the unchanged
AP source mean transfers genuine ordered pairs using only the true finite
displacement bound, without additivity of the nonlinear function. -/
theorem boundedSourcePairSumLeCollisions (f : ℕ → ℕ) {N : ℝ} {Q : ℕ}
    (hQ : 0<Q) (hN : 4*(Q : ℝ)≤N) (ds : Finset ℕ) (hpos : ∀d∈ds,0<d) (L M : ℕ)
    (hbound : ∀d∈ds,∀n∈Ioc ⌊N/d⌋₊ (⌊2*(N/d)⌋₊+(L+1)),f n≤M) :
    samplesMean N Q (fun n =>
      ∑d∈ds,((orderedSourcePairs f (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ))≤
      2*(L : ℝ)*(1+4*Q/N)*∑d∈ds,
        (C_f f (N/d)+boundedSourceCollisionBoundary M (N/d) L) := by
  rw [←sum_point_mass_mul hQ]
  simp_rw [orderedSourcePairCardEqTwice,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ = 2*∑d∈ds,∑n∈sample N,pointMass N Q n*
        intervalCollisionCount_f f (coverIndex d n) (coverIndex d n+L) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro n hn
      unfold intervalCollisionCount_f
      ring
    _ ≤ 2*∑d∈ds,(L : ℝ)*(1+4*Q/N)*
        (C_f f (N/d)+boundedSourceCollisionBoundary M (N/d) L) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum (fun d hd => sampleWindowBoundedCollisions f hQ hN
        (hpos d hd) L M (hbound d hd))
    _ = _ := by rw [←mul_sum]; ring

namespace Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
nonlinear source mean is bounded by its literal moving collision and
endpoint averages on every sufficiently large real scale. -/
theorem sourcePairMeanEventually {alpha : ℝ} (ha : 0<alpha) (ha3 : alpha<3)
    {η : ℝ} (hη : 0<η) (hηhalf : η≤1/2) :
    ∀ᶠ Y : ℝ in atTop,
      samplesMean (PaperParameter.N Y) (PaperParameter.Q Y) (fun n =>
        ∑d∈words η Y,((orderedSourcePairs (powerOmegaShift alpha)
          (Ioc (coverIndex d n) (coverIndex d n+readLength alpha Y))).card : ℝ))≤
        2*(incidenceCount alpha η Y : ℝ)*(1+4*PaperParameter.Q Y/PaperParameter.N Y)*
          (dilationCollisionMean (powerOmegaShift alpha) η Y+collisionBoundaryMean alpha η Y) := by
  filter_upwards [readLengthLeOutputEventually ha ha3,
    PaperParameter.eventually_four_Q_le_N,eventually_ge_atTop (0 : ℝ)] with Y hL hN hY
  have hMr : ((words η Y).card : ℝ)≠0 := by
    exact_mod_cast (wordsCardPositive hη (by linarith) Y).ne'
  have hbound : ∀d∈words η Y,
      ∀n∈Ioc ⌊PaperParameter.N Y/d⌋₊
        (⌊2*(PaperParameter.N Y/d)⌋₊+(readLength alpha Y+1)),
        powerOmegaShift alpha n≤powerSourceDisplacementCap alpha (3*Y) := by
    intro d hd n hn
    have hb := dilationSourceBounds hY hηhalf hd
    apply extendedSourceDisplacementBound ha.le hY hb.1 hb.2 hL n
    simpa only [Nat.add_assoc] using hn
  refine (boundedSourcePairSumLeCollisions (powerOmegaShift alpha)
    (PaperParameter.Q_pos Y) hN (words η Y) (fun _ hd => dilations_pos hd)
    (readLength alpha Y) (powerSourceDisplacementCap alpha (3*Y)) hbound).trans_eq ?_
  unfold incidenceCount dilationCollisionMean collisionBoundaryMean
  rw [sum_add_distrib]
  push_cast
  field_simp
  <;> ring

end Nonlinear
end LambertDigits.Additive

#print axioms LambertDigits.Additive.Nonlinear.sourcePairMeanEventually
