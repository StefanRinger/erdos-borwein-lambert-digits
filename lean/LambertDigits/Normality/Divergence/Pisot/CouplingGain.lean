import LambertDigits.Normality.Divergence.Pisot.PivotRecord
import LambertDigits.Pisot.Transfer.ExchangeCouplingGain
import LambertDigits.Normality.Divergence.Pisot.CouplingRates
import LambertDigits.Normality.Divergence.Pisot.ForwardProjection

/-! # Actual pivot gain when changing to the joint signed source -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence.Exponential LambertDigits.Digits.Foundation.Resonant LambertDigits.Averages
open scoped Classical Topology BigOperators

namespace LambertDigits.Normality.Divergence.Pisot

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {a : ℕ} (d : MStarDataDiv a)

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
def multiplicativeAssemblyPivot (β κ : ℝ) (Y s n : ℕ)
    (z : multiplicativeForwardSource d Y) : ℕ :=
  let C := multiplicativePivotData d β κ
  ∑ r : C.Dilation Y,
    ((C.actualPivotCounts Y s (C.remainder Y s n)
      (multiplicativeAngle a β) (ActiveParameters.vbar d Y)
      (ActiveParameters.L0 d Y) (ActiveParameters.atomK d κ Y)
      (ActiveParameters.reserveThreshold d (multiplicativeAngle a β) Y) z r :
        Fin (C.J Y + 1)) : ℕ)

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
theorem multiplicative_assembly_pivot_le (β κ : ℝ) (Y s n : ℕ)
    (z : multiplicativeForwardSource d Y) :
    multiplicativeAssemblyPivot d β κ Y s n z ≤
      Fintype.card (multiplicativeDilation d Y) * multiplicativeLPrime d Y := by
  apply (sum_le_sum (fun r (_ : r ∈ univ) => Nat.lt_succ_iff.mp
    ((multiplicativePivotData d β κ).actualPivotCounts Y s
      ((multiplicativePivotData d β κ).remainder Y s n)
      (multiplicativeAngle a β) (ActiveParameters.vbar d Y)
      (ActiveParameters.L0 d Y) (ActiveParameters.atomK d κ Y)
      (ActiveParameters.reserveThreshold d (multiplicativeAngle a β) Y) z r).isLt)).trans_eq
  simp only [sum_const, card_univ, nsmul_eq_mul] <;> rfl

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
def multiplicativePivotNat (β κ : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) (ω : ℕ) : ℕ :=
  multiplicativeAssemblyPivot d β κ Y s.val (multiplicativeSourceNat d Y s ω)
    (multiplicativeForwardProjection d Y ((multiplicativeSourcesCode d Y).decode ω).2)

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
def multiplicativeCountMean (β κ : ℝ) (Y : ℕ) : ℝ :=
  uniformMean (fun s : Fin (frameworkModulus (multiplicativeD d Y)) =>
    ∑' ω, multiplicativeMassNat d Y s ω * (multiplicativePivotNat d β κ Y s ω : ℝ))

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
def multiplicativeGainMean (β κ : ℝ) (Y : ℕ) : ℝ :=
  (∑ s : Fin (frameworkModulus (multiplicativeD d Y)), ∑' ω,
    multiplicativeMassNat d Y s ω *
      multiplicativeGainNat d β κ Y s (multiplicativeWNat d Y s ω)
        (multiplicativeEtaNat d β κ Y s (multiplicativeWNat d Y s ω)
          (multiplicativeZStarNat d Y s ω))) /
      (frameworkModulus (multiplicativeD d Y) : ℝ)

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
theorem multiplicative_gain_nat_eq_pivot (β κ : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) (ω : ℕ) :
    multiplicativeGainNat d β κ Y s (multiplicativeWNat d Y s ω)
      (multiplicativeEtaNat d β κ Y s (multiplicativeWNat d Y s ω)
        (multiplicativeZStarNat d Y s ω)) =
      (multiplicativePivotNat d β κ Y s ω : ℝ) *
        Real.log (1 / multiplicativeTheta d β κ Y) / Real.log 2 := by
  rw [multiplicative_gain_nat_at_source]
  simp only [ModelData.score, multiplicativeSelectionRecord,
    multiplicativePivotNat, multiplicativeAssemblyPivot, Nat.cast_sum] <;> rfl

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
theorem multiplicative_gain_mean_eq_count (β κ : ℝ) (Y : ℕ) :
    multiplicativeGainMean d β κ Y =
      multiplicativeCountMean d β κ Y *
        Real.log (1 / multiplicativeTheta d β κ Y) / Real.log 2 := by
  unfold multiplicativeGainMean multiplicativeCountMean uniformMean
  simp_rw [multiplicative_gain_nat_eq_pivot, mul_div_assoc, ← mul_assoc, tsum_mul_right]
  rw [← sum_mul]
  simp only [Fintype.card_fin]
  ring

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
theorem forwardCoupling_mismatch_le {d : MStarDataDiv a} (C : ModelData d)
    (Y s : ℕ) (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y) :
    weightedEventMass (C.coupling Y s) {z | z.2 ≠ C.counts Y z.1} ≤
      countableTV (apLaw (C.counts Y) (C.scale Y) (C.Q Y) s) (C.reference Y) := by
  have h := (apSample (C.scale Y) (C.Q Y) s hQ hN).referenceCoupling_mismatch_le_TV
    (C.reference_nonneg Y) (C.reference_hasSum Y) (C.counts Y)
  rw [← C.coupling_eq_referenceCoupling Y s hQ hN] at h
  have hlaw : (apSample (C.scale Y) (C.Q Y) s hQ hN).law (C.counts Y) =
      apLaw (C.counts Y) (C.scale Y) (C.Q Y) s :=
    funext (apSample_law (C.counts Y) s hQ hN)
  rw [hlaw] at h
  simpa only [ne_comm] using h

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
theorem multiplicative_pivot_comparison_per_class (β κ : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y)))
    (hK : Nonempty (multiplicativeCoupling d Y s))
    (hQ : 0 < frameworkModulus (multiplicativeD d Y))
    (hN : 2 * frameworkModulus (multiplicativeD d Y) ≤ multiplicativeN d Y)
    (hsource : (multiplicativePivotData d β κ).sourceWeight Y s.val =
      uniformMass (residueClassesSample (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y)) s))
    (hTV : countableTV
      (apLaw ((multiplicativePivotData d β κ).counts Y) (multiplicativeN d Y)
        (frameworkModulus (multiplicativeD d Y)) s.val)
      ((multiplicativePivotData d β κ).reference Y) ≤
        4 / multiplicativeLambda d Y ^ (4 : ℕ)) :
    (∑' z : ℕ × multiplicativeForwardSource d Y,
      (multiplicativePivotData d β κ).coupling Y s.val z *
        (multiplicativeAssemblyPivot d β κ Y s.val z.1 z.2 : ℝ)) ≤
      (∑' ω, multiplicativeMassNat d Y s ω *
        (multiplicativePivotNat d β κ Y s ω : ℝ)) +
      ((Fintype.card (multiplicativeDilation d Y) * multiplicativeLPrime d Y : ℕ) : ℝ) *
        (8 / multiplicativeLambda d Y ^ (4 : ℕ)) := by
  let C := multiplicativePivotData d β κ
  have hmarg : weightedPushforward (C.coupling Y s.val) Prod.fst =
      weightedPushforward (multiplicativeMassNat d Y s)
        (multiplicativeSourceNat d Y s) := by
    rw [funext (C.coupling_first_marginal Y s.val hQ hN), hsource,
      ← image_mass_eq_weighted_pushforward, multiplicative_source_nat_uniform d Y s hK]
  let proj : ℕ → C.Source Y := fun ω => multiplicativeForwardProjection d Y
    ((multiplicativeSourcesCode d Y).decode ω).2
  have hfirst := (forwardCoupling_mismatch_le C Y s.val hQ hN).trans hTV
  have hsecond : weightedEventMass (multiplicativeMassNat d Y s)
      {ω | proj ω ≠ C.counts Y (multiplicativeSourceNat d Y s ω)} ≤
        4 / multiplicativeLambda d Y ^ (4 : ℕ) := by
    have hsub : {ω | proj ω ≠ C.counts Y (multiplicativeSourceNat d Y s ω)} ⊆
        {ω | multiplicativeZNat d Y s ω ≠ multiplicativeZStarNat d Y s ω} := by
      intro ω hω heq
      have hf := (multiplicativeFieldCode d Y).leftInverse.injective heq
      apply hω
      change multiplicativeForwardProjection d Y _ = _
      rw [← hf]
      exact multiplicative_forward_projection_actual_count d _ _ Y _
    exact (weightedEventMass_mono (multiplicative_mass_nat_nonneg d Y s)
      (multiplicative_mass_nat_has_sum d Y s).summable hsub).trans (by
        simpa only [weightedEventMass, Set.indicator, Set.mem_setOf_eq] using
          multiplicative_coupling_error_nat d Y s hK)
  have h := bounded_two_couplings_gain (C.coupling_nonneg Y s.val hQ hN)
    (multiplicative_mass_nat_nonneg d Y s) (C.coupling_hasSum Y s.val hQ hN).summable
    (multiplicative_mass_nat_has_sum d Y s).summable Prod.fst
    (multiplicativeSourceNat d Y s) Prod.snd proj (C.counts Y) hmarg
    (multiplicativeAssemblyPivot d β κ Y s.val)
    (Fintype.card (multiplicativeDilation d Y) * multiplicativeLPrime d Y)
    (multiplicative_assembly_pivot_le d β κ Y s.val)
  have herr : weightedEventMass (C.coupling Y s.val)
      {z | z.2 ≠ C.counts Y z.1} +
      weightedEventMass (multiplicativeMassNat d Y s)
        {ω | proj ω ≠ C.counts Y (multiplicativeSourceNat d Y s ω)} ≤
      8 / multiplicativeLambda d Y ^ (4 : ℕ) := by
    calc
      _ ≤ 4 / multiplicativeLambda d Y ^ (4 : ℕ) +
          4 / multiplicativeLambda d Y ^ (4 : ℕ) := add_le_add hfirst hsecond
      _ = _ := by ring
  have hscaled := mul_le_mul_of_nonneg_left herr
    (Nat.cast_nonneg (Fintype.card (multiplicativeDilation d Y) *
      multiplicativeLPrime d Y) : (0 : ℝ) ≤ _)
  exact h.trans (add_le_add le_rfl hscaled)

end LambertDigits.Normality.Divergence.Pisot

#check LambertDigits.Normality.Divergence.Pisot.multiplicative_assembly_pivot_le
#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_assembly_pivot_le

#check LambertDigits.Normality.Divergence.Pisot.multiplicative_gain_nat_eq_pivot
#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_gain_nat_eq_pivot

#check LambertDigits.Normality.Divergence.Pisot.multiplicative_gain_mean_eq_count
#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_gain_mean_eq_count

#check LambertDigits.Normality.Divergence.Pisot.forwardCoupling_mismatch_le
#print axioms LambertDigits.Normality.Divergence.Pisot.forwardCoupling_mismatch_le

#check LambertDigits.Normality.Divergence.Pisot.multiplicative_pivot_comparison_per_class
#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_pivot_comparison_per_class
