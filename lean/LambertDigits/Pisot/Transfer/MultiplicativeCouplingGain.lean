import LambertDigits.Pisot.Transfer.MultiplicativeRecord
import LambertDigits.Pisot.Transfer.ExchangeCouplingGain
import LambertDigits.Pisot.Transfer.ExchangeCouplingRates
import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticProjection

/-! # Actual pivot gain when changing to the joint signed source -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Averages
open scoped Classical Topology BigOperators

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {a : ℕ} (d : MStarData a)

def multiplicativeAssemblyPivot (eta c β κ : ℝ) (Y s n : ℕ)
    (z : multiplicativeForwardSource eta c Y) : ℕ :=
  let C := multiplicativePivotData d eta c β κ
  ∑ r : C.Dilation Y,
    ((C.actualPivotCounts Y s (C.remainder Y s n)
      (multiplicativeAngle a β) (ExponentialParameters.vbar d Y)
      (ExponentialParameters.L0 Y) (ExponentialParameters.atomK d κ Y)
      (ExponentialParameters.reserveThreshold d (multiplicativeAngle a β) Y) z r :
        Fin (C.J Y + 1)) : ℕ)

theorem multiplicative_assembly_pivot_le (eta c β κ : ℝ) (Y s n : ℕ)
    (z : multiplicativeForwardSource eta c Y) :
    multiplicativeAssemblyPivot d eta c β κ Y s n z ≤
      Fintype.card (multiplicativeDilation Y) * multiplicativeLPrime eta c Y := by
  apply (sum_le_sum (fun r (_ : r ∈ univ) => Nat.lt_succ_iff.mp
    ((multiplicativePivotData d eta c β κ).actualPivotCounts Y s
      ((multiplicativePivotData d eta c β κ).remainder Y s n)
      (multiplicativeAngle a β) (ExponentialParameters.vbar d Y)
      (ExponentialParameters.L0 Y) (ExponentialParameters.atomK d κ Y)
      (ExponentialParameters.reserveThreshold d (multiplicativeAngle a β) Y) z r).isLt)).trans_eq
  simp only [sum_const, card_univ, nsmul_eq_mul] <;> rfl

def multiplicativePivotNat (eta c β κ : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y))) (ω : ℕ) : ℕ :=
  multiplicativeAssemblyPivot d eta c β κ Y s.val (multiplicativeSourceNat eta c Y s ω)
    (multiplicativeForwardProjection eta c Y ((multiplicativeSourcesCode eta c Y).decode ω).2)

def multiplicativeCountMean (eta c β κ : ℝ) (Y : ℕ) : ℝ :=
  uniformMean (fun s : Fin (frameworkModulus (multiplicativeD Y)) =>
    ∑' ω, multiplicativeMassNat d eta c Y s ω * (multiplicativePivotNat d eta c β κ Y s ω : ℝ))

def multiplicativeGainMean (eta c β κ : ℝ) (Y : ℕ) : ℝ :=
  (∑ s : Fin (frameworkModulus (multiplicativeD Y)), ∑' ω,
    multiplicativeMassNat d eta c Y s ω *
      multiplicativeGainNat d eta c β κ Y s (multiplicativeWNat d eta c Y s ω)
        (multiplicativeEtaNat d eta c β κ Y s (multiplicativeWNat d eta c Y s ω)
          (multiplicativeZStarNat eta c Y s ω))) /
      (frameworkModulus (multiplicativeD Y) : ℝ)

theorem multiplicative_gain_nat_eq_pivot (eta c β κ : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y))) (ω : ℕ) :
    multiplicativeGainNat d eta c β κ Y s (multiplicativeWNat d eta c Y s ω)
      (multiplicativeEtaNat d eta c β κ Y s (multiplicativeWNat d eta c Y s ω)
        (multiplicativeZStarNat eta c Y s ω)) =
      (multiplicativePivotNat d eta c β κ Y s ω : ℝ) *
        Real.log (1 / multiplicativeTheta d β κ Y) / Real.log 2 := by
  rw [multiplicative_gain_nat_at_source]
  simp only [ExponentialData.score, multiplicativeSelectionRecord,
    multiplicativePivotNat, multiplicativeAssemblyPivot, Nat.cast_sum] <;> rfl

theorem multiplicative_gain_mean_eq_count (eta c β κ : ℝ) (Y : ℕ) :
    multiplicativeGainMean d eta c β κ Y =
      multiplicativeCountMean d eta c β κ Y *
        Real.log (1 / multiplicativeTheta d β κ Y) / Real.log 2 := by
  unfold multiplicativeGainMean multiplicativeCountMean uniformMean
  simp_rw [multiplicative_gain_nat_eq_pivot, mul_div_assoc, ← mul_assoc, tsum_mul_right]
  rw [← sum_mul]
  simp only [Fintype.card_fin]
  ring

/-- The forward maximal coupling has the printed four-over-lambda-four
mismatch rate. This does not identify it with the signed coupling.
-/
theorem forwardCoupling_mismatch_le {d : MStarData a} (C : ExponentialData d)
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

/-- Pointwise classwise count comparison; every source and selected count
here is the actual one. The marginal premise is only the finite AP bridge. -/
theorem multiplicative_pivot_comparison_per_class (eta c β κ : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y)))
    (hK : Nonempty (multiplicativeCoupling d eta c Y s))
    (hQ : 0 < frameworkModulus (multiplicativeD Y))
    (hN : 2 * frameworkModulus (multiplicativeD Y) ≤ multiplicativeN Y)
    (hsource : (multiplicativePivotData d eta c β κ).sourceWeight Y s.val =
      uniformMass (residueClassesSample (multiplicativeN Y) (frameworkModulus (multiplicativeD Y)) s))
    (hTV : countableTV
      (apLaw ((multiplicativePivotData d eta c β κ).counts Y) (multiplicativeN Y)
        (frameworkModulus (multiplicativeD Y)) s.val)
      ((multiplicativePivotData d eta c β κ).reference Y) ≤
        4 / multiplicativeLambda Y ^ (4 : ℕ)) :
    (∑' z : ℕ × multiplicativeForwardSource eta c Y,
      (multiplicativePivotData d eta c β κ).coupling Y s.val z *
        (multiplicativeAssemblyPivot d eta c β κ Y s.val z.1 z.2 : ℝ)) ≤
      (∑' ω, multiplicativeMassNat d eta c Y s ω *
        (multiplicativePivotNat d eta c β κ Y s ω : ℝ)) +
      ((Fintype.card (multiplicativeDilation Y) * multiplicativeLPrime eta c Y : ℕ) : ℝ) *
        (8 / multiplicativeLambda Y ^ (4 : ℕ)) := by
  let C := multiplicativePivotData d eta c β κ
  have hmarg : weightedPushforward (C.coupling Y s.val) Prod.fst =
      weightedPushforward (multiplicativeMassNat d eta c Y s)
        (multiplicativeSourceNat eta c Y s) := by
    rw [funext (C.coupling_first_marginal Y s.val hQ hN), hsource,
      ← image_mass_eq_weighted_pushforward, multiplicative_source_nat_uniform d eta c Y s hK]
  let proj : ℕ → C.Source Y := fun ω => multiplicativeForwardProjection eta c Y
    ((multiplicativeSourcesCode eta c Y).decode ω).2
  have hfirst := (forwardCoupling_mismatch_le C Y s.val hQ hN).trans hTV
  have hsecond : weightedEventMass (multiplicativeMassNat d eta c Y s)
      {ω | proj ω ≠ C.counts Y (multiplicativeSourceNat eta c Y s ω)} ≤
        4 / multiplicativeLambda Y ^ (4 : ℕ) := by
    have hsub : {ω | proj ω ≠ C.counts Y (multiplicativeSourceNat eta c Y s ω)} ⊆
        {ω | multiplicativeZNat d eta c Y s ω ≠ multiplicativeZStarNat eta c Y s ω} := by
      intro ω hω heq
      have hf := (multiplicativeFieldCode eta c Y).leftInverse.injective heq
      apply hω
      change multiplicativeForwardProjection eta c Y _ = _
      rw [← hf]
      exact multiplicative_forward_projection_actual_count d eta c _ _ Y _
    exact (weightedEventMass_mono (multiplicative_mass_nat_nonneg d eta c Y s)
      (multiplicative_mass_nat_has_sum d eta c Y s).summable hsub).trans (by
        simpa only [weightedEventMass, Set.indicator, Set.mem_setOf_eq] using
          multiplicative_coupling_error_nat d eta c Y s hK)
  have h := bounded_two_couplings_gain (C.coupling_nonneg Y s.val hQ hN)
    (multiplicative_mass_nat_nonneg d eta c Y s) (C.coupling_hasSum Y s.val hQ hN).summable
    (multiplicative_mass_nat_has_sum d eta c Y s).summable Prod.fst
    (multiplicativeSourceNat eta c Y s) Prod.snd proj (C.counts Y) hmarg
    (multiplicativeAssemblyPivot d eta c β κ Y s.val)
    (Fintype.card (multiplicativeDilation Y) * multiplicativeLPrime eta c Y)
    (multiplicative_assembly_pivot_le d eta c β κ Y s.val)
  have herr : weightedEventMass (C.coupling Y s.val)
      {z | z.2 ≠ C.counts Y z.1} +
      weightedEventMass (multiplicativeMassNat d eta c Y s)
        {ω | proj ω ≠ C.counts Y (multiplicativeSourceNat eta c Y s ω)} ≤
      8 / multiplicativeLambda Y ^ (4 : ℕ) := by
    calc
      _ ≤ 4 / multiplicativeLambda Y ^ (4 : ℕ) +
          4 / multiplicativeLambda Y ^ (4 : ℕ) := add_le_add hfirst hsecond
      _ = _ := by ring
  have hscaled := mul_le_mul_of_nonneg_left herr
    (Nat.cast_nonneg (Fintype.card (multiplicativeDilation Y) *
      multiplicativeLPrime eta c Y) : (0 : ℝ) ≤ _)
  exact h.trans (add_le_add le_rfl hscaled)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.multiplicative_gain_mean_eq_count
#print axioms LambertDigits.Pisot.Transfer.multiplicative_pivot_comparison_per_class
