import LambertDigits.Rates.Pisot.Arithmetic.PivotRecord
import LambertDigits.Pisot.Transfer.ExchangeCouplingGain
import LambertDigits.Normality.Divergence.Pisot.CouplingGain
import LambertDigits.Normality.Divergence.Pisot.CouplingRates
import LambertDigits.Rates.Pisot.Arithmetic.ForwardProjection

/-! # Actual pivot gain when changing to the joint signed source -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence.Exponential LambertDigits.Digits.Foundation.Resonant LambertDigits.Averages
open LambertDigits.Normality.Divergence (MStarDataDiv)
open LambertDigits.Normality.Divergence.Pisot (multiplicativeAngle)
open scoped Classical Topology BigOperators

namespace LambertDigits.Rates.Pisot.Arithmetic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {a : ℕ} (d : MStarDataDiv a) (padding bottom : ℝ)

/-- Exact gain transport on the genuine optimized signed source. -/
def multiplicativeAssemblyPivot (β κ : ℝ) (Y s n : ℕ)
    (z : multiplicativeForwardSource d padding Y) : ℕ :=
  let C := multiplicativePivotData d padding bottom β κ
  ∑ r : C.Dilation Y,
    ((C.actualPivotCounts Y s (C.remainder Y s n)
      (multiplicativeAngle a β) (LambertDigits.Rates.Arithmetic.vbar d Y)
      (LambertDigits.Rates.Arithmetic.L0 d bottom Y) (LambertDigits.Rates.Arithmetic.atomK d bottom κ Y)
      (LambertDigits.Rates.Arithmetic.reserveThreshold d (multiplicativeAngle a β) Y) z r :
        Fin (C.J Y + 1)) : ℕ)

/-- Exact gain transport on the genuine optimized signed source. -/
theorem multiplicative_assembly_pivot_le (β κ : ℝ) (Y s n : ℕ)
    (z : multiplicativeForwardSource d padding Y) :
    multiplicativeAssemblyPivot d padding bottom β κ Y s n z ≤
      Fintype.card (multiplicativeDilation d padding Y) * multiplicativeLPrime d padding Y := by
  apply (sum_le_sum (fun r (_ : r ∈ univ) => Nat.lt_succ_iff.mp
    ((multiplicativePivotData d padding bottom β κ).actualPivotCounts Y s
      ((multiplicativePivotData d padding bottom β κ).remainder Y s n)
      (multiplicativeAngle a β) (LambertDigits.Rates.Arithmetic.vbar d Y)
      (LambertDigits.Rates.Arithmetic.L0 d bottom Y) (LambertDigits.Rates.Arithmetic.atomK d bottom κ Y)
      (LambertDigits.Rates.Arithmetic.reserveThreshold d (multiplicativeAngle a β) Y) z r).isLt)).trans_eq
  simp only [sum_const, card_univ, nsmul_eq_mul] <;> rfl

/-- Exact gain transport on the genuine optimized signed source. -/
def multiplicativePivotNat (β κ : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y))) (ω : ℕ) : ℕ :=
  multiplicativeAssemblyPivot d padding bottom β κ Y s.val (multiplicativeSourceNat d padding Y s ω)
    (multiplicativeForwardProjection d padding Y ((multiplicativeSourcesCode d padding Y).decode ω).2)

/-- Exact gain transport on the genuine optimized signed source. -/
def multiplicativeCountMean (β κ : ℝ) (Y : ℕ) : ℝ :=
  uniformMean (fun s : Fin (frameworkModulus (multiplicativeD d padding Y)) =>
    ∑' ω, multiplicativeMassNat d padding Y s ω * (multiplicativePivotNat d padding bottom β κ Y s ω : ℝ))

/-- Exact gain transport on the genuine optimized signed source. -/
def multiplicativeGainMean (β κ : ℝ) (Y : ℕ) : ℝ :=
  (∑ s : Fin (frameworkModulus (multiplicativeD d padding Y)), ∑' ω,
    multiplicativeMassNat d padding Y s ω *
      multiplicativeGainNat d padding bottom β κ Y s (multiplicativeWNat d padding Y s ω)
        (multiplicativeEtaNat d padding bottom β κ Y s (multiplicativeWNat d padding Y s ω)
          (multiplicativeZStarNat d padding Y s ω))) /
      (frameworkModulus (multiplicativeD d padding Y) : ℝ)

/-- Exact gain transport on the genuine optimized signed source. -/
theorem multiplicative_gain_nat_eq_pivot (β κ : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y))) (ω : ℕ) :
    multiplicativeGainNat d padding bottom β κ Y s (multiplicativeWNat d padding Y s ω)
      (multiplicativeEtaNat d padding bottom β κ Y s (multiplicativeWNat d padding Y s ω)
        (multiplicativeZStarNat d padding Y s ω)) =
      (multiplicativePivotNat d padding bottom β κ Y s ω : ℝ) *
        Real.log (1 / multiplicativeTheta d padding bottom β κ Y) / Real.log 2 := by
  rw [multiplicative_gain_nat_at_source]
  simp only [ModelData.score, multiplicativeSelectionRecord,
    multiplicativePivotNat, multiplicativeAssemblyPivot, Nat.cast_sum] <;> rfl

/-- Exact gain transport on the genuine optimized signed source. -/
theorem multiplicative_gain_mean_eq_count (β κ : ℝ) (Y : ℕ) :
    multiplicativeGainMean d padding bottom β κ Y =
      multiplicativeCountMean d padding bottom β κ Y *
        Real.log (1 / multiplicativeTheta d padding bottom β κ Y) / Real.log 2 := by
  unfold multiplicativeGainMean multiplicativeCountMean uniformMean
  simp_rw [multiplicative_gain_nat_eq_pivot, mul_div_assoc, ← mul_assoc, tsum_mul_right]
  rw [← sum_mul]
  simp only [Fintype.card_fin]
  ring

/-- Exact gain transport on the genuine optimized signed source. -/
theorem multiplicative_pivot_comparison_per_class (β κ : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y)))
    (hK : Nonempty (multiplicativeCoupling d padding Y s))
    (hQ : 0 < frameworkModulus (multiplicativeD d padding Y))
    (hN : 2 * frameworkModulus (multiplicativeD d padding Y) ≤ multiplicativeN d padding Y)
    (hsource : (multiplicativePivotData d padding bottom β κ).sourceWeight Y s.val =
      uniformMass (residueClassesSample (multiplicativeN d padding Y) (frameworkModulus (multiplicativeD d padding Y)) s))
    (hTV : countableTV
      (apLaw ((multiplicativePivotData d padding bottom β κ).counts Y) (multiplicativeN d padding Y)
        (frameworkModulus (multiplicativeD d padding Y)) s.val)
      ((multiplicativePivotData d padding bottom β κ).reference Y) ≤
        4 / multiplicativeLambda d padding Y ^ (4 : ℕ)) :
    (∑' z : ℕ × multiplicativeForwardSource d padding Y,
      (multiplicativePivotData d padding bottom β κ).coupling Y s.val z *
        (multiplicativeAssemblyPivot d padding bottom β κ Y s.val z.1 z.2 : ℝ)) ≤
      (∑' ω, multiplicativeMassNat d padding Y s ω *
        (multiplicativePivotNat d padding bottom β κ Y s ω : ℝ)) +
      ((Fintype.card (multiplicativeDilation d padding Y) * multiplicativeLPrime d padding Y : ℕ) : ℝ) *
        (8 / multiplicativeLambda d padding Y ^ (4 : ℕ)) := by
  let C := multiplicativePivotData d padding bottom β κ
  have hmarg : weightedPushforward (C.coupling Y s.val) Prod.fst =
      weightedPushforward (multiplicativeMassNat d padding Y s)
        (multiplicativeSourceNat d padding Y s) := by
    rw [funext (C.coupling_first_marginal Y s.val hQ hN), hsource,
      ← image_mass_eq_weighted_pushforward, multiplicative_source_nat_uniform d padding Y s hK]
  let proj : ℕ → C.Source Y := fun ω => multiplicativeForwardProjection d padding Y
    ((multiplicativeSourcesCode d padding Y).decode ω).2
  have hfirst := (LambertDigits.Normality.Divergence.Pisot.forwardCoupling_mismatch_le C Y s.val hQ hN).trans hTV
  have hsecond : weightedEventMass (multiplicativeMassNat d padding Y s)
      {ω | proj ω ≠ C.counts Y (multiplicativeSourceNat d padding Y s ω)} ≤
        4 / multiplicativeLambda d padding Y ^ (4 : ℕ) := by
    have hsub : {ω | proj ω ≠ C.counts Y (multiplicativeSourceNat d padding Y s ω)} ⊆
        {ω | multiplicativeZNat d padding Y s ω ≠ multiplicativeZStarNat d padding Y s ω} := by
      intro ω hω heq
      have hf := (multiplicativeFieldCode d padding Y).leftInverse.injective heq
      apply hω
      change multiplicativeForwardProjection d padding Y _ = _
      rw [← hf]
      exact multiplicative_forward_projection_actual_count d padding _ _ Y _
    exact (weightedEventMass_mono (multiplicative_mass_nat_nonneg d padding Y s)
      (multiplicative_mass_nat_has_sum d padding Y s).summable hsub).trans (by
        simpa only [weightedEventMass, Set.indicator, Set.mem_setOf_eq] using
          multiplicative_coupling_error_nat d padding Y s hK)
  have h := bounded_two_couplings_gain (C.coupling_nonneg Y s.val hQ hN)
    (multiplicative_mass_nat_nonneg d padding Y s) (C.coupling_hasSum Y s.val hQ hN).summable
    (multiplicative_mass_nat_has_sum d padding Y s).summable Prod.fst
    (multiplicativeSourceNat d padding Y s) Prod.snd proj (C.counts Y) hmarg
    (multiplicativeAssemblyPivot d padding bottom β κ Y s.val)
    (Fintype.card (multiplicativeDilation d padding Y) * multiplicativeLPrime d padding Y)
    (multiplicative_assembly_pivot_le d padding bottom β κ Y s.val)
  have herr : weightedEventMass (C.coupling Y s.val)
      {z | z.2 ≠ C.counts Y z.1} +
      weightedEventMass (multiplicativeMassNat d padding Y s)
        {ω | proj ω ≠ C.counts Y (multiplicativeSourceNat d padding Y s ω)} ≤
      8 / multiplicativeLambda d padding Y ^ (4 : ℕ) := by
    calc
      _ ≤ 4 / multiplicativeLambda d padding Y ^ (4 : ℕ) +
          4 / multiplicativeLambda d padding Y ^ (4 : ℕ) := add_le_add hfirst hsecond
      _ = _ := by ring
  have hscaled := mul_le_mul_of_nonneg_left herr
    (Nat.cast_nonneg (Fintype.card (multiplicativeDilation d padding Y) *
      multiplicativeLPrime d padding Y) : (0 : ℝ) ≤ _)
  exact h.trans (add_le_add le_rfl hscaled)

end LambertDigits.Rates.Pisot.Arithmetic

#check LambertDigits.Rates.Pisot.Arithmetic.multiplicative_assembly_pivot_le
#print axioms LambertDigits.Rates.Pisot.Arithmetic.multiplicative_assembly_pivot_le

#check LambertDigits.Rates.Pisot.Arithmetic.multiplicative_gain_nat_eq_pivot
#print axioms LambertDigits.Rates.Pisot.Arithmetic.multiplicative_gain_nat_eq_pivot

#check LambertDigits.Rates.Pisot.Arithmetic.multiplicative_gain_mean_eq_count
#print axioms LambertDigits.Rates.Pisot.Arithmetic.multiplicative_gain_mean_eq_count

#check LambertDigits.Rates.Pisot.Arithmetic.multiplicative_pivot_comparison_per_class
#print axioms LambertDigits.Rates.Pisot.Arithmetic.multiplicative_pivot_comparison_per_class
