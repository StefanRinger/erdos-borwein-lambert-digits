import LambertDigits.Foundations.Analytic.RealZeroWindowMass
import LambertDigits.Foundations.Analytic.BernoulliCharacteristic

noncomputable section
open Finset Filter LambertDigits.Digits.Foundation.Resonant
open scoped BigOperators Classical Topology
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence
set_option maxHeartbeats 800000

/-- Paper: zero:local, the variance of the actual
independent active-prime count on the original real scale.
-/
def realZeroVariance (P : Set ℕ) (u N : ℝ) : ℝ :=
  bernoulliVariance (fun p => (p:ℝ)⁻¹) (realZeroActiveWindow P u N)

/-- Paper: zero:local, exact variance decomposition.
-/
theorem realZeroVarianceIdentity (P : Set ℕ) (u N : ℝ) :
    realZeroVariance P u N =
      (∑p∈realZeroActiveWindow P u N,(p:ℝ)⁻¹)-
      ∑p∈realZeroActiveWindow P u N,((p:ℝ)⁻¹)^2 := by
  unfold realZeroVariance bernoulliVariance
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  ring

/-- Paper: zero:local, the full discarded prime-square
mass is bounded by the reciprocal of the literal cutoff.
-/
theorem realZeroPrimeSquareTail (P : Set ℕ) (u N : ℝ) :
    (∑p∈realZeroActiveWindow P u N,((p:ℝ)⁻¹)^2)
      ≤1/(realZeroSmallCutoff P N:ℝ) := by
  calc
    _ ≤∑p∈middleWindow (realZeroSmallCutoff P N) ⌊N^(1/u)⌋₊,
        ((p:ℝ)⁻¹)^2 :=
      sum_le_sum_of_subset_of_nonneg (realZeroActiveWindowSubsetMiddle P u N)
        (fun p _ _ => sq_nonneg _)
    _ ≤1/(realZeroSmallCutoff P N:ℝ) := by
      simpa only [one_div,inv_pow] using
        prime_square_tail_le (z:=⌊N^(1/u)⌋₊) (realZeroSmallCutoffPositive P N)

/-- Paper: zero:local, the actual variance is at least
half the divergent active mass on every sufficiently large real scale.
-/
theorem realZeroVarianceHalf {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {u : ℝ} (hu : 1≤u) :
    ∀ᶠ N : ℝ in atTop,
      4≤activeMass P N ∧ activeMass P N/2≤realZeroVariance P u N := by
  obtain ⟨C,hC,hbound⟩ := realZeroWindowLogLoss hdiv hu
  have hA := activeMass_tendsto_atTop hdiv
  filter_upwards [hbound,hA.eventually_ge_atTop 4,
    hA.eventually (LambertDigits.Pisot.Transfer.eventually_log_loss_le_half (C+Real.log u+1))]
    with N hboundN hAN hsmall
  have hlog : 0≤Real.log (activeMass P N) := Real.log_nonneg (by linarith)
  have hw : (1:ℝ)≤realZeroSmallCutoff P N := by
    exact_mod_cast realZeroSmallCutoffPositive P N
  have hs : (∑p∈realZeroActiveWindow P u N,((p:ℝ)⁻¹)^2)≤1 :=
    (realZeroPrimeSquareTail P u N).trans
      (by simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hw)
  refine ⟨hAN,?_⟩
  rw [realZeroVarianceIdentity]
  linarith

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.realZeroVarianceIdentity
#print axioms LambertDigits.Foundations.Analytic.realZeroPrimeSquareTail
#print axioms LambertDigits.Foundations.Analytic.realZeroVarianceHalf
