import LambertDigits.Certificates.PureExcessAggregation
import LambertDigits.Certificates.PureExcessPairTransfer
import LambertDigits.Certificates.PureExcessSquareMoment

/-! Physical phases are aggregated before the positive part at the original scale. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectPairAggregation
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Collision
open LambertDigits.Binary LambertDigits.Binary.FiniteEncoding PureDirectPairs PureDirectTargets
set_option backward.isDefEq.respectTransparency false

variable {a r t : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k : ℕ)

def classCollisionMeanOnDilations (Y η : ℝ) : ℝ :=
  (∑ γ : FiniteProxyLabel d sites k (phasePeriod r t), ∑ v ∈ words Y η,
    classCollisionMean r t (fun z => finiteProxyLabelHolds d sites k (phasePeriod r t) z γ)
      (N Y/v))/(M Y η : ℝ)

theorem aggregatedCollision_eq_sum_phase (ht : 0 < t)
    (x : FiniteValuationConfig sites d.S₀ k) (u : ℝ) :
    pureAggregatedCollision d sites k r t x u =
      ∑ ξ : Fin (phasePeriod r t), classCollisionMean r t
        (fun n => finiteProxyLabelHolds d sites k (phasePeriod r t) n (x, ξ)) u := by
  unfold pureAggregatedCollision classCollisionMean
  simp_rw [classPairs_eq_pure]
  rw [pureClassPairs_card_eq_sum_phases ht]
  simp only [Nat.cast_sum,sum_div]
  rfl

theorem aggregatedCenter_sum :
    (∑ x : FiniteValuationConfig sites d.S₀ k, pureAggregatedCenter d sites k r t x) =
      squareMass (r := r) (t := t) d sites k / 2 := by
  simp only [pureAggregatedCenter, squareMass, Fintype.sum_prod_type, ← mul_sum]
  ring

/-- The source-pair upper bound needs precisely the aggregated positive excess. -/
theorem classCollisionMeanOnDilations_le_aggregated (ht : 0 < t) (Y : ℝ) :
    classCollisionMeanOnDilations (r := r) (t := t) d sites k Y (1 / 2) ≤
      squareMass (r := r) (t := t) d sites k / 2 + pureAggregatedExcessMean d sites k r t Y := by
  have hM : (0 : ℝ) < M Y (1 / 2) := by
    exact_mod_cast M_pos Y (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hpoint (v : ℕ) :
      (∑ γ : FiniteProxyLabel d sites k (phasePeriod r t),
        classCollisionMean r t (fun n => finiteProxyLabelHolds d sites k (phasePeriod r t) n γ) (N Y / v)) ≤
      squareMass (r := r) (t := t) d sites k / 2 + pureAggregatedExcessSum d sites k r t (N Y / v) := by
    rw [Fintype.sum_prod_type]
    simp_rw [← aggregatedCollision_eq_sum_phase d sites k ht]
    rw [← aggregatedCenter_sum d sites k (r := r) (t := t)]
    unfold pureAggregatedExcessSum
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have hh := le_max_right 0
      (pureAggregatedCollision d sites k r t x (N Y / v) - pureAggregatedCenter d sites k r t x)
    linarith
  have hsum := sum_le_sum (s := words Y (1 / 2)) (fun v _ => hpoint v)
  have hexc : (∑ v ∈ words Y (1 / 2), pureAggregatedExcessSum d sites k r t (N Y / v)) =
      pureAggregatedExcessMean d sites k r t Y * (M Y (1 / 2) : ℝ) := by
    unfold pureAggregatedExcessMean dilationMean
    rw [← words_half_eq_full]
    simp only [N, M]
    exact (div_mul_cancel₀ _ (ne_of_gt hM)).symm
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  rw [hexc] at hsum
  unfold classCollisionMeanOnDilations
  rw [sum_comm]
  apply (div_le_iff₀ hM).mpr
  change (∑ v ∈ words Y (1 / 2), ∑ γ : FiniteProxyLabel d sites k (phasePeriod r t),
    classCollisionMean r t (fun n => finiteProxyLabelHolds d sites k (phasePeriod r t) n γ) (N Y / v)) ≤ _
  dsimp only [M] at hsum ⊢
  nlinarith only [hsum]

end LambertDigits.Certificates.PureDirectPairAggregation

#print axioms LambertDigits.Certificates.PureDirectPairAggregation.classCollisionMeanOnDilations_le_aggregated
