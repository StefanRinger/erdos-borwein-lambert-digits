import LambertDigits.MultiValue.Model.Pisot.ExpectedGain
import LambertDigits.MultiValue.Model.Pisot.CouplingRates

/-! # Closed gain of the actual adaptive signed multivalue source

both forward coverage and the exact change to the
signed source are proved for the same selected full-card record.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.MultiValue.Model.Exponential
open scoped Classical Topology BigOperators
namespace LambertDigits.MultiValue.Model.Pisot
open Exponential.AdaptiveParameters
variable {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)

/-- the true signed mean gain has a lower ratio tending
to one, with no remaining coverage or coupling premise.
-/
theorem exists_multiplicative_gain_mean_rate (p : WindowPivot d) {β κ atomConstant : ℝ}
    (hβ : 1 < β) (hκ : 0 < κ) (hc : 0 < atomConstant) :
    ∃ rho : ℕ → ℝ, Tendsto rho atTop (𝓝 1) ∧
      ∀ᶠ Y in atTop, rho Y *
        ((Fintype.card (multiplicativeDilation d Y) : ℝ) * multiplicativeEll d Y) *
          Real.logb 2 β ≤
        multiplicativeGainMean d (p.atomTheta κ atomConstant) (p.realSelection β κ) Y := by
  let theta := p.atomTheta κ atomConstant
  let P := p.realSelection β κ
  let C := multiplicativePivotData d theta
  have hparam := multiplicative_pivot_data_parameter d theta
  have hcoeff : C.CoefficientIdentity := multiplicative_arithmetic_data_coefficients d _ _
  have htheta := p.atomTheta_between_zero_one_eventually hκ hc
  obtain ⟨A, hA, hlim, hforward⟩ := real_actualCubeMeanGain_lower_eventually C
    hparam hcoeff hβ p hκ hc rfl
  let rho : ℕ → ℝ := fun Y => p.realCoverageScoreLower β κ A atomConstant Y -
    p.realCouplingGainPenalty β κ atomConstant Y
  refine ⟨rho, ?_, ?_⟩
  · simpa only [sub_zero] using hlim.sub (p.realCouplingGainPenalty_tendsto β κ hc)
  · filter_upwards [hforward, eventually_multiplicative_gain_comparison d theta P htheta,
      htheta, LambertDigits.Normality.Divergence.Pisot.eventually_J_le_four_ell d.majorantModel,
      d.wordLengthNat_tendsto.eventually_gt_atTop 0]
      with Y hf hcompare hθ hJ hL
    let M : ℝ := Fintype.card (multiplicativeDilation d Y)
    let L : ℝ := multiplicativeEll d Y
    let cap : ℝ := M * L * Real.logb 2 β
    have hM : 0 < M := by
      apply Nat.cast_pos.mpr
      rw [Fintype.card_coe, Nat.card_Ioc]
      have hD : 0 < multiplicativeD d Y := d.dilationNat_pos Y
      change 0 < multiplicativeD d Y - multiplicativeD d Y / 2
      omega
    have hL' : 0 < L := Nat.cast_pos.mpr hL
    have hcap : 0 < cap := multiplicative_entropy_magnitude_pos d hβ hL
    have hJ' : (multiplicativeLPrime d Y : ℝ) ≤ 4 * L := hJ
    have hcost := LambertDigits.Normality.Divergence.Pisot.normalized_two_couplings_cost_le hβ
      ⟨hθ.1, hθ.2.le⟩ hM hL' hJ' (lambdaValue := multiplicativeLambda d Y)
    have hcompare' := div_le_div_of_nonneg_right hcompare hcap.le
    rw [add_div] at hcompare'
    have htotal : p.realCoverageScoreLower β κ A atomConstant Y ≤
        multiplicativeGainMean d theta P Y / cap + p.realCouplingGainPenalty β κ atomConstant Y :=
      hf.trans (hcompare'.trans (add_le_add le_rfl hcost))
    have hr : rho Y ≤ multiplicativeGainMean d theta P Y / cap := by
      dsimp only [rho]
      linarith
    have hm := (le_div_iff₀ hcap).mp hr
    simpa only [cap, M, L, mul_assoc] using hm

/-- the exact actual binary gain deficit tends to zero.
All active classes are allowed; no independence condition is imposed.
-/
theorem multiplicative_gain_error_tendsto (p : WindowPivot d) {β κ atomConstant : ℝ}
    (hβ : 1 < β) (hκ : 0 < κ) (hc : 0 < atomConstant) :
    Tendsto (multiplicativeGainError d (p.atomTheta κ atomConstant) (p.realSelection β κ) β)
      atTop (𝓝 0) := by
  obtain ⟨rho, hlim, hgain⟩ := exists_multiplicative_gain_mean_rate d p hβ hκ hc
  have hu : Tendsto (fun Y => max (0 : ℝ) (1 - rho Y)) atTop (𝓝 0) := by
    simpa only [sub_self, max_self] using
      (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).max
        (hlim.const_sub 1)
  apply squeeze_zero'
    (Eventually.of_forall (multiplicative_gain_error_nonneg d _ _ β)) _ hu
  filter_upwards [hgain, d.wordLengthNat_tendsto.eventually_gt_atTop 0] with Y hY hL
  have hcap := multiplicative_entropy_magnitude_pos d hβ hL
  have hr : rho Y ≤
      multiplicativeGainMean d (p.atomTheta κ atomConstant) (p.realSelection β κ) Y /
        ((Fintype.card (multiplicativeDilation d Y) : ℝ) * multiplicativeEll d Y * Real.logb 2 β) := by
    apply (le_div_iff₀ hcap).mpr
    simpa only [mul_assoc] using hY
  exact max_le_max le_rfl (sub_le_sub_left hr 1)

#print axioms exists_multiplicative_gain_mean_rate
#print axioms multiplicative_gain_error_tendsto
end LambertDigits.MultiValue.Model.Pisot
