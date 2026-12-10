import LambertDigits.Foundations.Analytic.RealActiveCoverage

/-! The two literal rough-cell assertions of (the corresponding statement), including the
uniform little-o statement on the original real output scale.
-/
noncomputable section
open Finset Filter Real LambertDigits.Averages LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Foundations.Analytic.RealCoverage
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: X:full, the exact class mean and the
literal half-mean shortage with one error tending to zero, uniformly in
all actual cells and retained rows, at every real scale.
-/
theorem realActiveCellFullness {a : ℕ} (data : MStarDataDiv a)
    {angle : ℝ} (hangle : 0 < angle) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ Y : ℝ in atTop,
        let D := data.activeDilation Y
        let Q := LambertDigits.Foundations.Entropy.frameworkModulus D
        let μ := data.activeWindowMass Y
        let b := realActiveVarianceCenter data Y
        let H := poissonCellHeight μ
        let L := RealCoverage.wordLength data.activeScale Y
        ∀ r ∈ Ioc (D/2) D, ∀ c ∈ paperCellNumbers angle μ L H,
          let K := cellWindowLength angle μ b H c
          uniformMean (fun s : Fin Q =>
            ((realCellBase D r s.val angle μ b H c).card : ℝ)) =
              (K : ℝ) * roughDensity D ∧
          uniformMean (fun s : Fin Q =>
            if ((realCellBase D r s.val angle μ b H c).card : ℝ) <
              (1/2 : ℝ) * (K : ℝ) * roughDensity D then (1 : ℝ) else 0) ≤ ε Y := by
  let ε := modelLoss data.activeScale data.activeWindowMass angle
  have hmean := activeMeanBounds data
  refine ⟨ε, modelLossTendstoZero data.activeScale data.activeWindowMass
    hangle data.activeScale_tendsto hmean, ?_⟩
  filter_upwards [realActiveVarianceCenterLtWindowMass data,
    (cellHeightTendsto data.activeScale data.activeWindowMass data.activeScale_tendsto
      hmean).eventually_gt_atTop 0,
    cellWindowLengthBoundsEventually data.activeScale data.activeWindowMass hangle
      data.activeScale_tendsto hmean,
    cellWindowLengthLargeEventually data.activeScale data.activeWindowMass hangle
      data.activeScale_tendsto hmean 1] with Y hbμ hH hK hKpos
  dsimp only
  intro r hr c hc
  let D := data.activeDilation Y
  let Q := LambertDigits.Foundations.Entropy.frameworkModulus D
  let μ := data.activeWindowMass Y
  let b := realActiveVarianceCenter data Y
  let H := poissonCellHeight μ
  let K := cellWindowLength angle μ b H c
  have hμ : 0 ≤ μ := data.activeWindowMass_nonneg Y
  have hb : 0 ≤ b := realActiveVarianceCenterNonneg data Y
  have hr0 : 0 < r := by have := (mem_Ioc.mp hr).1; omega
  have hQ : 0 < Q := LambertDigits.Foundations.Entropy.framework_modulus_pos D
  have hdiv : r * roughPeriod D ∣ Q := by
    dsimp only [Q]
    rw [Pisot.framework_modulus_eq_dilation_crt_modulus]
    exact dilation_mul_roughPeriod_dvd_modulus hr0 (mem_Ioc.mp hr).2
  have hK0 : 0 < K := by
    have hh := hKpos b c
    change 1 ≤ K at hh
    omega
  refine ⟨realCellBaseMean hangle hμ hb hbμ hH hc hr0 hQ hdiv, ?_⟩
  have hρ : 0 < roughDensity D := by
    rw [← activeRoughnessEq data Y]
    exact roughnessPos data.activeScale Y
  have hsmall := realCellBaseShortage hangle hμ hb hbμ hH hc hr0 hQ hdiv hK0
  have hmono : uniformMean (fun s : Fin Q =>
      if ((realCellBase D r s.val angle μ b H c).card : ℝ) <
        (1/2 : ℝ) * (K : ℝ) * roughDensity D then (1 : ℝ) else 0) ≤
    uniformMean (fun s : Fin Q =>
      if ((realCellBase D r s.val angle μ b H c).card : ℝ) <
        (3/5 : ℝ) * (K : ℝ) * roughDensity D then (1 : ℝ) else 0) := by
    unfold uniformMean
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro s _
    have hm : 0 ≤ (K : ℝ) * roughDensity D := mul_nonneg (Nat.cast_nonneg _) hρ.le
    split_ifs <;> norm_num at * <;> nlinarith
  have hcost := cellModelLossLe data.activeScale data.activeWindowMass hangle hH
    (roughnessPos data.activeScale Y) (hK b c).1
  have hlast : 7 / ((K : ℝ) * roughDensity D) ≤ ε Y := by
    rw [activeRoughnessEq data Y] at hcost
    change 7 / ((K : ℝ) * roughDensity D) +
      exp (-(((K : ℝ) * roughDensity D) / 2 *
        (tolerance data.activeScale Y : ℝ) * centralPoissonConstant / (H : ℝ))) +
      8 / (((K : ℝ) * roughDensity D) * centralPoissonConstant) ≤ ε Y at hcost
    have he := exp_pos (-(((K : ℝ) * roughDensity D) / 2 *
      (tolerance data.activeScale Y : ℝ) * centralPoissonConstant / (H : ℝ)))
    have hz : 0 ≤ 8 / (((K : ℝ) * roughDensity D) * centralPoissonConstant) :=
      div_nonneg (by norm_num) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hρ.le)
        centralPoissonConstant_pos.le)
    linarith
  exact (hmono.trans hsmall).trans hlast

end LambertDigits.Foundations.Analytic
