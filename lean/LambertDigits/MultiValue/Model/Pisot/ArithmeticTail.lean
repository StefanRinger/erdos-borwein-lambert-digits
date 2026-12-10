import LambertDigits.MultiValue.Model.Pisot.MomentBound
import LambertDigits.Normality.Divergence.PisotArithmeticTail

/-! Uniform recovery error for every actual retained row and forward iterate. -/
noncomputable section
open Filter Finset LambertDigits.Pisot.Transfer
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model
open LambertDigits.Normality.Divergence (pisotTruncationDelta pisotTruncationMajorant
  pisotTruncationMajorant_nonneg pisotTruncationMajorant_tendsto_zero)

/-- A proved vanishing error bound uniform
    in every actual retained dilation and forward time. The coefficient
    moments, exact two-stage source and literal common cut are all closed.
-/
theorem exists_pisotArithmeticTail_bound {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) {β B ρ c : ℝ}
    (hβ : 1 < β) (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hc : 0 < c) (hcβ : c ≤ Real.log β) (hcρ : c ≤ -Real.log ρ)
    {v : Fin q → ℝ} (hv : E v = β • v) (w : Fin q → ℝ)
    (hdecay : ∀ j, ‖(E ^ j) w‖ ≤ B * ρ ^ j) :
    ∃ err : ℕ → ℝ, (∀ Y, 0 ≤ err Y) ∧ Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ Y : ℕ in atTop,
      ∀ e ∈ LambertDigits.Foundations.Entropy.dilations (d.dilationNat Y), ∀ k : ℕ, k ≤ d.wordLengthNat Y →
        (∑ n ∈ (d.majorantModel.pisotArithmeticSourceSample Y).s,
          (d.majorantModel.pisotArithmeticSourceSample Y).w n *
            ‖pisotTruncationDelta d.majorantModel E β u v w c Y n e k‖ ^ d.tailExponent) ≤ err Y := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hbound⟩ :=
    exists_pisotCommonTruncation_momentBound d hu E hβ hB hρ0 hρ1 hv w hdecay
  refine ⟨pisotTruncationMajorant d.majorantModel β B ρ c C₁ C₂ v,
    pisotTruncationMajorant_nonneg d.majorantModel v hβ hB hρ0 hρ1 hC₁.le hC₂.le,
    pisotTruncationMajorant_tendsto_zero d.majorantModel v hβ hρ0 hρ1 hc hcβ hcρ hC₁.le, ?_⟩
  filter_upwards [d.majorantModel.eventually_pisotArithmeticSourceSample,
    d.activeSampleSizeNat_tendsto.eventually_gt_atTop 0,
    d.majorantModel.eventually_four_modulusNat_le_sampleSize,
    d.majorantModel.eventually_pisot_commonCut_source_bounds hc] with Y hS hN hQ hgeom
  intro e he k hk
  exact hbound (d.majorantModel.pisotArithmeticSourceSample Y) (d.activeSampleSizeNat Y)
    (d.modulusNat Y) (d.dilationNat Y) e (d.wordLengthNat Y) k (d.majorantModel.pisotPaddingNat c Y)
    hS.1 hS.2 hN (d.modulusNat_pos Y) (LambertDigits.Foundations.Entropy.dilatation_pos he)
    (LambertDigits.Foundations.Entropy.dilatation_le he) hQ
    (fun n hn => (hgeom.2 e he n (hS.1 ▸ hn)).2) hk hgeom.1

#print axioms exists_pisotArithmeticTail_bound
end LambertDigits.MultiValue.Model
