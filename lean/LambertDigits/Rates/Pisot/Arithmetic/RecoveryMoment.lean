import LambertDigits.Rates.Pisot.Arithmetic.RecoverySource

/-! # The literal bilateral moment budget at the optimized scale

Both spectral tails and the far forward tail
refer to the same actual source and the same common cut.
-/
noncomputable section
open Finset Filter LambertDigits.Foundations.Entropy LambertDigits.Normality.Divergence LambertDigits.Pisot.Transfer
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a q : ℕ}

/-- The actual forward iterate of the error of one common bilateral cut. -/
def recoveryDelta (d : MStarDataDiv a) (padding : ℝ)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ))
    (β : ℝ) (u : ℕ → ℤ) (v w : Fin q → ℝ) (Y n e k : ℕ) : Fin q → ℝ :=
  (E^k) (bilateralTruncationError β u v (fun j => (E^j) w)
    (LambertDigits.Arithmetic.Model.coverIndex e n) (multiplicativeLPrime d padding Y)
    (multiplicativeH d padding Y))

/-- The complete explicit moment majorant, including both spectral
geometric denominators and the actual far-source tail. -/
def recoveryMomentMajorant (d : MStarDataDiv a)
    (β B ρ padding C₁ C₂ : ℝ) (v : Fin q → ℝ) (Y : ℕ) : ℝ :=
  ‖v‖ ^ d.tailExponent *
    (activePisotMoment d C₁ (multiplicativeN d padding Y) (multiplicativeD d padding Y) *
      ((β ^ d.tailExponent)⁻¹) ^ (multiplicativeH d padding Y + 1) /
        (1 - (β ^ d.tailExponent)⁻¹) +
      (2*C₂*(β ^ d.tailExponent)⁻¹) *
        natTail (fun j : ℕ => ((j : ℝ)+1) *
          (Real.sqrt ((β ^ d.tailExponent)⁻¹)) ^ j) (multiplicativeN d padding Y)) +
    activePisotMoment d C₁ (multiplicativeN d padding Y) (multiplicativeD d padding Y) *
      B ^ d.tailExponent *
      ((ρ ^ d.tailExponent) ^ (multiplicativeH d padding Y + 1) /
        (1 - ρ ^ d.tailExponent))

theorem recoveryMomentMajorant_nonneg (d : MStarDataDiv a)
    {β B ρ padding C₁ C₂ : ℝ} (v : Fin q → ℝ) (hβ : 1 < β)
    (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (Y : ℕ) :
    0 ≤ recoveryMomentMajorant d β B ρ padding C₁ C₂ v Y := by
  have hβpow := Real.one_lt_rpow hβ d.tailExponent_pos
  have hdenβ : 0 < 1 - (β ^ d.tailExponent)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ hβpow)
  have hdenρ : 0 < 1 - ρ ^ d.tailExponent :=
    sub_pos.mpr (Real.rpow_lt_one hρ0.le hρ1 d.tailExponent_pos)
  have htail := natTail_nonneg
    (fun j : ℕ => show 0 ≤ ((j : ℝ)+1) * (Real.sqrt ((β ^ d.tailExponent)⁻¹))^j by positivity)
    (multiplicativeN d padding Y)
  unfold recoveryMomentMajorant activePisotMoment
  positivity

/-- The displayed moment majorant bounds every
actual retained row and forward time; no moment hypothesis remains. -/
theorem exists_recoveryMoment_bound (d : MStarDataDiv a) (padding : ℝ)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) {β B ρ : ℝ}
    (hβ : 1 < β) (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {v : Fin q → ℝ} (hv : E v = β • v) (w : Fin q → ℝ)
    (hdecay : ∀ j, ‖(E ^ j) w‖ ≤ B * ρ ^ j) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ Y : ℕ in atTop,
      ∀ e ∈ dilations (multiplicativeD d padding Y), ∀ k : ℕ,
        k ≤ multiplicativeEll d padding Y →
        (∑ n ∈ (recoverySourceSample d padding Y).s,
          (recoverySourceSample d padding Y).w n *
            ‖recoveryDelta d padding E β u v w Y n e k‖ ^ d.tailExponent) ≤
          recoveryMomentMajorant d β B ρ padding C₁ C₂ v Y := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hbound⟩ :=
    exists_pisotCommonTruncation_momentBound d hu E hβ hB hρ0 hρ1 hv w hdecay
  refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
  filter_upwards [recoverySourceSample_eventually d padding,
    (LambertDigits.Rates.Arithmetic.N_tendsto d).eventually_gt_atTop 0,
    four_modulus_le_sample_eventually d padding,
    recovery_source_geometry_eventually d padding] with Y hS hN hQ hgeom
  intro e he k hk
  exact hbound (recoverySourceSample d padding Y) (multiplicativeN d padding Y)
    (LambertDigits.Rates.Arithmetic.Q d Y) (multiplicativeD d padding Y) e
    (multiplicativeEll d padding Y) k (multiplicativeH d padding Y)
    hS.1 hS.2 (by exact_mod_cast hN) (LambertDigits.Rates.Arithmetic.Q_pos d Y)
    (dilatation_pos he) (dilatation_le he) hQ
    (fun n hn => hgeom.2 e he n (hS.1 ▸ hn)) hk hgeom.1

end LambertDigits.Rates.Pisot.Arithmetic

#print axioms LambertDigits.Rates.Pisot.Arithmetic.exists_recoveryMoment_bound
