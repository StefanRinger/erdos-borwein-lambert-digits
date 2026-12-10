import LambertDigits.Normality.Divergence.PisotSourceGeometry

/-! Uniform recovery error for every actual retained row and forward iterate. -/
noncomputable section
open Filter Finset LambertDigits.Pisot.Transfer
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence

/-- Paper: lem:truncation (Lemma A.12), the actual error from one
    common bilateral cut at an actual dilated arithmetic site. -/
def pisotTruncationDelta {a q : ℕ} (d : MStarDataDiv a)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ))
    (β : ℝ) (u : ℕ → ℤ) (v w : Fin q → ℝ) (c : ℝ)
    (Y n e k : ℕ) : Fin q → ℝ :=
  (E ^ k) (bilateralTruncationError β u v (fun j => (E ^ j) w)
    (LambertDigits.Arithmetic.Model.coverIndex e n) (d.wordLengthNat Y + d.pisotPaddingNat c Y)
    (d.pisotPaddingNat c Y))

/-- Paper: lem:truncation (Lemma A.12), nonnegativity of the full
    literal error majorant, including both spectral denominators. -/
theorem pisotTruncationMajorant_nonneg {a q : ℕ} (d : MStarDataDiv a)
    {β B ρ c C₁ C₂ : ℝ} (v : Fin q → ℝ) (hβ : 1 < β)
    (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (Y : ℕ) :
    0 ≤ pisotTruncationMajorant d β B ρ c C₁ C₂ v Y := by
  have hβpow := Real.one_lt_rpow hβ d.tailExponent_pos
  have hdenβ : 0 < 1 - (β ^ d.tailExponent)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ hβpow)
  have hdenρ : 0 < 1 - ρ ^ d.tailExponent :=
    sub_pos.mpr (Real.rpow_lt_one hρ0.le hρ1 d.tailExponent_pos)
  have htail := natTail_nonneg
    (fun j : ℕ => show 0 ≤ ((j : ℝ)+1) * (Real.sqrt ((β ^ d.tailExponent)⁻¹))^j by positivity)
    (d.activeSampleSizeNat Y)
  unfold pisotTruncationMajorant activePisotMoment
  positivity

/-- Paper: thm:J (Theorem 7.1), a proved vanishing error bound uniform
    in every actual retained dilation and forward time. The coefficient
    moments, exact two-stage source and literal common cut are all closed. -/
theorem exists_pisotArithmeticTail_bound {a q : ℕ} (d : MStarDataDiv a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) {β B ρ c : ℝ}
    (hβ : 1 < β) (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hc : 0 < c) (hcβ : c ≤ Real.log β) (hcρ : c ≤ -Real.log ρ)
    {v : Fin q → ℝ} (hv : E v = β • v) (w : Fin q → ℝ)
    (hdecay : ∀ j, ‖(E ^ j) w‖ ≤ B * ρ ^ j) :
    ∃ err : ℕ → ℝ, (∀ Y, 0 ≤ err Y) ∧ Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ Y : ℕ in atTop,
      ∀ e ∈ LambertDigits.Foundations.Entropy.dilations (d.dilationNat Y), ∀ k : ℕ, k ≤ d.wordLengthNat Y →
        (∑ n ∈ (d.pisotArithmeticSourceSample Y).s,
          (d.pisotArithmeticSourceSample Y).w n *
            ‖pisotTruncationDelta d E β u v w c Y n e k‖ ^ d.tailExponent) ≤ err Y := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hbound⟩ :=
    exists_pisotCommonTruncation_momentBound d hu E hβ hB hρ0 hρ1 hv w hdecay
  refine ⟨pisotTruncationMajorant d β B ρ c C₁ C₂ v,
    pisotTruncationMajorant_nonneg d v hβ hB hρ0 hρ1 hC₁.le hC₂.le,
    pisotTruncationMajorant_tendsto_zero d v hβ hρ0 hρ1 hc hcβ hcρ hC₁.le, ?_⟩
  filter_upwards [d.eventually_pisotArithmeticSourceSample,
    d.activeSampleSizeNat_tendsto.eventually_gt_atTop 0,
    d.eventually_four_modulusNat_le_sampleSize,
    d.eventually_pisot_commonCut_source_bounds hc] with Y hS hN hQ hgeom
  intro e he k hk
  exact hbound (d.pisotArithmeticSourceSample Y) (d.activeSampleSizeNat Y)
    (d.modulusNat Y) (d.dilationNat Y) e (d.wordLengthNat Y) k (d.pisotPaddingNat c Y)
    hS.1 hS.2 hN (d.modulusNat_pos Y) (LambertDigits.Foundations.Entropy.dilatation_pos he)
    (LambertDigits.Foundations.Entropy.dilatation_le he) hQ
    (fun n hn => (hgeom.2 e he n (hS.1 ▸ hn)).2) hk hgeom.1

#print axioms exists_pisotArithmeticTail_bound
end LambertDigits.Normality.Divergence
