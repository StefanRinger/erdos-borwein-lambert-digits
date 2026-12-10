import LambertDigits.Additive.NonlinearKernelRates
import LambertDigits.Additive.PhaseKernelLimits

/-! # Closed uniform void kernel for the true nonlinear geometry -/
noncomputable section
open Filter Real LambertDigits.Arithmetic.Model
open scoped Topology
namespace LambertDigits.Additive.Nonlinear
open LambertDigits.Arithmetic.Model.PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
floor-power atom envelope and the original quadratic co-degree close
all finite void-kernel errors uniformly in the genuine field. -/
theorem voidCriterion {alpha : ℝ} (ha : 1/2 < alpha)
    (A r β : ℝ) (hA : 0 ≤ A) (hr : 0 ≤ r) (hβ : 0 ≤ β)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ {S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
        (I c mStar : ℕ) (m : S → Fin k → ℕ),
        Geometry F I c mStar m → 0 < J →
        (I : ℝ)/J ≤ r → (c : ℝ) ≤ (B1 Y+1)^2 →
        (mStar : ℝ) ≤ m1 Y →
        F.Kbar/J ≤ A*rhoMajorant Y*Real.log ((w Y : ℝ)+1) →
        (∀ s i a, F.referenceHitMass s i a ≤ atomEnvelope alpha Y) →
        F.b ≤ β+δ → Real.exp (-β)-ε ≤ F.empty := by
  obtain ⟨B,hB,δ,hδ,hlast⟩ := phaseVoidLowerBound β hβ ε hε
  let κ : ℝ → ℝ := fun Y => A*rhoMajorant Y*Real.log ((w Y : ℝ)+1)
  let χ : ℝ → ℝ := fun Y => (B1 Y+1)^2*κ Y
  let σ : ℝ → ℝ := fun Y => r*Real.sqrt (atomEnvelope alpha Y)+
    3*m1 Y*κ Y/Real.log (1/atomEnvelope alpha Y)
  have hκ (Y : ℝ) : 0 ≤ κ Y :=
    mul_nonneg (mul_nonneg hA (rho_majorant_nonneg Y)) (log_w_nonneg Y)
  have hχ (Y : ℝ) : 0 ≤ χ Y := mul_nonneg (sq_nonneg _) (hκ Y)
  have hχlim : Tendsto χ atTop (𝓝 0) := by
    have h := quadraticEntropyRateTendsto.const_mul A
    simp only [mul_zero] at h
    apply h.congr
    intro Y
    dsimp [χ,κ]
    ring
  have hσlim : Tendsto σ atTop (𝓝 0) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp (atomEnvelopeTendsto ha)
    simp only [Real.sqrt_zero] at hs
    have h := (hs.const_mul r).add ((antipinningRateTendsto ha).const_mul (3*A))
    simp only [mul_zero,add_zero] at h
    apply h.congr
    intro Y
    dsimp [σ,κ]
    ring
  have hΔlim : Tendsto (fun Y : ℝ => 2*B*χ Y+4*B*Real.sqrt (r*χ Y)) atTop (𝓝 0) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp (hχlim.const_mul r)
    simp only [mul_zero,Real.sqrt_zero] at hs
    simpa only [Function.comp_def,mul_zero,add_zero] using
      (hχlim.const_mul (2*B)).add (hs.const_mul (4*B))
  have hsδ := hσlim.const_mul (4*B)
  simp only [mul_zero] at hsδ
  have hready : ∀ᶠ Y : ℝ in atTop,
      0 < atomEnvelope alpha Y ∧ atomEnvelope alpha Y ≤ Real.exp (-6) ∧
      0 ≤ m1 Y ∧ 0 < Real.log (1/atomEnvelope alpha Y) ∧
      2*B*χ Y+4*B*Real.sqrt (r*χ Y) ≤ δ ∧ 4*B*σ Y ≤ δ := by
    filter_upwards [scaleTendsto.eventually_gt_atTop 0,
      (atomEnvelopeTendsto ha).eventually (ge_mem_nhds (Real.exp_pos (-6))),
      nu_tendsto.eventually_ge_atTop 16,atomLogLowerEventually ha,
      hΔlim.eventually (ge_mem_nhds hδ),hsδ.eventually (ge_mem_nhds hδ)]
      with Y hlam heta hnu hlog hΔ hs
    have hden : 0 < (powerAtomDecayExponent alpha/2)*nu Y :=
      mul_pos (half_pos (atomDecayPositive ha)) (by linarith)
    refine ⟨powerPoissonAtomEnvelopePositive (by linarith : 0 < alpha) hlam,
      heta,?_,hden.trans_le hlog,hΔ,hs⟩
    exact Real.rpow_nonneg (by linarith : 0 ≤ nu Y) _
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp hready
  refine ⟨δ,hδ,Y₀,?_⟩
  intro Y hY S inst J k F I c mStar m hgeo hJ hI hc hm hK hq hb
  obtain ⟨heta,he,hM,hlog,hΔ,hs⟩ := hY₀ Y hY
  have hK0 : 0 ≤ F.Kbar/J := div_nonneg F.Kbar_nonneg (Nat.cast_nonneg _)
  have hcK : (c : ℝ)*F.Kbar/J ≤ χ Y := by
    calc
      _ = (c : ℝ)*(F.Kbar/J) := by ring
      _ ≤ (B1 Y+1)^2*κ Y := mul_le_mul hc hK hK0 (sq_nonneg _)
      _ = _ := rfl
  have hD := phaseDeltaNormalizedBound F I c hJ (by linarith : 0 ≤ B) (hχ Y) hr hI hcK
  have hS := phaseS2NormalizedBound F I mStar (hκ Y) hK hm hM hI hlog
  have hscaled : 4*B*F.s2Star I mStar (atomEnvelope alpha Y)/J ≤ δ := by
    have h := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ 4*B)
    calc
      _ = (4*B)*(F.s2Star I mStar (atomEnvelope alpha Y)/J) := by ring
      _ ≤ 4*B*σ Y := h
      _ ≤ δ := hs
  exact hlast F I c mStar m hgeo hJ (atomEnvelope alpha Y)
    heta he hq F.Kbar_nonneg hb (hD.trans hΔ) hscaled

end LambertDigits.Additive.Nonlinear
