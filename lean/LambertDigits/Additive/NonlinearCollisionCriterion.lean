import LambertDigits.Additive.NonlinearKernelRates
import LambertDigits.Additive.PhaseCollisionKernel

/-! # A correlation-free collision criterion for the true nonlinear field -/
noncomputable section
open Filter Real LambertDigits.Arithmetic.Model
open scoped Topology
namespace LambertDigits.Additive.Nonlinear
open LambertDigits.Arithmetic.Model.PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the genuine
floor-power atom envelope and the original squared co-degree close the
finite collision kernel without a correlation hypothesis. -/
theorem collisionCriterion {alpha : ℝ} (ha : 1/2<alpha)
    (A r β : ℝ) (hA : 0≤A) (hr : 0≤r) (hβ : 0≤β)
    (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∃ Y₀ : ℝ,∀ Y : ℝ,Y₀≤Y →
      ∀ {S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
        (I c mStar : ℕ) (m : S → Fin k → ℕ),
        Geometry F I c mStar m → 0<J →
        (I : ℝ)/J≤r → (c : ℝ)≤(B1 Y+1)^2 →
        (mStar : ℝ)≤m1 Y →
        F.Kbar/J≤A*rhoMajorant Y*Real.log ((w Y : ℝ)+1) →
        (∀ s i a,F.referenceHitMass s i a≤atomEnvelope alpha Y) →
        β-δ≤F.b → β^2-ε≤F.Ptwo/J := by
  let δ : ℝ := ε/(4*β+4)
  have hden : 0<4*β+4 := by linarith
  have hδ : 0<δ := div_pos hε hden
  have hδeq : (4*β+4)*δ=ε := by dsimp [δ]; field_simp
  have hδsmall : 2*β*δ≤ε/2 := by nlinarith
  let κ : ℝ → ℝ := fun Y => A*rhoMajorant Y*Real.log ((w Y : ℝ)+1)
  let χ : ℝ → ℝ := fun Y => (B1 Y+1)^2*κ Y
  let σ : ℝ → ℝ := fun Y => r*Real.sqrt (atomEnvelope alpha Y)+
    3*m1 Y*κ Y/Real.log (1/atomEnvelope alpha Y)
  have hκ (Y : ℝ) : 0≤κ Y :=
    mul_nonneg (mul_nonneg hA (rho_majorant_nonneg Y)) (log_w_nonneg Y)
  have hχ (Y : ℝ) : 0≤χ Y := mul_nonneg (sq_nonneg _) (hκ Y)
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
  have herrlim : Tendsto (fun Y : ℝ => σ Y+2*χ Y+
      4*Real.sqrt ((β+2)*r*χ Y)) atTop (𝓝 0) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp
      (hχlim.const_mul ((β+2)*r))
    simp only [mul_zero,Real.sqrt_zero] at hs
    simpa only [Function.comp_def,mul_zero,add_zero] using
      (hσlim.add (hχlim.const_mul 2)).add (hs.const_mul 4)
  have hready : ∀ᶠ Y : ℝ in atTop,
      0<atomEnvelope alpha Y ∧ atomEnvelope alpha Y≤Real.exp (-6) ∧
      0≤m1 Y ∧ 0<Real.log (1/atomEnvelope alpha Y) ∧
      σ Y+2*χ Y+4*Real.sqrt ((β+2)*r*χ Y)≤ε/2 := by
    filter_upwards [scaleTendsto.eventually_gt_atTop 0,
      (atomEnvelopeTendsto ha).eventually (ge_mem_nhds (Real.exp_pos (-6))),
      nu_tendsto.eventually_ge_atTop 16,atomLogLowerEventually ha,
      herrlim.eventually (ge_mem_nhds (by linarith : 0<ε/2))]
      with Y hlam heta hnu hlog herr
    have hpositive : 0<(powerAtomDecayExponent alpha/2)*nu Y :=
      mul_pos (half_pos (atomDecayPositive ha)) (by linarith)
    refine ⟨powerPoissonAtomEnvelopePositive (by linarith : 0<alpha) hlam,
      heta,?_,hpositive.trans_le hlog,herr⟩
    exact Real.rpow_nonneg (by linarith : 0≤nu Y) _
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp hready
  refine ⟨δ,hδ,Y₀,?_⟩
  intro Y hY S inst J k F I c mStar m hgeo hJ hI hc hm hK hq hb
  obtain ⟨heta,he,hM,hlog,herr⟩ := hY₀ Y hY
  have hK0 : 0≤F.Kbar/J := div_nonneg F.Kbar_nonneg (Nat.cast_nonneg _)
  have hcK : (c : ℝ)*F.Kbar/J≤χ Y := by
    calc
      _ = (c : ℝ)*(F.Kbar/J) := by ring
      _ ≤ (B1 Y+1)^2*κ Y := mul_le_mul hc hK hK0 (sq_nonneg _)
      _ = _ := rfl
  have hS := phaseS2NormalizedBound F I mStar (hκ Y) hK hm hM hI hlog
  have hkernel := phaseCollisionNormalizedLowerBound F I c mStar m hgeo hJ
    (atomEnvelope alpha Y) heta he hq β (σ Y) (χ Y) r hβ (hχ Y) hr hI hS hcK
  have hmean := mul_le_mul_of_nonneg_left hb (by positivity : 0≤2*β)
  linarith

end LambertDigits.Additive.Nonlinear

#print axioms LambertDigits.Additive.Nonlinear.collisionCriterion
