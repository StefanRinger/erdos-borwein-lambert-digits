import LambertDigits.Additive.GroupedKernelRates
import LambertDigits.Additive.PhaseKernelLimits

/-! # The correlation-free grouped void kernel at its actual intensity -/
noncomputable section
open Filter Real LambertDigits.Arithmetic.Model
open scoped Topology
namespace LambertDigits.Additive.GroupedTame
open LambertDigits.Arithmetic.Model.PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
genuine grouped atom envelope and linear co-degree close all finite
void-kernel errors, uniformly in the full coupled field. -/
theorem voidCriterion (A G r β : ℝ) (hA : 0≤A) (hG : 0≤G)
    (hr : 0≤r) (hβ : 0≤β) (ε : ℝ) (hε : 0<ε) :
    ∃δ : ℝ,0<δ ∧ ∃Y₀ : ℝ,∀Y : ℝ,Y₀≤Y →
      ∀{S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
        (I c mStar : ℕ) (m : S → Fin k → ℕ),
        Geometry F I c mStar m → 0<J →
        (I : ℝ)/J≤r → (c : ℝ)≤G*(2*B1 Y+1) →
        (mStar : ℝ)≤m1 Y →
        F.Kbar/J≤A*rhoMajorant Y*Real.log ((w Y : ℝ)+1) →
        (∀s i a,F.referenceHitMass s i a≤atomEnvelope Y) →
        F.b≤β+δ → Real.exp (-β)-ε≤F.empty := by
  obtain ⟨B,hB,δ,hδ,hlast⟩ := phaseVoidLowerBound β hβ ε hε
  let κ : ℝ → ℝ := fun Y => A*rhoMajorant Y*Real.log ((w Y : ℝ)+1)
  let χ : ℝ → ℝ := fun Y => G*(2*B1 Y+1)*κ Y
  let σ : ℝ → ℝ := fun Y => r*Real.sqrt (atomEnvelope Y)+
    3*m1 Y*κ Y/Real.log (1/atomEnvelope Y)
  have hκ (Y : ℝ) : 0≤κ Y :=
    mul_nonneg (mul_nonneg hA (rho_majorant_nonneg Y)) (log_w_nonneg Y)
  have hχ (Y : ℝ) : 0≤χ Y :=
    mul_nonneg (mul_nonneg hG (by unfold B1; positivity)) (hκ Y)
  have hχlim : Tendsto χ atTop (𝓝 0) := by
    have h := codegree_budget_rate_tendsto.const_mul (G*A)
    simp only [mul_zero] at h
    apply h.congr
    intro Y
    dsimp [χ,κ]
    ring
  have hσlim : Tendsto σ atTop (𝓝 0) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp atomEnvelopeTendsto
    simp only [Real.sqrt_zero] at hs
    have h := (hs.const_mul r).add (antipinningRateTendsto.const_mul (3*A))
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
  have hready : ∀ᶠY : ℝ in atTop,
      0<atomEnvelope Y ∧ atomEnvelope Y≤Real.exp (-6) ∧
      0≤m1 Y ∧ 0<Real.log (1/atomEnvelope Y) ∧
      2*B*χ Y+4*B*Real.sqrt (r*χ Y)≤δ ∧ 4*B*σ Y≤δ := by
    filter_upwards [poisson_mean_tendsto.eventually_gt_atTop 0,
      atomEnvelopeTendsto.eventually (ge_mem_nhds (Real.exp_pos (-6))),
      nu_tendsto.eventually_ge_atTop 16,atomLogLowerEventually,
      hΔlim.eventually (ge_mem_nhds hδ),hsδ.eventually (ge_mem_nhds hδ)]
      with Y hμ heta hnu hlog hΔ hs
    refine ⟨atomEnvelopePositive hμ,heta,?_,by linarith,hΔ,hs⟩
    exact Real.rpow_nonneg (by linarith : 0≤nu Y) _
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp hready
  refine ⟨δ,hδ,Y₀,?_⟩
  intro Y hY S inst J k F I c mStar m hgeo hJ hI hc hm hK hq hb
  obtain ⟨heta,he,hM,hlog,hΔ,hs⟩ := hY₀ Y hY
  have hK0 : 0≤F.Kbar/J := div_nonneg F.Kbar_nonneg (Nat.cast_nonneg _)
  have hcK : (c : ℝ)*F.Kbar/J≤χ Y := by
    calc
      _ = (c : ℝ)*(F.Kbar/J) := by ring
      _ ≤ (G*(2*B1 Y+1))*κ Y := mul_le_mul hc hK hK0
        (mul_nonneg hG (by unfold B1; positivity))
      _ = _ := rfl
  have hD := phaseDeltaNormalizedBound F I c hJ (by linarith : 0≤B) (hχ Y) hr hI hcK
  have hS := phaseS2NormalizedBound F I mStar (hκ Y) hK hm hM hI hlog
  have hscaled : 4*B*F.s2Star I mStar (atomEnvelope Y)/J≤δ := by
    have h := mul_le_mul_of_nonneg_left hS (by linarith : 0≤4*B)
    calc
      _ = (4*B)*(F.s2Star I mStar (atomEnvelope Y)/J) := by ring
      _ ≤ 4*B*σ Y := h
      _ ≤ δ := hs
  exact hlast F I c mStar m hgeo hJ (atomEnvelope Y)
    heta he hq F.Kbar_nonneg hb (hD.trans hΔ) hscaled

end LambertDigits.Additive.GroupedTame

#print axioms LambertDigits.Additive.GroupedTame.voidCriterion
