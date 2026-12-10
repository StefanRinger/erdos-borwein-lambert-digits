import LambertDigits.Additive.ActiveAntipinningRates
import LambertDigits.Additive.PhaseKernelLimits

/-! # A uniform closed void criterion for the active phase fields

All logarithmic rates use the already proved actual coloured atom envelope.
The field may vary arbitrarily with its genuine common coupling and mask.
Only its finite geometry, explicit normalized entropy bound and actual
intensity remain to be supplied by the concrete construction.
-/
noncomputable section
open Filter Real LambertDigits.Arithmetic.Model
open scoped Topology
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model.PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the closed
uniform void criterion at the genuine active scale, for any nonnegative
phase intensity β.  No correlation or universal kernel is assumed. -/
theorem activeVoidCriterion {w : ℕ → ℕ} {C : ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (hC : 0 < C)
    (A G r β : ℝ) (hA : 0 ≤ A) (hG : 0 ≤ G) (hr : 0 ≤ r) (hβ : 0 ≤ β)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ {S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
        (I c mStar : ℕ) (m : S → Fin k → ℕ),
        Geometry F I c mStar m → 0 < J →
        (I : ℝ) / J ≤ r →
        (c : ℝ) ≤ G * (2 * B1 (parameterIndex w Y) + 1) →
        (mStar : ℝ) ≤ m1 (parameterIndex w Y) →
        F.Kbar / J ≤ A * rhoMajorant (parameterIndex w Y) *
          Real.log (C * cap w Y + 1 : ℝ) →
        (∀ s i a, F.referenceHitMass s i a ≤ activePoissonAtomEnvelope w C Y) →
        F.b ≤ β + δ → Real.exp (-β) - ε ≤ F.empty := by
  obtain ⟨B,hB,δ,hδ,hlast⟩ := phaseVoidLowerBound β hβ ε hε
  let κ : ℝ → ℝ := fun Y => A * rhoMajorant (parameterIndex w Y) *
    Real.log (C * cap w Y + 1 : ℝ)
  let χ : ℝ → ℝ := fun Y => G * (2 * B1 (parameterIndex w Y) + 1) * κ Y
  let σ : ℝ → ℝ := fun Y => r * Real.sqrt (activePoissonAtomEnvelope w C Y) +
    3 * m1 (parameterIndex w Y) * κ Y / Real.log (1 / activePoissonAtomEnvelope w C Y)
  have hκ (Y : ℝ) : 0 ≤ κ Y := by
    exact mul_nonneg (mul_nonneg hA (rho_majorant_nonneg _))
      (Real.log_nonneg (le_add_of_nonneg_left (by positivity)))
  have hχ (Y : ℝ) : 0 ≤ χ Y := by
    exact mul_nonneg (mul_nonneg hG (by unfold B1; positivity)) (hκ Y)
  have hχlim : Tendsto χ atTop (𝓝 0) := by
    have h := (coloredEntropyRates hdiv C).2.const_mul (G*A)
    simp only [mul_zero] at h
    apply h.congr
    intro Y
    dsimp [χ,κ]
    ring
  have hσlim : Tendsto σ atTop (𝓝 0) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp
      (activePoissonAtomEnvelopeTendsto hdiv C)
    simp only [Real.sqrt_zero] at hs
    have h := (hs.const_mul r).add ((coloredAntipinningRate hdiv hC).const_mul (3*A))
    simp only [mul_zero,add_zero] at h
    apply h.congr
    intro Y
    dsimp [σ,κ]
    ring
  have hΔlim : Tendsto (fun Y : ℝ => 2*B*χ Y + 4*B*Real.sqrt (r*χ Y))
      atTop (𝓝 0) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp (hχlim.const_mul r)
    simp only [mul_zero,Real.sqrt_zero] at hs
    simpa only [Function.comp_def,mul_zero,add_zero] using (hχlim.const_mul (2*B)).add (hs.const_mul (4*B))
  have hsδ := hσlim.const_mul (4*B)
  simp only [mul_zero] at hsδ
  have hready : ∀ᶠ Y : ℝ in atTop,
      0 < activePoissonAtomEnvelope w C Y ∧
      activePoissonAtomEnvelope w C Y ≤ Real.exp (-6) ∧
      0 ≤ m1 (parameterIndex w Y) ∧
      0 < Real.log (1 / activePoissonAtomEnvelope w C Y) ∧
      2*B*χ Y + 4*B*Real.sqrt (r*χ Y) ≤ δ ∧ 4*B*σ Y ≤ δ := by
    filter_upwards [(activeWindowTendsto hdiv).eventually_gt_atTop 0,
      (activePoissonAtomEnvelopeTendsto hdiv C).eventually (ge_mem_nhds (Real.exp_pos (-6))),
      (logScaleTendsto hdiv).eventually_ge_atTop 16,atomLogLowerEventually hdiv hC,
      hΔlim.eventually (ge_mem_nhds hδ),hsδ.eventually (ge_mem_nhds hδ)]
      with Y hμ heta hν hlog hΔ hs
    refine ⟨atomEnvelopePositive hC hμ,heta,?_,by linarith,hΔ,hs⟩
    unfold m1
    rw [parameterIndexNu]
    exact Real.rpow_nonneg (by linarith) _
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp hready
  refine ⟨δ,hδ,Y₀,?_⟩
  intro Y hY S inst J k F I c mStar m hgeo hJ hI hc hm hK hq hb
  obtain ⟨heta,he,hM,hlog,hΔ,hs⟩ := hY₀ Y hY
  have hK0 : 0 ≤ F.Kbar/J := div_nonneg F.Kbar_nonneg (Nat.cast_nonneg _)
  have hcK : (c : ℝ)*F.Kbar/J ≤ χ Y := by
    calc
      _ = (c : ℝ)*(F.Kbar/J) := by ring
      _ ≤ (G*(2*B1 (parameterIndex w Y)+1))*κ Y :=
        mul_le_mul hc hK hK0 (mul_nonneg hG (by unfold B1; positivity))
      _ = _ := rfl
  have hD := phaseDeltaNormalizedBound F I c hJ (by linarith : 0 ≤ B)
    (hχ Y) hr hI hcK
  have hS := phaseS2NormalizedBound F I mStar (hκ Y) hK hm hM hI hlog
  have hscaled : 4*B*F.s2Star I mStar (activePoissonAtomEnvelope w C Y)/J ≤ δ := by
    have h := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ 4*B)
    calc
      _ = (4*B)*(F.s2Star I mStar (activePoissonAtomEnvelope w C Y)/J) := by ring
      _ ≤ 4*B*σ Y := h
      _ ≤ δ := hs
  exact hlast F I c mStar m hgeo hJ (activePoissonAtomEnvelope w C Y)
    heta he hq F.Kbar_nonneg hb (hD.trans hΔ) hscaled

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.activeVoidCriterion
