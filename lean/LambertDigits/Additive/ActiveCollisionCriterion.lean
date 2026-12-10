import LambertDigits.Additive.ActiveAntipinningRates
import LambertDigits.Additive.PhaseCollisionKernel

/-! # A uniform closed collision criterion for the active phase fields -/
noncomputable section
open Filter Real LambertDigits.Arithmetic.Model
open scoped Topology
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model.PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the genuine
active counting kernel yields the phase collision constant β squared.
Only the finite field geometry, explicit budget and actual intensity
remain as concrete construction conditions; there is no correlation input. -/
theorem activeCollisionCriterion {w : ℕ → ℕ} {C : ℕ}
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
        β - δ ≤ F.b → β^2 - ε ≤ F.Ptwo / J := by
  let δ : ℝ := ε/(4*β+4)
  have hden : 0 < 4*β+4 := by linarith
  have hδ : 0 < δ := div_pos hε hden
  have hδeq : (4*β+4)*δ = ε := by dsimp [δ]; field_simp
  have hδsmall : 2*β*δ ≤ ε/2 := by nlinarith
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
  have herrlim : Tendsto (fun Y : ℝ => σ Y + 2*χ Y +
      4*Real.sqrt ((β+2)*r*χ Y)) atTop (𝓝 0) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp
      (hχlim.const_mul ((β+2)*r))
    simp only [mul_zero,Real.sqrt_zero] at hs
    simpa only [Function.comp_def,mul_zero,add_zero] using
      (hσlim.add (hχlim.const_mul 2)).add (hs.const_mul 4)
  have hready : ∀ᶠ Y : ℝ in atTop,
      0 < activePoissonAtomEnvelope w C Y ∧
      activePoissonAtomEnvelope w C Y ≤ Real.exp (-6) ∧
      0 ≤ m1 (parameterIndex w Y) ∧
      0 < Real.log (1 / activePoissonAtomEnvelope w C Y) ∧
      σ Y + 2*χ Y + 4*Real.sqrt ((β+2)*r*χ Y) ≤ ε/2 := by
    filter_upwards [(activeWindowTendsto hdiv).eventually_gt_atTop 0,
      (activePoissonAtomEnvelopeTendsto hdiv C).eventually (ge_mem_nhds (Real.exp_pos (-6))),
      (logScaleTendsto hdiv).eventually_ge_atTop 16,atomLogLowerEventually hdiv hC,
      herrlim.eventually (ge_mem_nhds (by linarith : 0 < ε/2))]
      with Y hμ heta hν hlog herr
    refine ⟨atomEnvelopePositive hC hμ,heta,?_,by linarith,herr⟩
    unfold m1
    rw [parameterIndexNu]
    exact Real.rpow_nonneg (by linarith) _
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp hready
  refine ⟨δ,hδ,Y₀,?_⟩
  intro Y hY S inst J k F I c mStar m hgeo hJ hI hc hm hK hq hb
  obtain ⟨heta,he,hM,hlog,herr⟩ := hY₀ Y hY
  have hK0 : 0 ≤ F.Kbar/J := div_nonneg F.Kbar_nonneg (Nat.cast_nonneg _)
  have hcK : (c : ℝ)*F.Kbar/J ≤ χ Y := by
    calc
      _ = (c : ℝ)*(F.Kbar/J) := by ring
      _ ≤ (G*(2*B1 (parameterIndex w Y)+1))*κ Y :=
        mul_le_mul hc hK hK0 (mul_nonneg hG (by unfold B1; positivity))
      _ = _ := rfl
  have hS := phaseS2NormalizedBound F I mStar (hκ Y) hK hm hM hI hlog
  have hkernel := phaseCollisionNormalizedLowerBound F I c mStar m hgeo hJ
    (activePoissonAtomEnvelope w C Y) heta he hq β (σ Y) (χ Y) r hβ (hχ Y) hr hI hS hcK
  have hmean := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*β)
  linarith

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.activeCollisionCriterion
