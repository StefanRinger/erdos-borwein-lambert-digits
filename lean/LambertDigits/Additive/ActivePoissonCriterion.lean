import LambertDigits.Additive.ActiveAntipinningRates
import LambertDigits.Additive.SingleCellPoisson

/-! # Uniform single-cell Poisson approximation at the actual active scale

The only remaining arithmetic inputs are the literal first-moment error
and the positive pair excess.  Geometry, original entropy, atom bounds,
and every analytic error rate are discharged in this theorem.
-/
noncomputable section
open Filter Real LambertDigits.Arithmetic.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model.PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The proved single-cell Poisson criterion is uniform in the genuine field,
its original source law, and every real Fourier parameter. -/
theorem activeSingleCellPoissonCriterion {w : ℕ → ℕ} {C : ℕ}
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
        |F.b-β| ≤ δ → max 0 (F.Ptwo/J-β^2) ≤ δ →
        ∀ theta : ℝ, singleCellPoissonError F β theta ≤ ε := by
  obtain ⟨d,hd,hSW⟩ := LambertDigits.Probability.S_W 1 (β+1) 1 1 ε
    (by norm_num) (by linarith) (by norm_num) (by norm_num) hε
  let δ : ℝ := d / (4*β+4)
  have hden : 0 < 4*β+4 := by linarith
  have hδ : 0 < δ := div_pos hd hden
  have hδbound : (1+2*β)*δ ≤ d/2 := by
    have he : δ*(4*β+4) = d := by dsimp [δ]; field_simp
    nlinarith
  let κ : ℝ → ℝ := fun Y => A * rhoMajorant (parameterIndex w Y) *
    Real.log (C * cap w Y + 1 : ℝ)
  let χ : ℝ → ℝ := fun Y => G * (2 * B1 (parameterIndex w Y) + 1) * κ Y
  let σ : ℝ → ℝ := fun Y => r * Real.sqrt (activePoissonAtomEnvelope w C Y) +
    3 * m1 (parameterIndex w Y) * κ Y / Real.log (1 / activePoissonAtomEnvelope w C Y)
  let E : ℝ → ℝ := fun Y => σ Y + 2*χ Y + 4*Real.sqrt ((β+3)*r*χ Y)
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
  have hElim : Tendsto E atTop (𝓝 0) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp
      (hχlim.const_mul ((β+3)*r))
    simp only [mul_zero,Real.sqrt_zero] at hs
    simpa only [E,Function.comp_def,mul_zero,add_zero] using
      (hσlim.add (hχlim.const_mul 2)).add (hs.const_mul 4)
  have hready : ∀ᶠ Y : ℝ in atTop,
      0 < activePoissonAtomEnvelope w C Y ∧
      activePoissonAtomEnvelope w C Y ≤ Real.exp (-6) ∧
      0 ≤ m1 (parameterIndex w Y) ∧
      0 < Real.log (1 / activePoissonAtomEnvelope w C Y) ∧
      E Y ≤ d/2 ∧ σ Y ≤ d := by
    filter_upwards [(activeWindowTendsto hdiv).eventually_gt_atTop 0,
      (activePoissonAtomEnvelopeTendsto hdiv C).eventually (ge_mem_nhds (Real.exp_pos (-6))),
      (logScaleTendsto hdiv).eventually_ge_atTop 16,atomLogLowerEventually hdiv hC,
      hElim.eventually (ge_mem_nhds (by linarith : 0 < d/2)),
      hσlim.eventually (ge_mem_nhds hd)] with Y hμ heta hν hlog hE hσ
    refine ⟨atomEnvelopePositive hC hμ,heta,?_,by linarith,hE,hσ⟩
    unfold m1
    rw [parameterIndexNu]
    exact Real.rpow_nonneg (by linarith) _
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp hready
  refine ⟨δ,hδ,Y₀,?_⟩
  intro Y hY S inst J k F I c mStar m hgeo hJ hI hc hm hK hq hb hp theta
  obtain ⟨heta,he,hM,hlog,hE,hσ⟩ := hY₀ Y hY
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hK0 : 0 ≤ F.Kbar/J := div_nonneg F.Kbar_nonneg (Nat.cast_nonneg _)
  have hcK : (c : ℝ)*F.Kbar/J ≤ χ Y := by
    calc
      _ = (c : ℝ)*(F.Kbar/J) := by ring
      _ ≤ (G*(2*B1 (parameterIndex w Y)+1))*κ Y :=
        mul_le_mul hc hK hK0 (mul_nonneg hG (by unfold B1; positivity))
      _ = _ := rfl
  have hS := phaseS2NormalizedBound F I mStar (hκ Y) hK hm hM hI hlog
  have hrest := singleCellRestNormalizedBound F I c mStar
    (activePoissonAtomEnvelope w C Y) β (β+1) (σ Y) (χ Y) r
    hJ hβ (by linarith) (hχ Y) hr hI hS hcK
  have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*β)
  have hrestnorm : (LambertDigits.Poisson.Hits.arithToKernel F).restA I c (β+1+2)
      ((LambertDigits.Poisson.Hits.arithToKernel F).s2Star I mStar (activePoissonAtomEnvelope w C Y))
      (fun _ _ => β) / J ≤ d := by
    have heq : β+1+2 = β+3 := by ring
    rw [heq] at hrest ⊢
    dsimp only [E] at hE
    linarith
  have hSfinal : (LambertDigits.Poisson.Hits.arithToKernel F).s2Star I mStar
      (activePoissonAtomEnvelope w C Y) ≤ d * J := by
    rw [LambertDigits.Poisson.Hits.arith_to_kernel_s2_star]
    exact (div_le_iff₀ hJr).mp (hS.trans hσ)
  exact hSW S J k (LambertDigits.Poisson.Hits.arithToKernel F) I c mStar m
    (LambertDigits.Poisson.Hits.arith_to_kernel_geometry hgeo) hJ (activePoissonAtomEnvelope w C Y)
    heta he hq (singleCellSchema _) (fun _ _ => β) (fun _ _ => hβ)
    (fun _ _ => by linarith) ((div_le_iff₀ hJr).mp hrestnorm) hSfinal (fun _ => theta)

end LambertDigits.Additive.Active
