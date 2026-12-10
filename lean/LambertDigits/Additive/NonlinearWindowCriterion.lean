import LambertDigits.Additive.NonlinearKernelRates
import LambertDigits.Additive.SingleCellPoisson

/-! # The uniform nonlinear S-W criterion for genuine consecutive windows -/
noncomputable section
open Filter Real LambertDigits.Arithmetic.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Nonlinear
open LambertDigits.Arithmetic.Model.PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the actual nonlinear atom and quadratic co-degree rates discharge the
whole finite joint-window criterion. Only the literal first moment and
positive pair excess remain among the statistical inputs. The same scale
threshold works for every Fourier vector and every genuine field. -/
theorem windowCriterion {alpha : ℝ} (ha : 1/2<alpha)
    (R : ℕ) (hR : 0<R) (A r : ℝ) (hA : 0≤A) (hr : 0≤r)
    (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∃ Y₀ : ℝ,∀ Y : ℝ,Y₀≤Y →
      ∀ {S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
        (I c mStar : ℕ) (m : S → Fin k → ℕ),
        Geometry F I c mStar m → 0<J →
        (I : ℝ)/J≤r → (c : ℝ)≤(B1 Y+1)^2 → (mStar : ℝ)≤m1 Y →
        F.Kbar/J≤A*rhoMajorant Y*Real.log ((w Y : ℝ)+1) →
        (∀ s i a,F.referenceHitMass s i a≤atomEnvelope alpha Y) →
        |F.b-1|≤δ → max 0 (F.Ptwo/J-1)≤δ →
        ∀ W : LambertDigits.Probability.WindowScheme (LambertDigits.Poisson.Hits.arithToKernel F) R (1/2) R,
        ∀ theta : Fin R → ℝ,
          (LambertDigits.Poisson.Hits.arithToKernel F).windowError W (fun _ _ => 1) theta≤ε := by
  obtain ⟨d,hd,hSW⟩ := LambertDigits.Probability.S_W R 1 R (1/2) ε hR
    (by norm_num) (by exact_mod_cast hR) (by norm_num) hε
  let δ : ℝ := d/6
  have hδ : 0<δ := by dsimp [δ]; positivity
  let κ : ℝ → ℝ := fun Y => A*rhoMajorant Y*Real.log ((w Y : ℝ)+1)
  let χ : ℝ → ℝ := fun Y => (B1 Y+1)^2*κ Y
  let σ : ℝ → ℝ := fun Y => r*Real.sqrt (atomEnvelope alpha Y)+
    3*m1 Y*κ Y/Real.log (1/atomEnvelope alpha Y)
  let E : ℝ → ℝ := fun Y => σ Y+2*χ Y+4*Real.sqrt (3*r*χ Y)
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
  have hElim : Tendsto E atTop (𝓝 0) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp (hχlim.const_mul (3*r))
    simp only [mul_zero,Real.sqrt_zero] at hs
    simpa only [E,Function.comp_def,mul_zero,add_zero] using
      (hσlim.add (hχlim.const_mul 2)).add (hs.const_mul 4)
  have hready : ∀ᶠ Y : ℝ in atTop,
      0<atomEnvelope alpha Y ∧ atomEnvelope alpha Y≤Real.exp (-6) ∧
      0≤m1 Y ∧ 0<Real.log (1/atomEnvelope alpha Y) ∧ E Y≤d/2 ∧ σ Y≤d := by
    filter_upwards [scaleTendsto.eventually_gt_atTop 0,
      (atomEnvelopeTendsto ha).eventually (ge_mem_nhds (Real.exp_pos (-6))),
      nu_tendsto.eventually_ge_atTop 16,atomLogLowerEventually ha,
      hElim.eventually (ge_mem_nhds (by linarith : 0<d/2)),
      hσlim.eventually (ge_mem_nhds hd)] with Y hlambda heta hnu hlog hE hσ
    have hden : 0<(powerAtomDecayExponent alpha/2)*nu Y :=
      mul_pos (half_pos (atomDecayPositive ha)) (by linarith)
    refine ⟨powerPoissonAtomEnvelopePositive (by linarith : 0<alpha) hlambda,
      heta,?_,hden.trans_le hlog,hE,hσ⟩
    exact Real.rpow_nonneg (by linarith : 0≤nu Y) _
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp hready
  refine ⟨δ,hδ,Y₀,?_⟩
  intro Y hY S inst J k F I c mStar m hgeo hJ hI hc hm hK hq hb hp W theta
  obtain ⟨heta,he,hM,hlog,hE,hσ⟩ := hY₀ Y hY
  have hJr : (0 : ℝ)<J := by exact_mod_cast hJ
  have hK0 : 0≤F.Kbar/J := div_nonneg F.Kbar_nonneg (Nat.cast_nonneg _)
  have hcK : (c : ℝ)*F.Kbar/J≤χ Y := by
    calc
      _ = (c : ℝ)*(F.Kbar/J) := by ring
      _ ≤ (B1 Y+1)^2*κ Y := mul_le_mul hc hK hK0 (sq_nonneg _)
      _ = _ := rfl
  have hS := phaseS2NormalizedBound F I mStar (hκ Y) hK hm hM hI hlog
  have hrest := singleCellRestNormalizedBound F I c mStar
    (atomEnvelope alpha Y) 1 1 (σ Y) (χ Y) r
    hJ (by norm_num) (by norm_num) (hχ Y) hr hI hS hcK
  have hrestnorm : (LambertDigits.Poisson.Hits.arithToKernel F).restA I c (1+2)
      ((LambertDigits.Poisson.Hits.arithToKernel F).s2Star I mStar (atomEnvelope alpha Y))
      (fun _ _ => 1)/J≤d := by
    norm_num only [one_pow,one_mul,show (1 : ℝ)+2=3 by norm_num] at hrest ⊢
    dsimp only [E,δ] at hE hb hp
    linarith
  have hSfinal : (LambertDigits.Poisson.Hits.arithToKernel F).s2Star I mStar
      (atomEnvelope alpha Y)≤d*J := by
    rw [LambertDigits.Poisson.Hits.arith_to_kernel_s2_star]
    exact (div_le_iff₀ hJr).mp (hS.trans hσ)
  exact hSW S J k (LambertDigits.Poisson.Hits.arithToKernel F) I c mStar m
    (LambertDigits.Poisson.Hits.arith_to_kernel_geometry hgeo) hJ (atomEnvelope alpha Y)
    heta he hq W (fun _ _ => 1) (fun _ _ => by norm_num)
    (fun _ _ => le_rfl) ((div_le_iff₀ hJr).mp hrestnorm) hSfinal theta

end LambertDigits.Additive.Nonlinear
#print axioms LambertDigits.Additive.Nonlinear.windowCriterion
