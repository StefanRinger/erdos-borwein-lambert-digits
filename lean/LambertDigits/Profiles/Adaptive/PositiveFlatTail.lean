import LambertDigits.Profiles.Adaptive.PositiveFlatEvents

/-! # The literal flat good-count tail on the arithmetic source -/

noncomputable section
open Filter Real
open scoped Classical Topology

namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto nu_tendsto)

/-- Paper: prop:positive (Proposition F.32), the actual radius
t₀=4 sqrt(lambda log nu) fits the Poisson tail inequality and gives nu⁻⁴.
-/
theorem flatCountTailParametersEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop,
      0 < poissonMean s Y ∧ 0 < flatCountRadius Y ∧ flatCountRadius Y ≤ poissonMean s Y ∧
      exp (-(flatCountRadius Y^2/(4*poissonMean s Y))) ≤ 1/nu Y^4 := by
  filter_upwards [flatCountRadiusGeOneEventually,
    poissonMeanLeLambda hK hs,poissonAtomScaleEventually hK hs,
    (poissonMeanDivLambdaTendsto hK hs).eventually
      (le_mem_nhds (by norm_num : (1/2 : ℝ) < 1)),
    cubicLogOverRootTendsto.eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/8)),
    lambda_tendsto.eventually_ge_atTop 1,nu_tendsto.eventually_ge_atTop 1]
      with Y hrad hmeanLe hatom hratio hsmall hlam hnu
  change 1 ≤ nu Y at hnu
  change 1 ≤ lambda Y at hlam
  have hmeanPos : 0 < poissonMean s Y := by linarith [hatom.1]
  have hlamPos : 0 < lambda Y := by linarith
  have hnuPos : 0 < nu Y := by linarith
  have hroot := hatom.2.1
  have hnuCube : nu Y ≤ nu Y^3 := by nlinarith [sq_nonneg (nu Y-1)]
  have hsmall' : 8*nu Y ≤ sqrt (lambda Y) := by
    have h := (div_le_iff₀ hroot).mp hsmall
    linarith
  have hmeanLower : lambda Y/2 ≤ poissonMean s Y := by
    have h := (le_div_iff₀ hlamPos).mp hratio
    linarith
  have hradius : flatCountRadius Y = 4*sqrt (lambda Y)*flatRadius Y := by
    unfold flatCountRadius flatRadius
    rw [sqrt_mul hlamPos.le]
    ring
  have hradUpper : flatCountRadius Y ≤ lambda Y/2 := by
    have hr := mul_le_mul_of_nonneg_left (flatRadiusLeNu hnu)
      (sqrt_nonneg (lambda Y))
    have hscale := mul_le_mul_of_nonneg_right hsmall' (sqrt_nonneg (lambda Y))
    rw [hradius]
    nlinarith [sq_sqrt hlamPos.le]
  have hlog0 : 0 ≤ log (nu Y) := log_nonneg hnu
  have hsq : flatCountRadius Y^2 = 16*lambda Y*log (nu Y) := by
    unfold flatCountRadius
    rw [mul_pow,sq_sqrt (mul_nonneg hlamPos.le hlog0)]
    ring
  have hexponent : 4*log (nu Y) ≤ flatCountRadius Y^2/(4*poissonMean s Y) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*poissonMean s Y)).mpr
    rw [hsq]
    nlinarith [mul_le_mul_of_nonneg_right hmeanLe hlog0]
  refine ⟨hmeanPos,by linarith,hradUpper.trans hmeanLower,?_⟩
  calc
    _ ≤ exp (-(4*log (nu Y))) := exp_le_exp.mpr (neg_le_neg hexponent)
    _ = 1/nu Y^4 := by
      rw [exp_neg]
      have heq : exp (4*log (nu Y)) = nu Y^4 := by
        simpa only [Nat.cast_ofNat,exp_log hnuPos] using exp_nat_mul (log (nu Y)) 4
      rw [heq,one_div]

/-- Paper: prop:positive (Proposition F.32), the genuine counter
bad-event mass has a single uniform bound over all source progressions.
-/
theorem flatActualCountTailEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) (B : ℕ) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ a : Fin (frameworkModulus (dilation s Y)),
      ∀ C : ArithmeticCoupling (sampleScale s Y) (lambda Y)
        (frameworkModulus (dilation s Y)) (offsets B s Y) (primeWindow s Y) a,
      ∀ hS : (probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a).Nonempty,
      ∀ j : Offset (offsets B s Y),
        sampleEvent (Sample.uniformOn
          (probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a) hS)
          (fun n => flatCountRadius Y <
            |(count (offsets B s Y) (primeWindow s Y) n j : ℝ)-poissonMean s Y|) ≤
          4/lambda Y^4+2/nu Y^4 := by
  filter_upwards [flatCountTailParametersEventually hK hs] with Y htail
  intro a C hS j
  have hmeanEq : mean (primeWindow s Y) = poissonMean s Y := by
    simp only [mean,poissonMean,one_div]
  have hμ : 0 < mean (primeWindow s Y) := by
    rw [hmeanEq]
    exact htail.1
  have hd : flatCountRadius Y ≤ mean (primeWindow s Y) := by
    rw [hmeanEq]
    exact htail.2.2.1
  have h := C.counterDeviation hS j hμ htail.2.1 hd
  rw [hmeanEq] at h
  apply h.trans
  have ht := mul_le_mul_of_nonneg_left htail.2.2.2 (by norm_num : (0 : ℝ) ≤ 2)
  have heq : 2*(1/nu Y^4) = 2/nu Y^4 := by ring
  rw [heq] at ht
  exact add_le_add le_rfl ht

end LambertDigits.Profiles.Adaptive.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatCountTailParametersEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatActualCountTailEventually
