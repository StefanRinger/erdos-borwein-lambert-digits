import LambertDigits.Additive.PowerPairParameters

/-! # The complete two-frequency AS error for the actual nonlinear pairs -/
noncomputable section
open Filter Finset Real LambertDigits.Collision
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), summing the
two genuine high-frequency rectangles charges only the actual exponent-pair count. -/
theorem powerPairHighError {alpha X u B : ℝ} (hLambda : 0<lambda X)
    (hL : 4≤L₀ X) (hB : 0≤B) (K : ℕ)
    (hcorr : ∀kl∈powerExponentPairs alpha K,∀θ φ : ℝ,
      (distanceOfIntegers ((lambda X)^(-1/4 : ℝ)) θ ∨
        distanceOfIntegers ((lambda X)^(-1/4 : ℝ)) φ) →
      ‖twoFrequencySourceMean (powerPairGap alpha kl) kl.1 kl.2 u θ φ‖≤B) :
    ‖powerPairSourceCount alpha K u-powerPairLow alpha K X u‖≤
      4*((powerExponentPairs alpha K).card : ℝ)*B := by
  have hp (kl : ℕ×ℕ) (hkl : kl∈powerExponentPairs alpha K) :
      ‖twoFrequencyCount (powerPairGap alpha kl) kl.1 kl.2 u-
        twoFrequencyLow (powerPairGap alpha kl) kl.1 kl.2 X u‖≤2*B := by
    rw [twoFrequencyCountEqLowHigh _ _ _ hL]
    have he (a b c : ℂ) : a+b+c-a=b+c := by ring
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add
      (twoFrequencyHighFirstBound hLambda hB _ _ _
        (fun θ φ hθ => hcorr kl hkl θ φ (Or.inl hθ)))
      (twoFrequencyHighSecondBound hLambda hB _ _ _
        (fun θ φ hφ => hcorr kl hkl θ φ (Or.inr hφ)))).trans_eq (by ring))
  unfold powerPairSourceCount powerPairLow
  rw [←mul_sub,←sum_sub_distrib,norm_mul]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ 2*(∑kl∈powerExponentPairs alpha K,
        ‖twoFrequencyCount (powerPairGap alpha kl) kl.1 kl.2 u-
          twoFrequencyLow (powerPairGap alpha kl) kl.1 kl.2 X u‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ 2*(∑_kl∈powerExponentPairs alpha K,2*B) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hp) (by norm_num)
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the full
two-frequency high part vanishes at every real source scale. Both frequencies
use the actual fully active AS theorem with its arbitrary second function. -/
theorem powerPairHighUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) {alpha : ℝ}
    (ha : 1/2<alpha) (ha3 : alpha<3) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (sqrt X) X,
      ‖powerPairSourceCount alpha (Nonlinear.exponentCap alpha X) u-
        powerPairLow alpha (Nonlinear.exponentCap alpha X) X u‖≤ε := by
  obtain ⟨a,C,haPos,hC,hcorr⟩ := twoFrequencySourceHighUniform hAS
  have hlim := (lambdaPowerExpTendsto 2 haPos).const_mul (4*(3*alpha+6)^2*C)
  simp only [mul_zero] at hlim
  filter_upwards [hcorr,powerPairGapRangesEventually ha ha3 haPos,
    lambda_tendsto.eventually_ge_atTop 1,L₀_tendsto.eventually_ge_atTop 4,
    hlim.eventually (ge_mem_nhds hε)] with X hX hgap hLambda hL herr
  intro u hu
  have hbound := powerPairHighError (lt_of_lt_of_le zero_lt_one hLambda) hL
    (mul_nonneg hC.le (exp_pos _).le) (Nonlinear.exponentCap alpha X) (by
      intro kl hkl θ φ hθφ
      exact hX (powerPairGap alpha kl) kl.1 kl.2 (powerPairGapPos hkl)
        (hgap kl hkl).2.2 u hu.1 hu.2 θ φ hθφ)
  exact hbound.trans (by
    calc
      _ ≤ 4*((3*alpha+6)^2*lambda X^2)*(C*exp (-a*sqrt (lambda X))) := by
        gcongr
        exact powerExponentPairCardBound ha hLambda
      _ = (4*(3*alpha+6)^2*C)*(lambda X^2*exp (-a*sqrt (lambda X))) := by ring
      _ ≤ ε := herr)

end LambertDigits.Additive
