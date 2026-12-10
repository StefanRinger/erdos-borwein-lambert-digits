import LambertDigits.Foundations.Analytic.SignedOriginalKernelUniform
import LambertDigits.Foundations.Analytic.PaperGlobalBadUniform

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois LambertDigits.Partial
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:res-low-weighted (Equation C.12), the literal global
bad mass still vanishes after multiplication by the printed gap height. -/
theorem paperGlobalGapMassUniform (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (sqrt X) X,
      (H X:ℝ)*paperGlobalBadMass X u ≤ ε := by
  have hlim : Tendsto (fun X => (92:ℝ)*(lambda X)^(-7:ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7)).comp
      lambda_tendsto).const_mul 92
  filter_upwards [paperGlobalBadMassUniform,
    lambda_tendsto.eventually_ge_atTop 1,
    hlim.eventually (ge_mem_nhds hε)] with X hbad hlam hsmall
  intro u hu
  have hlam0 : 0<lambda X := zero_lt_one.trans_le hlam
  have hH : (H X:ℝ)≤2*lambda X^(2:ℕ) := by
    have hh := Nat.ceil_lt_add_one (sq_nonneg (lambda X))
    change (H X:ℝ)<lambda X^(2:ℕ)+1 at hh
    have hpow1 : (1:ℝ)≤lambda X^(2:ℕ) := one_le_pow₀ hlam
    nlinarith
  have hproduct : lambda X^(2:ℕ)*lambda X^(-9:ℝ)=lambda X^(-7:ℝ) := by
    have hh := rpow_add hlam0 (2:ℝ) (-9)
    norm_num only [show (2:ℝ)+ -9 = -7 by norm_num, rpow_ofNat] at hh
    exact hh.symm
  calc
    _ ≤ (2*lambda X^(2:ℕ))*(46*lambda X^(-9:ℝ)) :=
      mul_le_mul hH (hbad u hu)
        (paperGlobalBadMassNonnegative X ((sqrt_nonneg X).trans hu.1)) (by positivity)
    _ = 92*lambda X^(-7:ℝ) := by rw [← hproduct]; ring
    _ ≤ ε := hsmall

variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-low-weighted (Equation C.12), bounded original
signed kernels may replace their weights on the actual simultaneous good
event. The true exponent and source distribution remain unchanged. -/
theorem originalSignedKernelGoodComparison (r K : ℕ) {X u M : ℝ}
    (hu : 0<u) (hM : 0≤M) (F G : ℤ → ℕ → ℂ)
    (hF : ∀ b∈nonzeroSignedGaps K, ∀n, ‖F b n‖≤1)
    (hG : ∀ b∈nonzeroSignedGaps K, ∀n, ‖G b n‖≤1)
    (hK : ∀x:ℝ, ‖kernel (L₀ X) x‖≤M)
    (hagree : ∀b∈nonzeroSignedGaps K, ∀n∈sample u,
      paperGlobalGood X u n → F b n=G b n) :
    ‖originalSignedKernelSum d r X u K F -
      originalSignedKernelSum d r X u K G‖≤4*M*(K:ℝ)*paperGlobalBadMass X u := by
  have hpoint (b : ℤ) (hb : b∈nonzeroSignedGaps K) :
      ‖originalSignedKernelMean d r X u b (F b) -
        originalSignedKernelMean d r X u b (G b)‖≤2*M*paperGlobalBadMass X u := by
    apply paperGlobalSourceMeanAgreementBound X _ _ hu hM
    · intro n
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hF b hb n) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hK _)
    · intro n
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hG b hb n) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hK _)
    · intro n hn hgood
      rw [hagree b hb n hn hgood]
  unfold originalSignedKernelSum
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑b∈nonzeroSignedGaps K,
      ‖originalSignedKernelMean d r X u b (F b) -
        originalSignedKernelMean d r X u b (G b)‖ := norm_sum_le _ _
    _ ≤ ∑_b∈nonzeroSignedGaps K, 2*M*paperGlobalBadMass X u := sum_le_sum hpoint
    _ = _ := by rw [sumNonzeroSignedGaps]; simp; ring

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperGlobalGapMassUniform
#print axioms LambertDigits.Foundations.Analytic.originalSignedKernelGoodComparison
