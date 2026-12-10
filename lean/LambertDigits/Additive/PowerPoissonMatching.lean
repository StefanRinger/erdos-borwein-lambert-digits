import LambertDigits.Additive.PowerMatchingFibers
import LambertDigits.Additive.PowerPoissonMeans

/-! # The actual matching-fibre Poisson kernel sum tends to zero -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
matching-fibre term vanishes uniformly in the common Poisson mean, kernel
width, and all exponent cutoffs of a fixed linear size. -/
theorem powerPoissonMatchingUniform {alpha A : ℝ} (ha : 1/2 < alpha) (hA : 0 < A)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ lambda : ℝ in atTop, ∀ mu : ℝ, lambda/2 ≤ mu →
      ∀ L : ℝ, 1 ≤ L → ∀ K : ℕ, (K : ℝ) ≤ A*lambda →
        ‖powerMatchingSum alpha K (singlePoissonKernelMass mu L)‖ ≤ ε := by
  obtain ⟨B,hB,hsum⟩ := singlePoissonKernelNormSumBound
  obtain ⟨C,hC,hmax⟩ := singlePoissonKernelMaxBound
  have hlim := (powerFiberEnvelopeOverSqrtTendsto ha hA.le).const_mul (2*B*C)
  simp only [mul_zero] at hlim
  filter_upwards [hlim.eventually (ge_mem_nhds hε),
    eventually_ge_atTop (max 4 (1/A))] with lambda hsmall hlambda
  intro mu hmu L hL K hK
  have hl4 : 4 ≤ lambda := (le_max_left _ _).trans hlambda
  have hlpos : 0 < lambda := by linarith
  have hmu2 : 2 ≤ mu := by linarith
  have hmupos : 0 < mu := by linarith
  have hR : 1 ≤ A*lambda := by
    have h := (div_le_iff₀ hA).mp ((le_max_right _ _).trans hlambda)
    linarith
  have hsqrt : sqrt lambda ≤ 2*sqrt mu := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hmupos.le]
  have hcap : C/sqrt mu ≤ 2*C/sqrt lambda := by
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hmupos) (Real.sqrt_pos.mpr hlpos)).mpr
    nlinarith
  have hcore := powerMatchingSumNormLe (by linarith : 0 < alpha) hR
    (show 0 ≤ 2*C/sqrt lambda by positivity) K hK (singlePoissonKernelMass mu L)
    (fun k _ => (hmax mu hmu2 L hL k).trans hcap) (hsum mu hmupos.le L hL (range (K+1)))
  have halg : powerFiberEnvelope alpha (A*lambda)*(2*C/sqrt lambda)*B =
      (2*B*C)*(powerFiberEnvelope alpha (A*lambda)/sqrt lambda) := by ring
  exact hcore.trans (halg.le.trans hsmall)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
paper cutoff ceil((3 alpha+4) lambda) satisfies the uniform vanishing
matching-fibre estimate with the actual Poisson kernel coefficients. -/
theorem powerPoissonMatchingPaperCutoffUniform {alpha : ℝ} (ha : 1/2 < alpha)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ lambda : ℝ in atTop, ∀ mu : ℝ, lambda/2 ≤ mu →
      ∀ L : ℝ, 1 ≤ L →
        ‖powerMatchingSum alpha ⌈(3*alpha+4)*lambda⌉₊
          (singlePoissonKernelMass mu L)‖ ≤ ε := by
  filter_upwards [powerPoissonMatchingUniform (A := 3*alpha+5) ha (by linarith) ε hε,
    eventually_ge_atTop (1 : ℝ)] with lambda hmatch hlambda
  intro mu hmu L hL
  apply hmatch mu hmu L hL
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (3*alpha+4)*lambda by positivity)
  nlinarith

end LambertDigits.Additive

#print axioms LambertDigits.Additive.powerPoissonMatchingUniform
#print axioms LambertDigits.Additive.powerPoissonMatchingPaperCutoffUniform
