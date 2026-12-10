import LambertDigits.Additive.PowerShiftFibers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The omitted matching-fibre sum in the nonlinear Poisson model -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), one explicit
fibre envelope valid on both sides of alpha=1. -/
def powerFiberEnvelope (alpha R : ℝ) : ℝ :=
  1+R^(max 0 (1-alpha))/alpha

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the same
finite envelope controls every actual exponent fibre up to R. -/
theorem powerValueFiberCardEnvelope {alpha R : ℝ} (ha : 0 < alpha) (hR : 1 ≤ R)
    (K b : ℕ) (hKR : (K : ℝ) ≤ R) :
    ((powerValueFiber alpha K b).card : ℝ) ≤ powerFiberEnvelope alpha R := by
  by_cases ha1 : 1 ≤ alpha
  · have hc : ((powerValueFiber alpha K b).card : ℝ) ≤ 1 := by
      exact_mod_cast powerValueFiberCardLeOne ha1 K b
    refine hc.trans ?_
    unfold powerFiberEnvelope
    have hpow : 0 ≤ R^(max 0 (1-alpha)) := Real.rpow_nonneg (by linarith) _
    linarith [div_nonneg hpow ha.le]
  · have hmax : max 0 (1-alpha)=1-alpha := max_eq_right (by linarith)
    simpa only [powerFiberEnvelope,hmax] using
      powerValueFiberCardLe ha (by linarith) hR K b hKR

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
ordered matching-fibre contribution, retaining possibly signed or complex
kernel means without a positivity assumption. -/
def powerMatchingSum (alpha : ℝ) (K : ℕ) (p : ℕ → ℂ) : ℂ :=
  ∑ k ∈ range (K+1), ∑ l ∈ powerValueFiber alpha K (powerValue alpha k), p k*p l

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), an absolute
kernel sum and maximal kernel atom control the omitted matching fibres.
The bound remains valid for a kernel that changes sign. -/
theorem powerMatchingSumNormLe {alpha R A M : ℝ} (ha : 0 < alpha) (hR : 1 ≤ R)
    (hA : 0 ≤ A) (K : ℕ) (hKR : (K : ℝ) ≤ R) (p : ℕ → ℂ)
    (hp : ∀ k ≤ K, ‖p k‖ ≤ A)
    (hsum : (∑ k ∈ range (K+1), ‖p k‖) ≤ M) :
    ‖powerMatchingSum alpha K p‖ ≤ powerFiberEnvelope alpha R*A*M := by
  let B := powerFiberEnvelope alpha R
  have hB : 0 ≤ B := by
    dsimp [B,powerFiberEnvelope]
    positivity
  unfold powerMatchingSum
  calc
    _ ≤ ∑ k ∈ range (K+1),
        ‖∑ l ∈ powerValueFiber alpha K (powerValue alpha k), p k*p l‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range (K+1), ‖p k‖*(B*A) := by
      apply sum_le_sum
      intro k hk
      rw [←mul_sum,norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        _ ≤ ∑ l ∈ powerValueFiber alpha K (powerValue alpha k), ‖p l‖ := norm_sum_le _ _
        _ ≤ ∑ _l ∈ powerValueFiber alpha K (powerValue alpha k), A := by
          apply sum_le_sum
          intro l hl
          exact hp l (by have := mem_range.mp (mem_filter.mp hl).1; omega)
        _ = ((powerValueFiber alpha K (powerValue alpha k)).card : ℝ)*A := by simp
        _ ≤ B*A := mul_le_mul_of_nonneg_right
          (powerValueFiberCardEnvelope ha hR K (powerValue alpha k) hKR) hA
    _ = (∑ k ∈ range (K+1), ‖p k‖)*(B*A) := by rw [sum_mul]
    _ ≤ M*(B*A) := mul_le_mul_of_nonneg_right hsum (mul_nonneg hB hA)
    _ = _ := by dsimp [B]; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the explicit
fibre bound times the existing square-root Poisson atom scale tends to
zero exactly throughout the required range alpha>1/2. -/
theorem powerFiberEnvelopeOverSqrtTendsto {alpha A : ℝ} (ha : 1/2 < alpha) (hA : 0 ≤ A) :
    Tendsto (fun x : ℝ => powerFiberEnvelope alpha (A*x)/sqrt x) atTop (𝓝 0) := by
  let beta := max 0 (1-alpha)
  have hbeta : beta < 1/2 := max_lt (by norm_num) (by linarith)
  have hp := tendsto_rpow_neg_atTop (show 0 < 1/2-beta by linarith)
  have hexp : -(1/2-beta)=beta-1/2 := by ring
  rw [hexp] at hp
  have hfirst : Tendsto (fun x : ℝ => 1/sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hlim := hfirst.add (hp.const_mul (A^beta/alpha))
  simp only [mul_zero,add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [powerFiberEnvelope,beta] at *
  rw [Real.mul_rpow hA hx.le,Real.rpow_sub hx,←Real.sqrt_eq_rpow]
  ring

end LambertDigits.Additive

#print axioms LambertDigits.Additive.powerMatchingSumNormLe
#print axioms LambertDigits.Additive.powerFiberEnvelopeOverSqrtTendsto
