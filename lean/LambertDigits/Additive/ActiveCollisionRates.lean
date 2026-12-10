import LambertDigits.Additive.ActiveCollisionGeometry
import LambertDigits.Additive.ActiveArithmeticGood

/-! # The collision-scaled actual exception rates and exact normalization -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the common cap envelope absorbs the extra squared active scale required by the pair test. -/
theorem squareRemainderEnvelopeTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (K : ℝ) :
    Tendsto (fun Y : ℝ => activeScale w Y^2 * remainderCapEnvelope w K Y) atTop (𝓝 0) := by
  have hindex : Tendsto (parameterIndex w) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp (activeScaleTendsto hdiv))
  have h := (LambertDigits.Arithmetic.Model.PaperParameter.cap_rate_tendsto (z := 3/2) (by norm_num) 2 8).comp hindex
  have h' : Tendsto (fun Y : ℝ => activeScale w Y^5 * (3/2 : ℝ)^(-(cap w Y : ℝ)) *
      Real.exp (8*logScale w Y)) atTop (𝓝 0) := by
    change Tendsto (fun Y : ℝ =>
      (LambertDigits.Arithmetic.Model.PaperParameter.lambda (parameterIndex w Y)) ^ ((2 : ℝ)+3) *
      (3/2 : ℝ)^(-(LambertDigits.Arithmetic.Model.PaperParameter.w (parameterIndex w Y) : ℝ)) *
      Real.exp (8*LambertDigits.Arithmetic.Model.PaperParameter.nu (parameterIndex w Y))) atTop (𝓝 0) at h
    simpa only [show (2 : ℝ)+3 = (5 : ℕ) by norm_num,parameterIndexLambda,parameterIndexNu,
      ←capEqPaper,Real.rpow_natCast] using h
  have hh := h'.const_mul (6*Real.exp (K/2+momentError (3/2)))
  simp only [mul_zero] at hh
  convert hh using 1
  ext Y
  unfold remainderCapEnvelope
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every genuine common arithmetic failure remains negligible after the pair test's full squared-active-scale factor. -/
theorem squareArithmeticFailureMassTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {C' : ℝ} (hC' : 0 ≤ C')
    {g : ℕ} (hg : 0 < g) :
    Tendsto (fun Y : ℝ => activeScale w Y^2 * arithmeticFailureMass w C C' g Y) atTop (𝓝 0) := by
  obtain ⟨K,hK,hcap⟩ := remainderCapMassEventuallyBound hdiv C hC hC' hg
  have hs := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 13)).comp
    (activeScaleTendsto hdiv)).const_mul 2
  have hq := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7)).comp
    (activeScaleTendsto hdiv)).const_mul 6
  have hh := (hs.add hq).add (squareRemainderEnvelopeTendsto hdiv K)
  simp only [mul_zero,zero_add,Function.comp_apply] at hh
  apply squeeze_zero' (Eventually.of_forall (fun Y => mul_nonneg (sq_nonneg _)
    (arithmeticFailureMassNonneg w C C' g Y))) _ hh
  filter_upwards [hcap,smallSaturationMassEventuallyBound hdiv hC' hg,
    largeSquareMassEventuallyBound hdiv hC' hg,(activeScaleTendsto hdiv).eventually_gt_atTop 0]
    with Y hcap hs hq hξ
  have hbound := mul_le_mul_of_nonneg_left ((arithmeticFailureMassLe w C C' g Y).trans
    (add_le_add (add_le_add hs hq) hcap)) (sq_nonneg (activeScale w Y))
  refine hbound.trans_eq ?_
  rw [mul_add,mul_add]
  have he (r : ℝ) : activeScale w Y^2 * (activeScale w Y)^r = (activeScale w Y)^((2 : ℝ)+r) := by
    rw [←Real.rpow_natCast (activeScale w Y) 2,←Real.rpow_add hξ]
    norm_num
  calc
    _ = 2*(activeScale w Y^2*(activeScale w Y)^(-15 : ℝ)) +
        6*(activeScale w Y^2*(activeScale w Y)^(-9 : ℝ)) +
        activeScale w Y^2*remainderCapEnvelope w K Y := by ring
    _ = _ := by rw [he,he]; norm_num

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the one actual full-colour coupling error survives multiplication by the pair-test scale. -/
theorem squareCouplingErrorTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    Tendsto (fun Y : ℝ => activeScale w Y^2*(4/activeScale w Y^4)) atTop (𝓝 0) := by
  have h := (((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
    (activeScaleTendsto hdiv)).const_div_atTop (4 : ℝ))
  apply h.congr'
  filter_upwards [(activeScaleTendsto hdiv).eventually_gt_atTop 0] with Y hξ
  dsimp only [Function.comp_apply]
  field_simp
  <;> ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal complete reading length has the unchanged leading active-square scale. -/
theorem phaseReadLengthOverSquareTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g) :
    Tendsto (fun Y : ℝ => (phaseReadLength w C' g Y : ℝ)/activeScale w Y^2) atTop (𝓝 1) := by
  have h := (wordLengthOverSquareTendsto hdiv hC' hg).add (marginOverSquareTendsto hdiv hC')
  simpa only [phaseReadLength,Nat.cast_add,add_div,add_zero] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact normalized pair-comparison error using the genuine common arithmetic exception. -/
def collisionTransferError (w : ℕ → ℕ) (C : ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) : ℝ :=
  2*(g : ℝ)*phaseReadLength w C' g Y*(arithmeticFailureMass w C C' g Y+4/activeScale w Y^4)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the normalized original-source pair comparison loses a quantity tending to zero. -/
theorem collisionTransferErrorTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {C' : ℝ} (hC' : 0 ≤ C')
    {g : ℕ} (hg : 0 < g) : Tendsto (collisionTransferError w C C' g) atTop (𝓝 0) := by
  have hprob := (squareArithmeticFailureMassTendsto hdiv C hC hC' hg).add (squareCouplingErrorTendsto hdiv)
  simp only [zero_add] at hprob
  have h := ((phaseReadLengthOverSquareTendsto hdiv hC' hg).mul hprob).const_mul (2*(g : ℝ))
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [(activeScaleTendsto hdiv).eventually_gt_atTop 0] with Y hξ
  unfold collisionTransferError
  field_simp
  <;> ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact active length and AP point-mass normalization multiplying the cumulative pair increment. -/
def collisionTransferFactor (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) : ℝ :=
  (phaseReadLength w C' g Y : ℝ)/((wordLength w C' g Y-margin w C' Y : ℕ) : ℝ)*
    (1+4*(modulus w Y : ℝ)/sampleScale w Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), both actual collision normalizations tend to one along every real output scale. -/
theorem collisionTransferFactorTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g) :
    Tendsto (collisionTransferFactor w C' g) atTop (𝓝 1) := by
  have hlen := (phaseReadLengthOverSquareTendsto hdiv hC' hg).div
    (phaseLengthOverSquareTendsto hdiv C' hg) (by norm_num : (1 : ℝ) ≠ 0)
  have hmass := (tendsto_const_nhds (x := (1 : ℝ))).add ((modulusDivSampleTendsto hdiv).const_mul 4)
  have h := hlen.mul hmass
  simp only [one_div_one,mul_zero,add_zero,mul_one] at h
  apply h.congr'
  filter_upwards [(activeScaleTendsto hdiv).eventually_gt_atTop 0] with Y hξ
  unfold collisionTransferFactor
  dsimp only [Pi.div_apply]
  field_simp

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.squareArithmeticFailureMassTendsto
#print axioms LambertDigits.Additive.Active.collisionTransferErrorTendsto
#print axioms LambertDigits.Additive.Active.collisionTransferFactorTendsto
