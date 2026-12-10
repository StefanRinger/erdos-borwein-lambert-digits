import LambertDigits.Additive.PowerPairLowRates
import LambertDigits.Additive.PowerPairGapSet
import LambertDigits.Additive.PowerGapCapRates
import LambertDigits.Additive.PowerPairPoisson

/-! # Closed low-frequency replacement for the genuine nonlinear source sum -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Collision
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
source-dependent rests, common cap, pairwise sieve errors and independent
double-profile sum give an explicit vanishing low-frequency majorant. -/
theorem powerPairLowModelMajorant {alpha : ℝ} (ha : 1/2<alpha) (ha3 : alpha<3) :
    ∃C R : ℝ, 0<C ∧ 0<R ∧ ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (sqrt X) X,
      ‖powerPairLow alpha (Nonlinear.exponentCap alpha X) X u-powerPairPoisson alpha X u‖≤
        powerPairLowError C R (3*alpha+6) X := by
  obtain ⟨C,hC,hK⟩ := kernel_uniform_bound
  obtain ⟨R,hR,hshift⟩ := twoKernelShiftEnvelope
  refine ⟨C,R,hC,hR,?_⟩
  have hwsmall := w_div_L₀_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1))
  filter_upwards [wideTwoSiteTestUniform,
    powerPairGapRangesEventually ha ha3 (by norm_num : (0 : ℝ)<1),
    powerPairGapSetBoundEventually ha ha3,
    gapCapFailurePowerTenEventually (1+(3*alpha+6)^2),
    lambda_tendsto.eventually_ge_atTop 1,L₀_tendsto.eventually_ge_atTop 1,
    tendsto_sqrt_atTop.eventually_ge_atTop 1,hwsmall]
    with X htest hrange hgaps hcap hLambda hL hsqrt hw
  intro u hu
  let K := Nonlinear.exponentCap alpha X
  let μ := mean (twoShiftPrimeWindow X u)
  let B := powerPairGapSet alpha X
  let good := gapCapGood X u B
  let M := C/L₀ X
  let A := R*(w X : ℝ)/(L₀ X)^3
  let err := 16/lambda X^4+1/u
  have hu0 : 0<u := lt_of_lt_of_le zero_lt_one (hsqrt.trans hu.1)
  have hL0 : 0<L₀ X := lt_of_lt_of_le zero_lt_one hL
  have hLambda0 : 0<lambda X := lt_of_lt_of_le zero_lt_one hLambda
  have hwL : (w X : ℝ)≤L₀ X := (div_le_one hL0).mp hw.le
  have hKn (x : ℝ) : ‖kernel (L₀ X) x‖≤M := hK _ hL0 x
  have hM : 0≤M := div_nonneg hC.le hL0.le
  have hShift : ∀x y δ ε : ℝ, |δ|≤(w X : ℝ) → |ε|≤(w X : ℝ) →
      ‖kernel (L₀ X) (x+δ)*kernel (L₀ X) (y+ε)-kernel (L₀ X) x*kernel (L₀ X) y‖≤
        A*(gridProfile (L₀ X) x*gridProfile (L₀ X) y) :=
    hshift _ hL0 _ (Nat.cast_nonneg _) hwL
  have hGood : ∀kl∈powerExponentPairs alpha K,∀n∈sample u,good n →
      outsideCount X u n≤w X ∧ outsideCount X u (n+powerPairGap alpha kl)≤w X := by
    intro kl hkl n hn hgood
    exact gapCapAtZeroAndGap hgood (zeroMemPowerPairGapSet alpha X) (powerPairGapMem hkl)
  have hProfile : ∀kl∈powerExponentPairs alpha K,
      ‖twoSiteMiddleMean X u (powerPairGap alpha kl)
          (fun z => (twoKernelProfile (L₀ X) kl.1 kl.2 z : ℂ))-
        poissonPairMean μ (fun z => (twoKernelProfile (L₀ X) kl.1 kl.2 z : ℂ))‖≤err := by
    intro kl hkl
    simpa only [one_mul,mul_one,err] using htest u hu _ (powerPairGapPos hkl) (hrange kl hkl).1
      (fun z => (twoKernelProfile (L₀ X) kl.1 kl.2 z : ℂ)) 1
      (twoKernelProfileNormLe hL0 _ _)
  have hKernel : ∀kl∈powerExponentPairs alpha K,
      ‖twoSiteMiddleMean X u (powerPairGap alpha kl) (twoKernelTest (L₀ X) kl.1 kl.2)-
        poissonPairMean μ (twoKernelTest (L₀ X) kl.1 kl.2)‖≤M^2*err := by
    intro kl hkl
    have hh := htest u hu _ (powerPairGapPos hkl) (hrange kl hkl).1
      (twoKernelTest (L₀ X) kl.1 kl.2) (M^2) (by
        intro z
        rw [twoKernelTest,norm_mul,pow_two]
        exact mul_le_mul (hKn _) (hKn _) (norm_nonneg _) hM)
    exact hh.trans_eq (by dsimp only [err]; ring)
  have hβ : sourceBadMean u good≤1/lambda X^10 := by
    exact hcap u hu.1 B (powerPairGapSetCardBound ha hLambda)
      (fun b hb => (hgaps b hb).trans hu.1)
  have hh := powerPairLowModelError hu0 (mean_nonneg _) hL
    (show 0≤A by dsimp [A]; positivity) K good hKn hShift hGood hProfile hKernel
  apply hh.trans
  exact powerPairLowErrorMajorizes hLambda0 hL0
    (lt_of_lt_of_le zero_lt_one hsqrt) hu.1 hC.le hR.le (by linarith)
    (Nat.cast_nonneg _) (powerExponentPairCardBound ha hLambda) hβ

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), all low
source replacements are now proved at every real scale with the true
common cap, actual two-site model and source-dependent remainder. -/
theorem powerPairLowModelUniform {alpha : ℝ} (ha : 1/2<alpha) (ha3 : alpha<3)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (sqrt X) X,
      ‖powerPairLow alpha (Nonlinear.exponentCap alpha X) X u-powerPairPoisson alpha X u‖≤ε := by
  obtain ⟨C,R,hC,hR,hmajorant⟩ := powerPairLowModelMajorant ha ha3
  filter_upwards [hmajorant,(powerPairLowErrorTendsto C R (3*alpha+6)).eventually
    (ge_mem_nhds hε)] with X hX herr
  intro u hu
  exact (hX u hu).trans herr

end LambertDigits.Additive
