import LambertDigits.Profiles.Adaptive.GaussianConvolution
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! # The common nonzero shift and the positive infinite Gaussian product

The existing pointwise Fourier inversion theorem proves nonvanishing.
Countability of zeros and selection of one real shift are proved explicitly.
-/
noncomputable section
open Filter Set MeasureTheory Complex
open scoped Classical Topology BigOperators FourierTransform RealInnerProductSpace
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem analyticZeroSetCountable {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F Set.univ) (hne : ∃ z : ℂ, F z ≠ 0) :
    Set.Countable {z : ℂ | F z = 0} := by
  obtain ⟨z, hz⟩ := hne
  have hcod : ({z : ℂ | F z = 0} : Set ℂ)ᶜ ∈ Filter.codiscrete ℂ :=
    hF.preimage_zero_mem_codiscrete hz
  have hclosed := (compl_mem_codiscrete_iff.mp hcod).1
  have hdiscrete := (compl_mem_codiscrete_iff.mp hcod).2
  exact hclosed.isLindelof.countable_of_isDiscrete hdiscrete

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem realZeroSetCountable {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F Set.univ) (hne : ∃ z : ℂ, F z ≠ 0) :
    Set.Countable {t : ℝ | F (t : ℂ) = 0} := by
  exact (analyticZeroSetCountable hF hne).preimage Complex.ofReal_injective

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem commonNonzeroRealShift {ι : Type*} [Countable ι]
    (F : ι → ℂ → ℂ)
    (hF : ∀ i, AnalyticOnNhd ℂ (F i) Set.univ)
    (hne : ∀ i, ∃ z : ℂ, F i z ≠ 0) :
    ∃ t : ℝ, ∀ i, F i (t : ℂ) ≠ 0 := by
  let Z : Set ℝ := ⋃ i, {t : ℝ | F i (t : ℂ) = 0}
  have hZ : Z.Countable := Set.countable_iUnion fun i =>
    realZeroSetCountable (hF i) (hne i)
  have hneZ : Z ≠ Set.univ := by
    intro h
    exact Set.not_countable_univ (h ▸ hZ)
  obtain ⟨t, ht⟩ := Set.nonempty_compl.mpr hneZ
  refine ⟨t, ?_⟩
  intro i hi
  exact ht (Set.mem_iUnion.mpr ⟨i, hi⟩)

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem complexProductNormPositive {ι : Type*} (F : ι → ℂ)
    (hne : ∀ i, F i ≠ 0) (hsum : Summable fun i => ‖F i - 1‖) :
    Multipliable F ∧ 0 < ∏' i, ‖F i‖ := by
  have heq (i : ι) : 1 + (F i - 1) = F i := by ring
  have hmul : Multipliable F := by
    simpa only [heq] using
      (multipliable_one_add_of_summable hsum : Multipliable fun i => 1 + (F i - 1))
  have hnzero : ∏' i, F i ≠ 0 := by
    have hh : ∀ i, 1 + (F i - 1) ≠ 0 := by
      intro i
      simpa only [heq] using hne i
    simpa only [heq] using tprod_one_add_ne_zero_of_summable hh hsum
  refine ⟨hmul, ?_⟩
  rw [← hmul.norm_tprod]
  exact norm_pos_iff.mpr hnzero

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianLaplaceFourierIdentity (u : ℝ → ℂ) (y : ℝ) :
    gaussianLaplaceTransform u (((-2 * Real.pi * y : ℝ) : ℂ) * Complex.I) =
      𝓕 (gaussianLaplaceKernel u 0) y := by
  rw [gaussianLaplaceTransform, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [gaussianLaplaceKernel, zero_mul, add_zero, smul_eq_mul]
  have ha : (((-2 * Real.pi * y : ℝ) : ℂ) * Complex.I) * (x : ℂ) =
      ((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [ha, Complex.exp_add]
  ring

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianLaplaceNonzero {u : ℝ → ℂ}
    (hu : AEStronglyMeasurable u volume) (hbound : ∀ x, ‖u x‖ ≤ 1)
    {x : ℝ} (hx : ContinuousAt u x) (hne : u x ≠ 0) :
    ∃ z : ℂ, gaussianLaplaceTransform u z ≠ 0 := by
  by_contra hbad
  push_neg at hbad
  have hfourier : 𝓕 (gaussianLaplaceKernel u 0) = 0 := by
    funext y
    exact (gaussianLaplaceFourierIdentity u y).symm.trans (hbad _)
  have hint := gaussianLaplaceKernelIntegrable hu hbound (0 : ℂ)
  have hcont : ContinuousAt (gaussianLaplaceKernel u 0) x := by
    apply hx.mul
    exact (Complex.continuous_exp.comp (by fun_prop)).continuousAt
  have hinv := hint.fourierInv_fourier_eq
    (by rw [hfourier]; exact integrable_zero ℝ ℂ volume) hcont
  have hz : gaussianLaplaceKernel u 0 x = 0 := by simpa [hfourier, Real.fourierInv_eq] using hinv.symm
  exact (mul_ne_zero hne (Complex.exp_ne_zero _)) hz

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianConvolutionNonzero {u : ℝ → ℂ}
    (hu : AEStronglyMeasurable u volume) (hbound : ∀ x, ‖u x‖ ≤ 1)
    {x : ℝ} (hx : ContinuousAt u x) (hne : u x ≠ 0) :
    ∃ z : ℂ, entireGaussianConvolution u z ≠ 0 := by
  obtain ⟨z,hz⟩ := gaussianLaplaceNonzero hu hbound hx hne
  refine ⟨z, ?_⟩
  apply mul_ne_zero _ hz
  apply mul_ne_zero _ (Complex.exp_ne_zero _)
  apply Complex.ofReal_ne_zero.mpr
  have hc : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  exact hc.ne'

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.analyticZeroSetCountable
#print axioms LambertDigits.Profiles.Adaptive.realZeroSetCountable
#print axioms LambertDigits.Profiles.Adaptive.commonNonzeroRealShift
#print axioms LambertDigits.Profiles.Adaptive.complexProductNormPositive
#print axioms LambertDigits.Profiles.Adaptive.gaussianLaplaceFourierIdentity
#print axioms LambertDigits.Profiles.Adaptive.gaussianLaplaceNonzero
#print axioms LambertDigits.Profiles.Adaptive.gaussianConvolutionNonzero
