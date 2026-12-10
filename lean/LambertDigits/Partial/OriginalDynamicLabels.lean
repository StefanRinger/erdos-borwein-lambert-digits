import LambertDigits.Partial.OriginalLabelWeights
import LambertDigits.Partial.DynamicOriginalKernel
import LambertDigits.Partial.DynamicMarkPeriod

/-! # The original low kernel with a dynamic mark record

The literal original joint labels are approximated only inside bounded
kernels. The source remains real. The cap grows before the source coupling;
the later fixed-cap passage is paid against absolute Poisson kernel mass.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical Topology BigOperators
namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: prop:res-collision-upper (Proposition 3.4), the finite
original joint-label replacement inside the bounded rational low kernel. -/
theorem originalLabelKernelFiniteError (r R γ P k : ℕ) {X u M : ℝ}
    (hu : 0 < u) (hM : 0 ≤ M) (hS : ∀ p ∈ d.factors.S₀, p ≤ P)
    (S : Finset ℕ) (hgap : ∀ b ∈ S, (b : ℝ) ≤ u)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M) :
    ‖originalRationalKernelSum d r 0 X u S
        (labelPairIndicator (d.literalMarkLabel r) (acceptedOriginalLabels c t r R γ)) -
      originalRationalKernelSum d r 0 X u S
        (labelPairIndicator (d.periodicMarkLabel r P k) (acceptedOriginalLabels c t r R γ))‖ ≤
      6 * M * (S.card : ℝ) * LambertDigits.Binary.badTypeError P k := by
  unfold originalRationalKernelSum
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ S, ‖originalRealKernelMean d X u b (((r : ℝ) * b + (0 : ℤ)) / t)
        (labelPairIndicator (d.literalMarkLabel r) (acceptedOriginalLabels c t r R γ) b) -
      originalRealKernelMean d X u b (((r : ℝ) * b + (0 : ℤ)) / t)
        (labelPairIndicator (d.periodicMarkLabel r P k) (acceptedOriginalLabels c t r R γ) b)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _b ∈ S, 6 * M * LambertDigits.Binary.badTypeError P k := by
      apply sum_le_sum
      intro b hb
      exact originalLabelPairMismatchLe d r R γ P k b hu (hgap b hb) hM hS
        (fun n => kernel (L₀ X) (originalRealDefect d b (((r : ℝ) * b + (0 : ℤ)) / t) n))
        (fun n => hK _)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the entire original
low kernel reaches the actual active two-Poisson model with the admissible
dynamic joint-label record, uniformly over every inner real source scale.
-/
theorem originalDynamicLabelModelUniform {r : ℕ} (hr : 0 < r) (R γ : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖originalRationalKernelSum d r 0 X u (Icc 1 (H X))
          (labelPairIndicator (d.literalMarkLabel r) (acceptedOriginalLabels c t r R γ)) -
        rationalModelKernelSum d r 0 X u (Icc 1 (H X))
          (labelPairIndicator (d.periodicMarkLabel r (P X) (2 * P X))
            (acceptedOriginalLabels c t r R γ))‖ ≤ ε := by
  obtain ⟨CK, hCK, hK⟩ := kernel_uniform_bound
  have hRate : Tendsto (fun X => (6 * CK) *
      ((H X : ℝ) * LambertDigits.Binary.badTypeError (P X) (2 * P X) / L₀ X)) atTop (𝓝 0) := by
    simpa using dynamicMarkErrorGapRate.const_mul (6 * CK)
  filter_upwards [dynamicOriginalKernelUniform d (ε / 2) (by linarith),
    hRate.eventually (ge_mem_nhds (show 0 < ε / 2 by linarith)),
    L₀_tendsto.eventually_ge_atTop 1,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 2, eventually_H_le_sqrt,
    LambertDigits.Arithmetic.Model.PaperParameter.P_tendsto.eventually_ge_atTop (d.factors.S₀.sup id),
    dynamicMarkPeriodLeInnerPower d r (1 / 8) (by norm_num),
    dynamicMarkPeriodFourLeInner d r, dynamicMarkPeriodCoprimePrimes d r]
    with X hModel hRateX hL hroot hH hP hQpow hQfour hcop
  intro u hu
  have hup : 0 < u := by linarith [hu.1]
  have hLp : 0 < L₀ X := by linarith
  have hS : ∀ p ∈ d.factors.S₀, p ≤ P X := by
    intro p hp
    exact (le_sup (f := id) hp).trans hP
  have hcard : (Icc 1 (H X)).card ≤ H X := by simp
  have hcardEq : (Icc 1 (H X)).card = H X := by simp
  have hfinite := originalLabelKernelFiniteError d r R γ (P X) (2 * P X)
    hup (div_nonneg hCK.le hLp.le) hS (Icc 1 (H X))
    (fun b hb => (by exact_mod_cast (mem_Icc.mp hb).2 : (b : ℝ) ≤ H X).trans
      (hH.trans hu.1)) (hK (L₀ X) hLp)
  have hfirst : ‖originalRationalKernelSum d r 0 X u (Icc 1 (H X))
        (labelPairIndicator (d.literalMarkLabel r) (acceptedOriginalLabels c t r R γ)) -
      originalRationalKernelSum d r 0 X u (Icc 1 (H X))
        (labelPairIndicator (d.periodicMarkLabel r (P X) (2 * P X))
          (acceptedOriginalLabels c t r R γ))‖ ≤ ε / 2 := by
    apply hfinite.trans
    calc
      _ = 6 * (CK / L₀ X) * (H X : ℝ) * LambertDigits.Binary.badTypeError (P X) (2 * P X) := by rw [hcardEq]
      _ = (6 * CK) * ((H X : ℝ) * LambertDigits.Binary.badTypeError (P X) (2 * P X) / L₀ X) := by ring
      _ ≤ _ := hRateX
  have hsecond := hModel r hr 0 u hu (dynamicMarkPeriod d r X)
    (d.markPeriod_pos r (P X) (2 * P X))
    (by
      have hh := hQfour u hu.1
      have hnonneg : (0 : ℝ) ≤ dynamicMarkPeriod d r X := Nat.cast_nonneg _
      linarith)
    (hQpow u hu.1) (by
      intro p hp
      have hh := two_shift_prime_window_mem hup.le hp
      exact hcop p hh.1 (Finset.mem_filter.mp hp).2)
    (Icc 1 (H X)) hcard (fun b hb => mem_Icc.mp hb)
    (labelPairIndicator (d.periodicMarkLabel r (P X) (2 * P X))
      (acceptedOriginalLabels c t r R γ))
    (fun b hb n => labelPairIndicatorNormLe _ _ b n)
    (fun b hb => labelPairIndicatorPeriodic (dynamicMarkLabelPeriodic d r X) _ b)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hfirst hsecond).trans (by linarith))

end LambertDigits.Partial
