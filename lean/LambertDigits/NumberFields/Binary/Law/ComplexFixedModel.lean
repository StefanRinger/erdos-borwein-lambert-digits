import LambertDigits.NumberFields.Binary.Law.ComplexPeriodic
import LambertDigits.NumberFields.Binary.Law.Doubled.RationalPeriodicPoissonLimit
import LambertDigits.NumberFields.Binary.Law.RationalNaturalWeights

/-! # The complete bounded complex periodic low model

Case II. Absolute kernel mass is summed before the
fixed-period error. The limiting product mean is exactly the square of
the original complex one-site period mean, with unordered-gap factor one half.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.PrimeInputs
open scoped Classical Topology BigOperators
namespace LambertDigits.NumberFields.Binary.Law
open WeightedPoisson
set_option backward.isDefEq.respectTransparency false

variable {c t : ℕ} (d : PartiallyActiveData c t)

def complexLabelModelSum (f : ℕ → ℂ) (μ : Fin (d.factors.maxMultiplier + 1) → ℝ)
    (L u : ℝ) (S : Finset ℕ) : ℂ :=
  ∑ b ∈ S, sourcesMean u (complexPairTest f b) *
    rawMean Fin.val μ (fun J => kernel L ((J : ℝ) - (b : ℝ)))

/-- The full fixed-period complex source is replaced after summing the kernel. -/
theorem complexFixedModelError :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, ∀ hq : NeZero q,
      ∀ f : ℕ → ℂ, Function.Periodic f q → (∀ n, ‖f n‖ ≤ 1) →
      ∀ μ : Fin (d.factors.maxMultiplier + 1) → ℝ, ∀ L u : ℝ,
      (∀ i, 0 ≤ μ i) → 1 ≤ L → 1 ≤ u → ∀ S : Finset ℕ,
        ‖complexLabelModelSum d f μ L u S -
          (∑ b ∈ S, complexPairCorrelation q f b * rawMean Fin.val μ
            (fun J => kernel L ((J : ℝ) - (b : ℝ))))‖ ≤
              ((4 * (q : ℝ) + 1) / u) * C := by
  obtain ⟨C, hC, hweights⟩ := rationalNaturalWeightedError
  refine ⟨C, hC, ?_⟩
  intro q hq f hper hf μ L u hμ hL hu S
  have h := hweights _ Fin.val μ hμ 1 1 (by decide) (by decide) L hL S
    (fun b => sourcesMean u (complexPairTest f b))
    (fun b => complexPairCorrelation q f b)
    ((4 * (q : ℝ) + 1) / u) (by positivity)
    (fun b _ => complexPairCorrelation_source_error f hper hf b hu)
  simpa only [complexLabelModelSum, Nat.cast_one, one_mul, div_one] using h

/-- The actual colored means and doubled Fourier width retain the exact half-square limit. -/
theorem complexFixedModelUniform {q : ℕ} [NeZero q] (f : ℕ → ℂ)
    (hper : Function.Periodic f q) (hf : ∀ n, ‖f n‖ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖complexLabelModelSum d f (d.middleMean X u) (Doubled.doubleWidth X) u (Icc 1 (H X)) -
        (periodsMean q f)^2 / 2‖ ≤ ε := by
  obtain ⟨C, hC, herror⟩ := complexFixedModelError d
  have hhalf : 0 < ε / 2 := half_pos hε
  have hsmall : Tendsto (fun X : ℝ => ((4 * (q : ℝ) + 1) / sqrt X) * C)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop).mul_const C
  filter_upwards [hsmall.eventually (ge_mem_nhds hhalf),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 1,
    Doubled.doubleWidth_tendsto.eventually_ge_atTop 1,
    Doubled.WeightedPoisson.rationalColoredPeriodicModelUniform Fin.val
      d.factors.primeColor (by decide : 0 < (1 : ℕ)) (by decide : 0 < (1 : ℕ))
      (NeZero.pos q) (complexPairCorrelation q f) (complexPairCorrelation_periodic f)
      (complexPairCorrelation_norm f hf) (complexPairCorrelation_even f) (ε / 2) hhalf]
    with X hsmallX hsqrt hL hmodel
  intro u hu
  have huone : 1 ≤ u := hsqrt.trans hu.1
  have hsource := herror q inferInstance f hper hf (d.middleMean X u)
    (Doubled.doubleWidth X) u (d.middleMean_nonneg X u) hL huone (Icc 1 (H X))
  have hsourceSmall : ‖complexLabelModelSum d f (d.middleMean X u) (Doubled.doubleWidth X) u (Icc 1 (H X)) -
      rationalPositiveKernelSum Fin.val 1 1 (complexPairCorrelation q f)
        (d.middleMean X u) (Doubled.doubleWidth X) (H X)‖ ≤ ε / 2 := by
    have hs : ‖complexLabelModelSum d f (d.middleMean X u) (Doubled.doubleWidth X) u (Icc 1 (H X)) -
        rationalPositiveKernelSum Fin.val 1 1 (complexPairCorrelation q f)
          (d.middleMean X u) (Doubled.doubleWidth X) (H X)‖ ≤ ((4 * (q : ℝ) + 1) / u) * C := by
      simpa only [rationalPositiveKernelSum, Nat.cast_one, one_mul, div_one] using hsource
    refine hs.trans ((le_trans ?_ hsmallX))
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by linarith) hu.1) hC.le
  have hmodelSmall := hmodel u hu
  simp only [Nat.cast_one, div_one, one_mul, complexPairCorrelation_mean] at hmodelSmall
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hsourceSmall hmodelSmall).trans_eq (by ring))

end LambertDigits.NumberFields.Binary.Law
