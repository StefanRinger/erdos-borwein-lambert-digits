import LambertDigits.NumberFields.Binary.Law.Doubled.Rates
import LambertDigits.NumberFields.Binary.Law.LowFrequencyPair
import LambertDigits.NumberFields.Binary.Law.OriginalModelReplacement
import LambertDigits.NumberFields.Binary.Law.OriginalPeriodicAverages
import LambertDigits.NumberFields.Binary.Law.Doubled.RationalPeriodicPoissonLimit

/-!
# Doubled width: Closing the fixed original mark/phase model

The exact real source average is first replaced by the period average
after summing the absolute rational kernel weights. Its error has no
factor equal to the number of source gaps. The remaining positive-gap
model keeps the actual active Poisson mean and has the literal factor
`t / (2 * r)`.
-/

noncomputable section
open LambertDigits.NumberFields.Binary.Law.WeightedPoisson
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Binary.Law.Doubled
set_option backward.isDefEq.respectTransparency false
open WeightedPoisson

/-- the real
dyadic average of the fixed original joint-label record can be replaced
by its full period mean after summing the rational kernel weights.
-/
theorem originalFixedModelError :
    ∃ C : ℝ, 0 < C ∧ ∀ c t : ℕ, ∀ d : LambertDigits.NumberFields.Binary.Law.PartiallyActiveData c t,
      ∀ r R γ P k : ℕ, 0 < r → ∀ μ : Fin (d.factors.maxMultiplier + 1) → ℝ, ∀ L u : ℝ,
      (∀ i, 0 ≤ μ i) → 1 ≤ L → 1 ≤ u → ∀ S : Finset ℕ,
        ‖originalLabelModelSum d r R γ P k μ L u S -
          (∑ b ∈ S, originalPeriodicWeight d r R γ P k (b : ℤ) *
            WeightedPoisson.rawMean Fin.val μ
              (fun J => kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t)))‖ ≤
          ((2 * (d.markPeriod r P k : ℝ) + 1) / u) * ((t : ℝ) * C) := by
  obtain ⟨C, hC, hweights⟩ := rationalNaturalWeightedError
  refine ⟨C, hC, ?_⟩
  intro c t d r R γ P k hr μ L u hμ hL hu S
  apply hweights _ Fin.val μ hμ r t hr d.one_le_t L hL S
    (originalLabelSourceMean d r R γ P k u)
    (fun b => originalPeriodicWeight d r R γ P k (b : ℤ))
    ((2 * (d.markPeriod r P k : ℝ) + 1) / u) (by positivity)
  intro b hb
  exact originalPeriodicPairAverageError d r R γ P k b hu

variable {c t : ℕ} (d : LambertDigits.NumberFields.Binary.Law.PartiallyActiveData c t)

/-- Every fixed original
mark/phase record has the exact positive-gap model limit on all real
source scales in `[sqrt X, X]`, with its genuine active Poisson mean.
-/
theorem originalFixedModelUniform {r : ℕ} (hr : 0 < r) (R γ P k : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖originalLabelModelSum d r R γ P k
          (d.middleMean X u) (doubleWidth X) u (Icc 1 (H X)) -
        ((t : ℂ) / r / 2) * periodicWeightMean (d.markPeriod r P k)
          (originalPeriodicWeight d r R γ P k)‖ ≤ ε := by
  obtain ⟨C, hC, herror⟩ := originalFixedModelError
  have hhalf : 0 < ε / 2 := half_pos hε
  have hsmall : Tendsto (fun X : ℝ =>
      ((2 * (d.markPeriod r P k : ℝ) + 1) / sqrt X) * ((t : ℝ) * C))
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun X : ℝ =>
        (2 * (d.markPeriod r P k : ℝ) + 1) / sqrt X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    simpa only [zero_mul] using hbase.mul_const ((t : ℝ) * C)
  filter_upwards [hsmall.eventually (ge_mem_nhds hhalf),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 1,
    doubleWidth_tendsto.eventually_ge_atTop 1,
    LambertDigits.NumberFields.Binary.Law.Doubled.WeightedPoisson.rationalColoredPeriodicModelUniform Fin.val d.factors.primeColor hr d.one_le_t (d.markPeriod_pos r P k)
      (originalPeriodicWeight d r R γ P k)
      (originalPeriodicWeightPeriodic d r R γ P k)
      (originalPeriodicWeightNorm d r R γ P k)
      (originalPeriodicWeightEven d r R γ P k) (ε / 2) hhalf]
    with X hsmallX hsqrt hL hmodel
  intro u hu
  have huone : 1 ≤ u := hsqrt.trans hu.1
  have hsource := herror c t d r R γ P k hr
    (d.middleMean X u) (doubleWidth X) u
    (d.middleMean_nonneg X u) hL huone (Icc 1 (H X))
  have hsourceSmall :
      ‖originalLabelModelSum d r R γ P k
          (d.middleMean X u) (doubleWidth X) u (Icc 1 (H X)) -
        rationalPositiveKernelSum Fin.val r t (originalPeriodicWeight d r R γ P k)
          (d.middleMean X u) (doubleWidth X) (H X)‖ ≤ ε / 2 := by
    apply hsource.trans
    apply le_trans _ hsmallX
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) hC.le)
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) hu.1
  have hmodelSmall := hmodel u hu
  have hnormalize :
      (((t : ℂ) / r) * periodicWeightMean (d.markPeriod r P k)
        (originalPeriodicWeight d r R γ P k)) / 2 =
      ((t : ℂ) / r / 2) * periodicWeightMean (d.markPeriod r P k)
        (originalPeriodicWeight d r R γ P k) := by ring
  rw [hnormalize] at hmodelSmall
  calc
    _ ≤ ‖originalLabelModelSum d r R γ P k
          (d.middleMean X u) (doubleWidth X) u (Icc 1 (H X)) -
        rationalPositiveKernelSum Fin.val r t (originalPeriodicWeight d r R γ P k)
          (d.middleMean X u) (doubleWidth X) (H X)‖ +
        ‖rationalPositiveKernelSum Fin.val r t (originalPeriodicWeight d r R γ P k)
          (d.middleMean X u) (doubleWidth X) (H X) -
          ((t : ℂ) / r / 2) * periodicWeightMean (d.markPeriod r P k)
            (originalPeriodicWeight d r R γ P k)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hsourceSmall hmodelSmall
    _ = ε := by ring

end LambertDigits.NumberFields.Binary.Law.Doubled
