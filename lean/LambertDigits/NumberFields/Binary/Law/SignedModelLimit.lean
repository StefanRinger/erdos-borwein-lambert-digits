import LambertDigits.NumberFields.Binary.Law.ComplexModelReplacement
import LambertDigits.NumberFields.Binary.Law.SignedModelComparison
import LambertDigits.NumberFields.Binary.SignedPhase

/-! # Vanishing of the genuine signed low model

Case II. A fixed cap is chosen before the source
limit. Dynamic and fixed marks are compared after summing absolute
kernel mass; the fixed signed period has exactly zero one-source mean.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.PrimeInputs
open scoped Classical Topology BigOperators
namespace LambertDigits.NumberFields.Binary.Law
set_option backward.isDefEq.respectTransparency false
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- The entire fixed signed model tends to zero at the original real scales. -/
theorem signedFixedModelZeroUniform {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (P k : ℕ)
    (T : ℤ → ℂ) (hT : ∀ u, ‖T u‖ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖complexLabelModelSum d (d.signedPeriodicMark q P k χ T)
        (d.middleMean X u) (Doubled.doubleWidth X) u (Icc 1 (H X))‖ ≤ ε := by
  have hz : periodsMean (signedPeriod q (signedLocalModulus P k))
      (d.signedPeriodicMark q P k χ T) = 0 := by
    rw [periodsMean, d.signedPeriodicMark_range_sum_zero q P k χ hχ T, zero_div]
  have hh := complexFixedModelUniform d (d.signedPeriodicMark q P k χ T)
    (d.signedPeriodicMark_periodic q P k χ T)
    (d.norm_signedPeriodicMark_le_one q P k χ T hT) ε hε
  simpa only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, sub_zero] using hh

/-- No per-gap type error survives the dynamic-to-fixed signed comparison. -/
theorem signedDynamicModelZeroUniform {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hnon : χ ≠ 1) (P₀ : ℕ)
    (hS₀ : ∀ p ∈ d.factors.S₀, p ≤ P₀)
    (hχ : ∀ p : ℕ, p.Prime → P₀ < p → χ (p : ZMod q) = (-1 : ℂ) ^ d.e p 1)
    (T : ℤ → ℂ) (hT : ∀ u, ‖T u‖ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖complexLabelModelSum d (d.signedPeriodicMark q (P X) (2 * P X) χ T)
        (d.middleMean X u) (Doubled.doubleWidth X) u (Icc 1 (H X))‖ ≤ ε := by
  obtain ⟨C, hC, hreplace⟩ := complexModelReplacementBound d
  have hCapError : Tendsto (fun v : ℕ => (12 * C) * LambertDigits.Binary.badTypeError v (2 * v))
      atTop (𝓝 0) := by
    simpa using LambertDigits.Binary.badTypeError_diagonal_tendsto_zero.const_mul (12 * C)
  obtain ⟨cap, hcap, hCapSmall⟩ := (show ∀ᶠ v : ℕ in atTop,
      P₀ ≤ v ∧ (12 * C) * LambertDigits.Binary.badTypeError v (2 * v) ≤ ε / 4 from by
    filter_upwards [eventually_ge_atTop P₀,
      hCapError.eventually (ge_mem_nhds (show 0 < ε / 4 by linarith))]
      with v hv he
    exact ⟨hv, he⟩).exists
  have hSfixed : ∀ p ∈ d.factors.S₀, p ≤ cap := fun p hp => (hS₀ p hp).trans hcap
  have hDynamicError := hCapError.comp LambertDigits.Arithmetic.Model.PaperParameter.P_tendsto
  filter_upwards [signedFixedModelZeroUniform d χ hnon cap (2 * cap) T hT (ε / 2) (by linarith),
    hDynamicError.eventually (ge_mem_nhds (show 0 < ε / 4 by linarith)),
    LambertDigits.Arithmetic.Model.PaperParameter.P_tendsto.eventually_ge_atTop P₀,
    Doubled.doubleWidth_tendsto.eventually_ge_atTop 1,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 2, eventually_H_le_sqrt]
    with X hFixed hDynSmall hP hL hroot hH
  intro u hu
  have hup : 0 < u := by linarith [hu.1]
  have hSdynamic : ∀ p ∈ d.factors.S₀, p ≤ P X := fun p hp => (hS₀ p hp).trans hP
  let dynamic := complexLabelModelSum d (d.signedPeriodicMark q (P X) (2 * P X) χ T)
    (d.middleMean X u) (Doubled.doubleWidth X) u (Icc 1 (H X))
  let fixed := complexLabelModelSum d (d.signedPeriodicMark q cap (2 * cap) χ T)
    (d.middleMean X u) (Doubled.doubleWidth X) u (Icc 1 (H X))
  have hSecond : ‖dynamic - fixed‖ ≤ ε / 2 := by
    have hb := hreplace (d.signedPeriodicMark q (P X) (2 * P X) χ T)
      (d.signedPeriodicMark q cap (2 * cap) χ T) (d.middleMean X u)
      (Doubled.doubleWidth X) u
      (12 * (LambertDigits.Binary.badTypeError (P X) (2 * P X) + LambertDigits.Binary.badTypeError cap (2 * cap)))
      (d.middleMean_nonneg X u) hL
      (mul_nonneg (by norm_num) (add_nonneg
        (LambertDigits.Binary.badTypeError_nonneg _ _) (LambertDigits.Binary.badTypeError_nonneg _ _))) (Icc 1 (H X))
      (fun b hb => signedLabelMeansMismatchLe d χ P₀ hχ T hT
        (P X) (2 * P X) cap (2 * cap) hP hcap hSdynamic hSfixed b hup
          ((by exact_mod_cast (mem_Icc.mp hb).2 : (b : ℝ) ≤ H X).trans (hH.trans hu.1)))
    change ‖dynamic - fixed‖ ≤ _ at hb
    apply hb.trans
    change (12 * C) * LambertDigits.Binary.badTypeError (P X) (2 * P X) ≤ ε / 4 at hDynSmall
    nlinarith
  have hFirst : ‖fixed‖ ≤ ε / 2 := hFixed u hu
  change ‖dynamic‖ ≤ ε
  exact (norm_le_norm_sub_add dynamic fixed).trans ((add_le_add hSecond hFirst).trans (by linarith))

end LambertDigits.NumberFields.Binary.Law
