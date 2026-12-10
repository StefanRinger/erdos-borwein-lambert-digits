import LambertDigits.NumberFields.Binary.Law.Doubled.Rates
import LambertDigits.NumberFields.Binary.Law.Doubled.RationalOriginalKernel
import LambertDigits.NumberFields.Binary.Law.ActiveLowUniform

/-!
# Doubled width: Uniform original rational kernel transfer at every fixed source period

The original rational slope and source exponent are retained. This adapts the established ActiveLowUniform proof:
only the target becomes (r*b+s)/t and the profile constant becomes 3*t.
The threshold is uniform in r, s, source classes, weights, and u in [sqrt X,X].
The common Poisson mean is the actual active mean. There is no AS hypothesis,
no replacement series and no original collision upper-bound hypothesis.
-/

noncomputable section
open LambertDigits.NumberFields.Binary.Law.WeightedPoisson
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Binary.Law.Doubled

open LambertDigits.Partial (mixedSourceWeight mixedSourceWeightBound mixedSourceWeightPeriodic)

/-- The four existing low-frequency rates, with the rational raster factor
in the first summand only. -/
def rationalLowModelError (t C : ℕ) (CK CR X : ℝ) : ℝ :=
  (3 * (t : ℝ) * CR * (C : ℝ)) * ((w X : ℝ) / doubleWidth X) +
    ((CR * (C : ℝ)) * ((w X : ℝ) / (doubleWidth X) ^ 2)) * modelSumsRate X +
    (CK / doubleWidth X) * modelSumsRate X +
    (2 * CK) * ((LambertDigits.Collision.H X : ℝ) * tauGlobalBeta X / doubleWidth X)

/-- Vanishing rational-kernel
error at the unchanged natural-density parameters.
-/
theorem rationalLowModelErrorTendsto (t C : ℕ) (CK CR : ℝ) :
    Tendsto (rationalLowModelError t C CK CR) atTop (𝓝 0) := by
  have h1 := w_div_doubleWidth_tendsto.const_mul (3 * (t : ℝ) * CR * (C : ℝ))
  have h2 := (w_div_doubleWidth_sq_tendsto.const_mul (CR * (C : ℝ))).mul model_sums_rate_tendsto
  have h3 : Tendsto (fun X => (CK / doubleWidth X) * modelSumsRate X) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (inv_doubleWidth_tendsto.const_mul CK).mul model_sums_rate_tendsto
  have h4 := H_mul_tauGlobalBeta_div_doubleWidth_tendsto.const_mul (2 * CK)
  unfold rationalLowModelError
  simpa only [mul_zero, add_zero] using ((h1.add h2).add h3).add h4

variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Summed low-frequency
majorant for actual gaps and arbitrary bounded weights of a fixed period.
-/
theorem originalRationalKernelUniformMajorant :
    ∃ CK CR : ℝ, 0 < CK ∧ 0 < CR ∧
      ∀ Q : ℕ, 0 < Q → ∀ᶠ X : ℝ in atTop,
        ∀ r : ℕ, 0 < r → ∀ s : ℤ, ∀ u ∈ Set.Icc (sqrt X) X,
        ∀ S : Finset ℕ, S.card ≤ H X →
          (∀ q ∈ S, 1 ≤ q ∧ q ≤ H X) →
          ∀ g : ℕ → ℕ → ℂ,
          (∀ q ∈ S, ∀ n, ‖g q n‖ ≤ 1) →
          (∀ q ∈ S, Function.Periodic (g q) Q) →
            ‖originalRationalKernelSum d r s X u S g -
              rationalModelKernelSum d r s X u S g‖ ≤
                rationalLowModelError t d.remainderConstant CK CR X := by
  obtain ⟨CK, hCK, hKern⟩ := kernel_uniform_bound
  obtain ⟨CR, hCR, hRest⟩ := kernel_small_shift_bound
  refine ⟨CK, CR, hCK, hCR, ?_⟩
  intro Q hQ
  filter_upwards [colored_test_uniform (ι := Fin (d.factors.maxMultiplier + 1)),
    colored_periodic_test_uniform (ι := Fin (d.factors.maxMultiplier + 1)) hQ,
    doubleWidth_tendsto.eventually_ge_atTop 1,
    eventually_Cw_le_doubleWidth d.remainderConstant,
    LambertDigits.Arithmetic.Model.PaperParameter.w_tendsto.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.P_tendsto.eventually_ge_atTop (d.factors.S₀.sup id),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 2,
    LambertDigits.Additive.Model.global_omega_exception_uniform, lambda_tendsto.eventually_ge_atTop 1]
    with X hTest hPeriodic hL hw hwide hsmall hsqrt hBad hlam
  intro r hr s u hu S hcard hgap g hg hperiod
  have hLp : 0 < doubleWidth X := lt_of_lt_of_le zero_lt_one hL
  have hu2 : 2 ≤ u := hsqrt.trans hu.1
  have hup : 0 < u := by linarith
  have hsp : 0 < sqrt X := by linarith
  have hS₀ : ∀ p ∈ d.factors.S₀, p ≤ P X := by
    intro p hp
    exact (Finset.le_sup (f := id) hp).trans hsmall
  let M := CK / doubleWidth X
  let A := CR * ((d.remainderConstant : ℝ) * w X) / (doubleWidth X) ^ 2
  let ε := 16 / lambda X ^ 4 + 1 / u
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hK : ∀ x : ℝ, ‖kernel (doubleWidth X) x‖ ≤ M := hKern (doubleWidth X) hLp
  have hshift : ∀ x δ : ℝ, |δ| ≤ d.remainderWidth X →
      ‖kernel (doubleWidth X) (x + δ) - kernel (doubleWidth X) x‖ ≤ A * gridProfile (doubleWidth X) x := by
    intro x δ hδ
    exact hRest (doubleWidth X) hLp ((d.remainderConstant : ℝ) * w X) (by positivity)
      hw x δ (hδ.trans (d.remainder_width_le_constant hwide))
  have hProfil : ∀ q ∈ S, ‖middleRealProfileMean d X u (doubleWidth X) q (((r : ℝ) * q + s) / t) -
      d.poissonMean X u
        (fun j => Complex.ofReal (gridProfile (doubleWidth X) ((j : ℝ) - ((r : ℝ) * q + s) / t)))‖ ≤ ε := by
    intro q hq
    have hh := hTest d.factors.primeColor Fin.val u hu q (hgap q hq).1 (hgap q hq).2
      (fun j => Complex.ofReal (gridProfile (doubleWidth X) ((j : ℝ) - ((r : ℝ) * q + s) / t))) 1
      (fun j => norm_profile_le_one hLp _)
    simpa only [middleRealProfileMean, middleRealDefect, PartiallyActiveData.middleDifference,
      PartiallyActiveData.poissonMean, PartiallyActiveData.middleMean, Int.cast_natCast,
      mul_one, ε] using hh
  have hModel : ∀ q ∈ S, ‖middleRealKernelMean d X u q (((r : ℝ) * q + s) / t) (g q) -
      sourcesMean u (g q) * d.poissonMean X u
        (fun j => kernel (doubleWidth X) ((j : ℝ) - ((r : ℝ) * q + s) / t))‖ ≤ M * ε := by
    intro q hq
    have hh := hPeriodic d.factors.primeColor Fin.val u hu q (hgap q hq).1 (hgap q hq).2
      (g q) (hg q hq) (hperiod q hq)
      (fun j => kernel (doubleWidth X) ((j : ℝ) - ((r : ℝ) * q + s) / t)) M (fun j => hK _)
    have he : 16 * M / lambda X ^ 4 ≤ M * ε := by
      dsimp [ε]
      calc
        _ = M * (16 / lambda X ^ 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (one_div_nonneg.mpr hup.le)) hM
    apply le_trans ?_ he
    simpa only [middleRealKernelMean, middleRealDefect, PartiallyActiveData.middleDifference,
      PartiallyActiveData.poissonMean, PartiallyActiveData.middleMean, Int.cast_natCast] using hh
  have hpoint := originalRationalKernelFiniteError d hr s hup hS₀ hA hL S g
    (fun q hq => (hgap q hq).2) hg hK hshift hProfil hModel
  have hcardR : (S.card : ℝ) ≤ H X := by exact_mod_cast hcard
  have hRate : (S.card : ℝ) * ε ≤ modelSumsRate X :=
    (mul_le_mul_of_nonneg_right hcardR hε).trans (model_sums_rate_u_le hsp hu.1)
  have hBadProd : (S.card : ℝ) * LambertDigits.Additive.Model.globalOmegaException X u ≤
      (H X : ℝ) * tauGlobalBeta X :=
    (mul_le_mul_of_nonneg_right hcardR
      (LambertDigits.Additive.Model.global_omega_exception_nonneg X hup.le)).trans
      (mul_le_mul_of_nonneg_left (hBad u hu.1) (Nat.cast_nonneg _))
  have hAL : A * (3 * (t : ℝ) * doubleWidth X) =
      (3 * (t : ℝ) * CR * (d.remainderConstant : ℝ)) * ((w X : ℝ) / doubleWidth X) := by
    dsimp only [A]
    field_simp <;> ring
  calc
    _ ≤ A * (3 * (t : ℝ) * doubleWidth X + S.card * ε) +
        2 * M * S.card * LambertDigits.Additive.Model.globalOmegaException X u + S.card * (M * ε) := hpoint
    _ = (3 * (t : ℝ) * CR * (d.remainderConstant : ℝ)) * ((w X : ℝ) / doubleWidth X) +
        A * (S.card * ε) + M * (S.card * ε) +
          (2 * CK) * (S.card * LambertDigits.Additive.Model.globalOmegaException X u / doubleWidth X) := by
      rw [mul_add, hAL]
      dsimp only [M]
      ring
    _ ≤ (3 * (t : ℝ) * CR * (d.remainderConstant : ℝ)) * ((w X : ℝ) / doubleWidth X) +
        A * modelSumsRate X + M * modelSumsRate X +
          (2 * CK) * ((H X : ℝ) * tauGlobalBeta X / doubleWidth X) := by
      exact add_le_add
        (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hRate hA))
          (mul_le_mul_of_nonneg_left hRate hM))
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hBadProd hLp.le)
          (by positivity))
    _ = rationalLowModelError t d.remainderConstant CK CR X := by
      unfold rationalLowModelError
      dsimp only [A, M]
      ring

/-- Uniform original rational
kernel transfer with two independent periodic source labels permitted.
-/
theorem originalRationalKernelUniform {Q : ℕ} (hQ : 0 < Q) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ r : ℕ, 0 < r → ∀ s : ℤ, ∀ u ∈ Set.Icc (sqrt X) X,
      ∀ S : Finset ℕ, S.card ≤ H X →
        (∀ q ∈ S, 1 ≤ q ∧ q ≤ H X) →
        ∀ g : ℕ → ℕ → ℂ, (∀ q ∈ S, ∀ n, ‖g q n‖ ≤ 1) →
        (∀ q ∈ S, Function.Periodic (g q) Q) →
          ‖originalRationalKernelSum d r s X u S g -
            rationalModelKernelSum d r s X u S g‖ ≤ ε := by
  obtain ⟨CK, CR, _, _, hbound⟩ := originalRationalKernelUniformMajorant d
  filter_upwards [hbound Q hQ,
    (rationalLowModelErrorTendsto t d.remainderConstant CK CR).eventually
      (ge_mem_nhds hε)] with X hX hεX
  intro r hr s u hu S hS hgap g hg hperiod
  exact (hX r hr s u hu S hS hgap g hg hperiod).trans hεX

/-- Complete fixed-period
low-frequency comparison for two arbitrary, possibly different source
residue classes and the genuine rational collision slope r/t.
-/
theorem mixedSourceOriginalKernelUniform {Q : ℕ} (hQ : 0 < Q)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ r : ℕ, 0 < r → ∀ s : ℤ,
      ∀ u ∈ Set.Icc (sqrt X) X, ∀ S : Finset ℕ, S.card ≤ H X →
        (∀ b ∈ S, 1 ≤ b ∧ b ≤ H X) → ∀ ξ ζ : ℕ,
          ‖originalRationalKernelSum d r s X u S
              (fun b => mixedSourceWeight Q b ξ ζ) -
            rationalModelKernelSum d r s X u S
              (fun b => mixedSourceWeight Q b ξ ζ)‖ ≤ ε := by
  filter_upwards [originalRationalKernelUniform d hQ ε hε] with X hX
  intro r hr s u hu S hS hgap ξ ζ
  exact hX r hr s u hu S hS hgap _
    (fun b hb => mixedSourceWeightBound Q b ξ ζ)
    (fun b hb => mixedSourceWeightPeriodic Q b ξ ζ)

end LambertDigits.NumberFields.Binary.Law.Doubled
