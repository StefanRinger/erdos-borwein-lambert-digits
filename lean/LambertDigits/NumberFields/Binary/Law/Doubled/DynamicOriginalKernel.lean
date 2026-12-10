import LambertDigits.NumberFields.Binary.Law.Doubled.Rates
import LambertDigits.NumberFields.Binary.Law.Doubled.OriginalKernelUniform
import LambertDigits.NumberFields.Binary.Law.DynamicSourceCoupling

/-!
# Doubled width: Summed original rational kernels with a varying source period

The original rational slope and source exponent are retained. The asymptotic threshold precedes
Q. The original source exponent, rational slope, and all mixed source
weights are retained. The model still has the actual active mean.
-/

noncomputable section
open LambertDigits.NumberFields.Binary.Law.WeightedPoisson
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Binary.Law.Doubled
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Original low-frequency
majorant with an admissible source period chosen after the threshold.
-/
theorem dynamicOriginalKernelMajorant :
    ∃ CK CR : ℝ, 0 < CK ∧ 0 < CR ∧
      ∀ᶠ X : ℝ in atTop,
        ∀ r : ℕ, 0 < r → ∀ s : ℤ, ∀ u ∈ Set.Icc (sqrt X) X,
        ∀ Q : ℕ, 0 < Q → 2 * (Q : ℝ) ≤ u →
          (Q : ℝ) ≤ u ^ (1 / 8 : ℝ) →
          (∀ p ∈ twoShiftPrimeWindow X u, p.Coprime Q) →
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
  filter_upwards [colored_test_uniform (ι := Fin (d.factors.maxMultiplier + 1)),
    dynamicColoredPeriodicTest (ι := Fin (d.factors.maxMultiplier + 1)),
    doubleWidth_tendsto.eventually_ge_atTop 1,
    eventually_Cw_le_doubleWidth d.remainderConstant,
    LambertDigits.Arithmetic.Model.PaperParameter.w_tendsto.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.P_tendsto.eventually_ge_atTop (d.factors.S₀.sup id),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 2,
    LambertDigits.Additive.Model.global_omega_exception_uniform, lambda_tendsto.eventually_ge_atTop 1]
    with X hTest hPeriodic hL hw hwide hsmall hsqrt hBad hlam
  intro r hr s u hu Q hQ hQu hQpow hcoprime S hcard hgap g hg hperiod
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
      Q hQ hQu hQpow hcoprime (g q) (hg q hq) (hperiod q hq)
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

/-- Common proof of
prop:res-collision-upper (Proposition 3.4). The summed original kernel
converges uniformly for every admissible dynamic period.
-/
theorem dynamicOriginalKernelUniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      ∀ r : ℕ, 0 < r → ∀ s : ℤ, ∀ u ∈ Set.Icc (sqrt X) X,
      ∀ Q : ℕ, 0 < Q → 2 * (Q : ℝ) ≤ u →
        (Q : ℝ) ≤ u ^ (1 / 8 : ℝ) →
        (∀ p ∈ twoShiftPrimeWindow X u, p.Coprime Q) →
      ∀ S : Finset ℕ, S.card ≤ H X →
        (∀ b ∈ S, 1 ≤ b ∧ b ≤ H X) →
      ∀ g : ℕ → ℕ → ℂ, (∀ b ∈ S, ∀ n, ‖g b n‖ ≤ 1) →
        (∀ b ∈ S, Function.Periodic (g b) Q) →
          ‖originalRationalKernelSum d r s X u S g -
            rationalModelKernelSum d r s X u S g‖ ≤ ε := by
  obtain ⟨CK, CR, _, _, hbound⟩ := dynamicOriginalKernelMajorant d
  filter_upwards [hbound,
    (rationalLowModelErrorTendsto t d.remainderConstant CK CR).eventually
      (ge_mem_nhds hε)] with X hX hεX
  intro r hr s u hu Q hQ hQu hQpow hcoprime S hS hgap g hg hperiod
  exact (hX r hr s u hu Q hQ hQu hQpow hcoprime S hS hgap g hg hperiod).trans hεX

end LambertDigits.NumberFields.Binary.Law.Doubled
