import LambertDigits.NumberFields.Binary.Law.ActiveLowTransfer
import LambertDigits.Additive.LowFrequency

/-! # Uniform actual weighted low-frequency comparison

the actual complete colored coupling closes every model input.

The remainder constant absorbs the initial exponent E(1).
The vanishing majorant is then applied.
There is no open Poisson or coupling contract.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData

open LambertDigits.NumberFields.Binary

variable {c t : ℕ} (d : PartiallyActiveData c t)

def remainderConstant : ℕ := d.initialExponent + ⌈d.C⌉₊

theorem remainder_width_le_constant {X : ℝ} (hw : 1 ≤ w X) :
    d.remainderWidth X ≤ (d.remainderConstant : ℝ) * w X := by
  have hC : 0 ≤ d.C := zero_le_one.trans d.one_le_C
  have ht : (1 : ℝ) ≤ t := by exact_mod_cast d.one_le_t
  have hwR : (1 : ℝ) ≤ w X := by exact_mod_cast hw
  calc
    d.remainderWidth X ≤ d.initialExponent + d.C * w X := div_le_self (by positivity) ht
    _ ≤ (d.initialExponent : ℝ) * w X + (⌈d.C⌉₊ : ℝ) * w X :=
      add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) hwR)
        (mul_le_mul_of_nonneg_right (Nat.le_ceil d.C) (Nat.cast_nonneg _))
    _ = _ := by unfold remainderConstant; push_cast; ring

theorem active_kernel_sum_uniform_majorant :
    ∃ CK CR : ℝ, 0 < CK ∧ 0 < CR ∧
      ∀ Q : ℕ, 0 < Q → ∀ᶠ X : ℝ in atTop,
        ∀ u ∈ Set.Icc (sqrt X) X,
        ∀ S : Finset ℕ, S.card ≤ H X → ∀ gap : ℕ → ℕ,
          (∀ q ∈ S, 1 ≤ gap q ∧ gap q ≤ H X) →
          ∀ g : ℕ → ℕ → ℂ,
          (∀ q ∈ S, ∀ n, ‖g q n‖ ≤ 1) →
          (∀ q ∈ S, Function.Periodic (g q) Q) →
            ‖d.activeKernelSum X u S gap g -
              d.modelKernelSum X u S g‖ ≤
                LambertDigits.Additive.Model.lowModelErrorF d.remainderConstant CK CR X := by
  obtain ⟨CK, hCK, hKern⟩ := kernel_uniform_bound
  obtain ⟨CR, hCR, hRest⟩ := kernel_small_shift_bound
  refine ⟨CK, CR, hCK, hCR, ?_⟩
  intro Q hQ
  filter_upwards [Law.colored_test_uniform (ι := Fin (d.factors.maxMultiplier + 1)),
    Law.colored_periodic_test_uniform (ι := Fin (d.factors.maxMultiplier + 1)) hQ,
    L₀_tendsto.eventually_ge_atTop 1,
    LambertDigits.Additive.Model.eventually_Cw_le_L₀ d.remainderConstant,
    LambertDigits.Arithmetic.Model.PaperParameter.w_tendsto.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.P_tendsto.eventually_ge_atTop (d.factors.S₀.sup id),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 2,
    LambertDigits.Additive.Model.global_omega_exception_uniform, lambda_tendsto.eventually_ge_atTop 1]
    with X hTest hPeriodic hL hw hwide hsmall hsqrt hBad hlam
  intro u hu S hcard gap hgap g hg hperiod
  have hLp : 0 < L₀ X := lt_of_lt_of_le zero_lt_one hL
  have hu2 : 2 ≤ u := hsqrt.trans hu.1
  have hup : 0 < u := by linarith
  have hsp : 0 < sqrt X := by linarith
  have hS₀ : ∀ p ∈ d.factors.S₀, p ≤ P X := by
    intro p hp
    exact (Finset.le_sup (f := id) hp).trans hsmall
  let M := CK / L₀ X
  let A := CR * ((d.remainderConstant : ℝ) * w X) / (L₀ X) ^ 2
  let ε := 16 / lambda X ^ 4 + 1 / u
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M := hKern (L₀ X) hLp
  have hshift : ∀ x δ : ℝ, |δ| ≤ d.remainderWidth X →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x := by
    intro x δ hδ
    exact hRest (L₀ X) hLp ((d.remainderConstant : ℝ) * w X) (by positivity)
      hw x δ (hδ.trans (d.remainder_width_le_constant hwide))
  have hProfil : ∀ q ∈ S, ‖d.activeProfileMean X u (L₀ X) (gap q) q -
      d.poissonMean X u
        (fun j => Complex.ofReal (gridProfile (L₀ X) ((j : ℝ) - q)))‖ ≤ ε := by
    intro q hq
    have hh := hTest d.factors.primeColor Fin.val u hu (gap q) (hgap q hq).1 (hgap q hq).2
      (fun j => Complex.ofReal (gridProfile (L₀ X) ((j : ℝ) - q))) 1
      (fun j => norm_profile_le_one hLp _)
    simpa only [activeProfileMean, activeMeanDefect, middleDifference, poissonMean, middleMean, Int.cast_natCast,
      mul_one, ε] using hh
  have hModel : ∀ q ∈ S, ‖d.activeMeanKernelMean X u (gap q) q (g q) -
      sourcesMean u (g q) * d.poissonMean X u
        (fun j => kernel (L₀ X) ((j : ℝ) - q))‖ ≤ M * ε := by
    intro q hq
    have hh := hPeriodic d.factors.primeColor Fin.val u hu (gap q) (hgap q hq).1 (hgap q hq).2
      (g q) (hg q hq) (hperiod q hq)
      (fun j => kernel (L₀ X) ((j : ℝ) - q)) M (fun j => hK _)
    have he : 16 * M / lambda X ^ 4 ≤ M * ε := by
      dsimp [ε]
      calc
        _ = M * (16 / lambda X ^ 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (one_div_nonneg.mpr hup.le)) hM
    apply le_trans ?_ he
    simpa only [activeMeanKernelMean, activeMeanDefect, middleDifference, poissonMean, middleMean,
      Int.cast_natCast] using hh
  have hpoint := d.active_kernel_sum_finite_error hup hS₀ hA hL S gap g
    (fun q hq => (hgap q hq).2) hg hK hshift hProfil hModel
  have hcardR : (S.card : ℝ) ≤ H X := by exact_mod_cast hcard
  have hRate : (S.card : ℝ) * ε ≤ modelSumsRate X :=
    (mul_le_mul_of_nonneg_right hcardR hε).trans (model_sums_rate_u_le hsp hu.1)
  have hBadProd : (S.card : ℝ) * LambertDigits.Additive.Model.globalOmegaException X u ≤
      (H X : ℝ) * tauGlobalBeta X :=
    (mul_le_mul_of_nonneg_right hcardR
      (LambertDigits.Additive.Model.global_omega_exception_nonneg X hup.le)).trans
      (mul_le_mul_of_nonneg_left (hBad u hu.1) (Nat.cast_nonneg _))
  have hAL : A * (3 * L₀ X) =
      (3 * CR * (d.remainderConstant : ℝ)) * ((w X : ℝ) / L₀ X) := by
    dsimp only [A]
    field_simp
  calc
    _ ≤ A * (3 * L₀ X + S.card * ε) +
        2 * M * S.card * LambertDigits.Additive.Model.globalOmegaException X u + S.card * (M * ε) := hpoint
    _ = (3 * CR * (d.remainderConstant : ℝ)) * ((w X : ℝ) / L₀ X) +
        A * (S.card * ε) + M * (S.card * ε) +
          (2 * CK) * (S.card * LambertDigits.Additive.Model.globalOmegaException X u / L₀ X) := by
      rw [mul_add, hAL]
      dsimp only [M]
      ring
    _ ≤ (3 * CR * (d.remainderConstant : ℝ)) * ((w X : ℝ) / L₀ X) +
        A * modelSumsRate X + M * modelSumsRate X +
          (2 * CK) * ((H X : ℝ) * tauGlobalBeta X / L₀ X) := by
      exact add_le_add
        (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hRate hA))
          (mul_le_mul_of_nonneg_left hRate hM))
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hBadProd hLp.le)
          (by positivity))
    _ = LambertDigits.Additive.Model.lowModelErrorF d.remainderConstant CK CR X := by
      unfold LambertDigits.Additive.Model.lowModelErrorF
      dsimp only [A, M]
      ring

theorem active_kernel_sum_uniform {Q : ℕ} (hQ : 0 < Q) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ∀ S : Finset ℕ, S.card ≤ H X → ∀ gap : ℕ → ℕ,
        (∀ q ∈ S, 1 ≤ gap q ∧ gap q ≤ H X) →
        ∀ g : ℕ → ℕ → ℂ, (∀ q ∈ S, ∀ n, ‖g q n‖ ≤ 1) →
        (∀ q ∈ S, Function.Periodic (g q) Q) →
          ‖d.activeKernelSum X u S gap g -
            d.modelKernelSum X u S g‖ ≤ ε := by
  obtain ⟨CK, CR, _, _, hbound⟩ := d.active_kernel_sum_uniform_majorant
  filter_upwards [hbound Q hQ,
    (LambertDigits.Additive.Model.low_model_error_f_tendsto d.remainderConstant CK CR).eventually
      (ge_mem_nhds hε)] with X hX hεX
  intro u hu S hS gap hgap g hg hperiod
  exact (hX u hu S hS gap hgap g hg hperiod).trans hεX

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData

#print axioms LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.remainder_width_le_constant
#print axioms LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.active_kernel_sum_uniform_majorant
#print axioms LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.active_kernel_sum_uniform
