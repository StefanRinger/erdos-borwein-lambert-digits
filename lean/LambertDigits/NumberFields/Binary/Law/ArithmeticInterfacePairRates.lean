import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfacePairTotals
import LambertDigits.Additive.Model.TamePairRates

/-! # Normalization and vanishing errors of the actual pair transfer -/

noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
variable {c t : ℕ} (d : PartiallyActiveData c t)

def physicalBoundaryMean (C : ℕ) (Y η : ℝ) : ℝ :=
  (∑ a ∈ words Y η,
    d.physicalBoundary C (N Y / a) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)) / M Y η

theorem physicalBoundaryMean_nonneg (C : ℕ) {Y : ℝ} (hY : 0 ≤ Y) (η : ℝ) :
    0 ≤ d.physicalBoundaryMean C Y η := by
  unfold physicalBoundaryMean physicalBoundary N
  positivity

theorem physicalBoundary_le_majorant {C : ℕ} (hC : 0 < C) {Y u : ℝ} (hY : 5 ≤ Y)
    (hlambda : (LambertDigits.Additive.Model.TameParameters.K C : ℝ) + 2 ≤ lambda Y)
    (hYu : Y ≤ u) (huY : u ≤ 2 * Y)
    (hL : (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) + 1 ≤ Y) :
    d.physicalBoundary C u (LambertDigits.Additive.Model.TameParameters.LPrime C Y) ≤
      (d.initialExponent + (C : ℝ)) * collisionBoundaryMajorant Y := by
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hu : 0 ≤ u := by linarith
  have hf : 2 ≤ ⌊2 * u⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ 2 * u)).mpr (by norm_num; linarith)
  have hlog : 1 ≤ Nat.log 2 (⌊2 * u⌋₊ + (LambertDigits.Additive.Model.TameParameters.LPrime C Y + 1)) := by
    apply (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr
    norm_num
    omega
  have hh := collisionBoundary_f_le_majorant C hY hlambda hYu huY hL
  unfold collisionBoundary_f at hh
  have hb : collisionBoundary u (LambertDigits.Additive.Model.TameParameters.LPrime C Y) ≤
      collisionBoundaryMajorant Y := by nlinarith
  exact (d.physicalBoundary_le_old hu hlog).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))

theorem physicalBoundaryMean_tendsto (C : ℕ) (hC : 0 < C) {η : ℝ}
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    Tendsto (fun Y => d.physicalBoundaryMean C Y η) atTop (𝓝 0) := by
  have hlim : Tendsto (fun Y => (d.initialExponent + (C : ℝ)) * collisionBoundaryMajorant Y)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using collisionBoundaryMajorant_tendsto.const_mul
      (d.initialExponent + (C : ℝ))
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
    exact d.physicalBoundaryMean_nonneg C hY η
  · filter_upwards [eventually_ge_atTop (5 : ℝ),
      lambda_tendsto.eventually_ge_atTop ((LambertDigits.Additive.Model.TameParameters.K C : ℝ) + 2),
      lambda_sq_div_Y_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
        with Y hY hlam hratio
    have hY0 : 0 < Y := by linarith
    have hL : (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) + 1 ≤ Y := by
      have hh := (div_le_iff₀ hY0).mp hratio
      linarith [LambertDigits.Additive.Model.TameParameters.LPrime_add_one_le_two_lambda_sq C hlam]
    have hM : (0 : ℝ) < M Y η := by exact_mod_cast M_pos Y hη (by linarith : η ≤ 1)
    unfold physicalBoundaryMean
    apply (div_le_iff₀ hM).mpr
    calc
      _ ≤ ∑ a ∈ words Y η, (d.initialExponent + (C : ℝ)) * collisionBoundaryMajorant Y := by
        apply sum_le_sum
        intro a ha
        have hhalf : a ∈ words Y (1 / 2) := by
          refine mem_filter.mpr ⟨(mem_filter.mp ha).1, ?_⟩
          have hlow := dilations_restricted ha
          have hh := mul_le_mul_of_nonneg_right hηhalf (Nat.cast_nonneg (D Y))
          nlinarith
        have hs := half_dilation_scale_bounds hY0.le hhalf
        exact d.physicalBoundary_le_majorant hC hY hlam hs.1 hs.2 hL
      _ = _ := by simp only [sum_const, nsmul_eq_mul, M]; ring

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem field_Ptwo_transfer_normalized (r C R γ : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (Y η : ℝ) (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    (hI : 0 < LambertDigits.Additive.Model.TameParameters.I C Y η) (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y) (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    (field d r C R γ Y η (goodClass C Y) K).Ptwo / LambertDigits.Additive.Model.TameParameters.I C Y η ≤
      2 * (1 + 4 * Q Y / N Y) * (d.collisionMean r R γ η Y + d.physicalBoundaryMean C Y η) +
        pairCouplingError_f C Y := by
  have hIr : (0 : ℝ) < LambertDigits.Additive.Model.TameParameters.I C Y η := by exact_mod_cast hI
  have hM : M Y η ≠ 0 := by intro h; simp [LambertDigits.Additive.Model.TameParameters.I, h] at hI
  have hL : LambertDigits.Additive.Model.TameParameters.LPrime C Y ≠ 0 := by
    intro h
    have hz : LambertDigits.Additive.Model.TameParameters.I C Y η = 0 := by
      change M Y η * LambertDigits.Additive.Model.TameParameters.LPrime C Y = 0
      rw [h, Nat.mul_zero]
    omega
  have hMr : (M Y η : ℝ) ≠ 0 := by exact_mod_cast hM
  have hLr : (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) ≠ 0 := by exact_mod_cast hL
  apply (div_le_iff₀ hIr).mpr
  refine (field_Ptwo_transfer_finite d r C R γ hr hC Y η K hN hdQ hPU hS).trans_eq ?_
  unfold PartiallyActiveData.collisionMean PartiallyActiveData.physicalBoundaryMean pairCouplingError_f
    LambertDigits.Additive.Model.TameParameters.I
  rw [sum_add_distrib]
  change _ = (2 * (1 + 4 * Q Y / N Y) *
    ((∑ a ∈ words Y η, d.collision r R γ (N Y / a)) / M Y η +
      (∑ a ∈ words Y η, d.physicalBoundary C (N Y / a)
        (LambertDigits.Additive.Model.TameParameters.LPrime C Y)) / M Y η) + _) * _
  push_cast
  field_simp
  <;> ring

def pairFactor (C : ℕ) (η Y : ℝ) : ℝ :=
  2 * ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) / LambertDigits.Additive.Model.TameParameters.J C Y η) *
    (1 + 4 * Q Y / N Y)

def pairError (C : ℕ) (η Y : ℝ) : ℝ :=
  ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) / LambertDigits.Additive.Model.TameParameters.J C Y η) *
    (2 * (1 + 4 * Q Y / N Y) * d.physicalBoundaryMean C Y η + pairCouplingError_f C Y)

theorem pairFactor_tendsto (C : ℕ) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    Tendsto (pairFactor C η) atTop (𝓝 2) := by
  unfold pairFactor
  have hQ : Tendsto (fun Y => 1 + 4 * (Q Y : ℝ) / N Y) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero, mul_div_assoc] using (Q_div_N_tendsto.const_mul 4).const_add 1
  simpa only [mul_one] using
    ((LambertDigits.Additive.Model.TameParameters.I_div_J_tendsto C hη (by linarith : η ≤ 1)).const_mul 2).mul hQ

theorem pairError_tendsto (C : ℕ) (hC : 0 < C) {η : ℝ}
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    Tendsto (pairError d C η) atTop (𝓝 0) := by
  unfold pairError
  have hQ : Tendsto (fun Y => 1 + 4 * (Q Y : ℝ) / N Y) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero, mul_div_assoc] using (Q_div_N_tendsto.const_mul 4).const_add 1
  have hh := (LambertDigits.Additive.Model.TameParameters.I_div_J_tendsto C hη (by linarith : η ≤ 1)).mul
    (((hQ.const_mul 2).mul (d.physicalBoundaryMean_tendsto C hC hη hηhalf)).add
      (pairCouplingError_f_tendsto C))
  simpa only [mul_zero, zero_add] using hh

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
