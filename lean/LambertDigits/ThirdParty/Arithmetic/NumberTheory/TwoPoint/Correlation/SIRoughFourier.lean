/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.QualitativeRoughFourier
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PrimeReciprocalTheorem
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The scale used by the weighted Fourier input

A small power absorbs the logarithm.
-/

namespace LambertDigits.Correlation.Construction

open Finset Filter MeasureTheory
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

theorem si_weighted_rough_fourier :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ ∀ᶠ L : ℝ in atTop,
      ∀ D h : ℕ, Real.exp (L ^ (199 / 200 : ℝ)) / 2 ≤ (D : ℝ) → 0 < h →
      ∀ (Z : Finset ℕ) (c : ℕ → ℂ),
      (∀ z ∈ Z, D ≤ z ∧ z < D + D ∧
        HasNoPrimeFactorBelow (Real.exp (L ^ (99 / 100 : ℝ))) z) →
      (∀ z ∈ Z, ‖c z‖ ≤ 1) →
      (∀ θ, ‖weightedRoughFourier Z c h θ‖ ≤ U * L ^ (-49 / 50 : ℝ)) ∧
      (∫ θ, ‖weightedRoughFourier Z c h θ‖ ^ 4 ∂AddCircle.haarAddCircle) ≤
        V / (D : ℝ) * L ^ (-98 / 25 : ℝ) := by
  obtain ⟨U, V, hU, hV, hbase⟩ := primeReciprocalInput.qualitative_rough_fourier
  refine ⟨U, V, hU, hV, ?_⟩
  have hscaled := (tendsto_rpow_atTop
    (show (0 : ℝ) < 100 / 101 by norm_num)).eventually hbase
  have hlog := (isLittleO_log_rpow_atTop
    (show (0 : ℝ) < 1 / 100 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hscaled, hlog, eventually_ge_atTop (1 : ℝ)]
    with L hb hlog hL
  have hLp : 0 < L := zero_lt_one.trans_le hL
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hLp _), one_mul] at hlog
  let B : ℝ := L ^ (100 / 101 : ℝ)
  have hB : 1 ≤ B := Real.one_le_rpow hL (by norm_num)
  have hBpow : B ^ (9999 / 10000 : ℝ) = L ^ (99 / 100 : ℝ) := by
    dsimp only [B]
    rw [← Real.rpow_mul hLp.le]
    norm_num
  have hlogB : Real.log B ≤ L ^ (1 / 100 : ℝ) := by
    dsimp only [B]
    rw [Real.log_rpow hLp]
    linarith [Real.log_nonneg hL]
  have hq : Real.log B / B ^ (9999 / 10000 : ℝ) ≤ L ^ (-49 / 50 : ℝ) := by
    rw [hBpow]
    calc
      _ ≤ L ^ (1 / 100 : ℝ) / L ^ (99 / 100 : ℝ) :=
        div_le_div_of_nonneg_right hlogB (Real.rpow_nonneg hLp.le _)
      _ = _ := by
        rw [← Real.rpow_sub hLp]
        norm_num
  have hq0 : 0 ≤ Real.log B / B ^ (9999 / 10000 : ℝ) :=
    div_nonneg (Real.log_nonneg hB) (Real.rpow_nonneg (by linarith) _)
  have hqfour : (Real.log B / B ^ (9999 / 10000 : ℝ)) ^ (4 : ℕ) ≤
      L ^ (-98 / 25 : ℝ) := by
    have hh := pow_le_pow_left₀ hq0 hq 4
    have he : (L ^ (-49 / 50 : ℝ)) ^ (4 : ℕ) = L ^ (-98 / 25 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le]
      norm_num
    exact hh.trans_eq he
  intro D h hD hh Z c hZ hc
  have hD' : (1 / 2 : ℝ) * Real.exp (B ^ (9999 / 10000 : ℝ)) ≤ (D : ℝ) := by
    calc
      _ = Real.exp (L ^ (99 / 100 : ℝ)) / 2 := by rw [hBpow]; ring
      _ ≤ Real.exp (L ^ (199 / 200 : ℝ)) / 2 :=
        div_le_div_of_nonneg_right
          (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)))
          (by norm_num)
      _ ≤ _ := hD
  have hZ' : ∀ z ∈ Z, D ≤ z ∧ z < D + D ∧
      HasNoPrimeFactorBelow (Real.exp (B ^ (9999 / 10000 : ℝ))) z := by
    simpa only [hBpow] using hZ
  have hb' := hb D h hD' hh Z c hZ' hc
  refine ⟨fun θ => (hb'.1 θ).trans (mul_le_mul_of_nonneg_left hq hU.le), ?_⟩
  exact hb'.2.trans (mul_le_mul_of_nonneg_left hqfour (by positivity))

end LambertDigits.Correlation.Construction
