import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.GlobalCoverage

/-! # Actual real entropy gain of the selected charts

The entire coverage calculation comes from. Here only the normalization
is translated from its integer target base to the actual real β, and then
from natural to binary logarithms.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

namespace LambertDigits.Pisot.Transfer

variable {a : ℕ} (d : MStarData a)

def realCoverageScoreLower (β angle κ A : ℝ) (Y : ℕ) : ℝ :=
  ExponentialParameters.coverageCountLower d angle κ A Y *
    Real.log (1 / ExponentialParameters.atomTheta d κ
      (paperAtomConstant angle κ (paperReserveConstant angle)) Y) /
      ((ExponentialParameters.blockStep d κ Y : ℝ) * Real.log β)

theorem realCoverageScoreLower_tendsto {β angle κ A : ℝ}
    (hβ : 1 < β) (hangle : 0 < angle) (hlog : Real.log a * angle = Real.log β)
    (hκ : 0 < κ) (hA : 0 ≤ A) :
    Tendsto (realCoverageScoreLower d β angle κ A) atTop (𝓝 1) := by
  have hc := paperReserveConstant_pos hangle
  have hC := paperAtomConstant_pos (κ := κ) hangle hc
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have hloga := Real.log_pos ha
  have hlogβ := Real.log_pos hβ
  have hgain := (ExponentialParameters.gain_ratio_tendsto_one d hκ hC).mul_const
    (Real.log a / Real.log β)
  have h := (ExponentialParameters.coverageCountLower_tendsto d hangle hκ hA).mul hgain
  have hlimit : angle * (1 * (Real.log a / Real.log β)) = 1 := by
    field_simp [hlogβ.ne']
    nlinarith [hlog]
  rw [hlimit] at h
  apply h.congr'
  filter_upwards [ExponentialParameters.L0_tendsto.eventually_gt_atTop 0] with Y hL
  have hstep : (0 : ℝ) < ExponentialParameters.blockStep d κ Y := by
    apply Nat.cast_pos.mpr
    unfold ExponentialParameters.blockStep
    omega
  change ExponentialParameters.coverageCountLower d angle κ A Y *
    ((Real.log (1 / ExponentialParameters.atomTheta d κ
      (paperAtomConstant angle κ (paperReserveConstant angle)) Y) /
        ((ExponentialParameters.blockStep d κ Y : ℝ) * Real.log a)) *
          (Real.log a / Real.log β)) = _
  unfold realCoverageScoreLower
  field_simp [hstep.ne', hloga.ne', hlogβ.ne']

/-- The identical atom factor in the binary units required by the entropy frame. -/
theorem exp_neg_score_eq_two_rpow (score : ℝ) :
    Real.exp (-score) = (2 : ℝ) ^ (-(score / Real.log 2)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] <;> ring

/-- Count coverage gives exactly the binary normalized score. -/
theorem real_score_lower_of_count {β theta M ell step count F : ℝ}
    (hβ : 1 < β) (hθ : 0 < theta ∧ theta ≤ 1)
    (hM : 0 < M) (hL : 0 < ell) (hstep : 0 < step)
    (hcount : F ≤ count * step / (M * ell)) :
    F * Real.log (1 / theta) / (step * Real.log β) ≤
      (count * Real.log (1 / theta) / Real.log 2) / (M * ell * Real.logb 2 β) := by
  have hlogβ := Real.log_pos hβ
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlogθ : 0 ≤ Real.log (1 / theta) :=
    Real.log_nonneg ((le_div_iff₀ hθ.1).mpr (by linarith [hθ.2]))
  have hG : 0 ≤ Real.log (1 / theta) / (step * Real.log β) := by positivity
  have hh := mul_le_mul_of_nonneg_right hcount hG
  calc
    F * Real.log (1 / theta) / (step * Real.log β) =
        F * (Real.log (1 / theta) / (step * Real.log β)) := by ring
    _ ≤ (count * step / (M * ell)) *
        (Real.log (1 / theta) / (step * Real.log β)) := hh
    _ = (count * Real.log (1 / theta) / Real.log 2) /
        (M * ell * Real.logb 2 β) := by
      unfold Real.logb
      field_simp [hstep.ne', hM.ne', hL.ne', hlogβ.ne', hlog2.ne'] <;> ring

variable (C : ExponentialData d)

def actualCubeMeanGain (Y : ℕ) (angle : ℝ) (vbar : ℤ) (L0 k : ℕ) (τ : ℝ) : ℝ :=
  C.actualMeanPivotCount Y angle vbar L0 k τ * Real.log (1 / C.theta Y) / Real.log 2

/-- At the actual coupling, coverage normalized by the genuine real β
has limiting lower bound one. Only literal parameter/coefficient identities
are arguments; the coverage theorem itself is reused unchanged.
-/
theorem actualCubeMeanGain_lower_of_paperParameters {eta β angle κ : ℝ}
    (hparam : C.PaperParameter eta 2) (heta : 0 < eta)
    (hβ : 1 < β) (hangle : 0 < angle) (hlog : Real.log a * angle = Real.log β)
    (hκ : 0 < κ) (hcoeff : C.coefficientsIdentity)
    (hθ : ∀ Y, C.theta Y = ExponentialParameters.atomTheta d κ
      (paperAtomConstant angle κ (paperReserveConstant angle)) Y) :
    ∃ A : ℝ, 0 ≤ A ∧
      Tendsto (realCoverageScoreLower d β angle κ A) atTop (𝓝 1) ∧
      ∀ᶠ Y in atTop, realCoverageScoreLower d β angle κ A Y ≤
        actualCubeMeanGain d C Y angle (ExponentialParameters.vbar d Y)
          (ExponentialParameters.L0 Y) (ExponentialParameters.atomK d κ Y)
          (ExponentialParameters.reserveThreshold d angle Y) /
            ((Fintype.card (C.Dilation Y) : ℝ) * (C.L Y : ℝ) * Real.logb 2 β) := by
  obtain ⟨A, hA, hcount⟩ := C.actualMeanPivotCount_lower_of_paperParameters
    hparam heta (by decide : 2 ≤ 2) hangle hκ hcoeff
  refine ⟨A, hA, realCoverageScoreLower_tendsto d hβ hangle hlog hκ hA, ?_⟩
  have hconstant := paperAtomConstant_pos (κ := κ) hangle (paperReserveConstant_pos hangle)
  filter_upwards [hcount, ExponentialParameters.atomTheta_between_zero_one_eventually d hκ hconstant,
    ExponentialParameters.L0_tendsto.eventually_gt_atTop 0,
    ExponentialParameters.ell_tendsto.eventually_gt_atTop 0] with Y hc ht hL0 hL
  have hM : 0 < Fintype.card (C.Dilation Y) := by
    rw [Fintype.card_coe, Nat.card_Ioc, hparam.D_eq]
    have hD := ExponentialParameters.D_pos Y
    omega
  have hstep : (0 : ℝ) < ExponentialParameters.blockStep d κ Y := by
    apply Nat.cast_pos.mpr
    unfold ExponentialParameters.blockStep
    omega
  have hh := real_score_lower_of_count hβ ⟨ht.1, ht.2.le⟩
    (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hL) hstep hc
  simpa only [actualCubeMeanGain, realCoverageScoreLower, hθ, hparam.L_eq] using hh

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.realCoverageScoreLower_tendsto
#print axioms LambertDigits.Pisot.Transfer.exp_neg_score_eq_two_rpow
#print axioms LambertDigits.Pisot.Transfer.actualCubeMeanGain_lower_of_paperParameters
