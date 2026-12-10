import LambertDigits.Normality.Divergence.Exponential.BlockScales
import LambertDigits.Normality.Divergence.Exponential.MembershipScales
import LambertDigits.Normality.Divergence.Exponential.CellWindows
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ReserveParameter
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ConcreteAtomSelection

/-!
# Numerical losses of the actual global coverage estimate

All definitions use the literal Euler product, cell height, rounded bottom
count, membership loss and atom factor. No coverage assertion is assumed.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology

namespace LambertDigits.Normality.Divergence.Exponential.ActiveParameters

variable {a : ℕ} (d : MStarDataDiv a)

def coverageModelLoss (angle : ℝ) (Y : ℕ) : ℝ :=
  14 * angle / (varrho d Y * (cellH d Y : ℝ)) +
    Real.exp (-(centralPoissonConstant / (4 * angle)) * (varrho d Y * (L0 d Y : ℝ))) +
      16 * angle / (varrho d Y * (cellH d Y : ℝ) * centralPoissonConstant)

def coverageMaskLoss (angle κ A : ℝ) (Y : ℕ) : ℝ :=
  memberOutBound d A Y * varrho d Y * (blockStep d κ Y : ℝ) +
    memberOutBound d A Y / paperReserveConstant angle

def coverageCountLower (angle κ A : ℝ) (Y : ℕ) : ℝ :=
  ((fullBottomCount d angle κ Y : ℝ) * (blockStep d κ Y : ℝ) / (ell d Y : ℝ)) *
      (1 - coverageModelLoss d angle Y) - coverageMaskLoss d angle κ A Y

def coverageScoreLower (B : ℕ) (κ A : ℝ) (Y : ℕ) : ℝ :=
  coverageCountLower d (logRatio a B) κ A Y *
    Real.log (1 / atomTheta d κ
      (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))) Y) /
        ((blockStep d κ Y : ℝ) * Real.log B)

/-- Paper: lem:coverage (Lemma F.18), the actual coverage-rate limit at the divergent active scale.
-/
theorem coverageModelLoss_nonneg {angle : ℝ} (hangle : 0 ≤ angle) (Y : ℕ) :
    0 ≤ coverageModelLoss d angle Y := by
  have hr := (varrho_pos d Y).le
  have hc := centralPoissonConstant_pos.le
  unfold coverageModelLoss
  positivity

/-- Paper: lem:coverage (Lemma F.18), the actual coverage-rate limit at the divergent active scale.
-/
theorem coverageModelLoss_tendsto_zero {angle : ℝ} (hangle : 0 < angle) :
    Tendsto (coverageModelLoss d angle) atTop (𝓝 0) := by
  have hfirst := (inverse_reserve_scale_tendsto_zero d).const_mul (14 * angle)
  have hlast := (inverse_reserve_scale_tendsto_zero d).const_mul
    (16 * angle / centralPoissonConstant)
  have hexp := no_hit_scale_tendsto_zero d
    (div_pos centralPoissonConstant_pos (by positivity : (0 : ℝ) < 4 * angle))
  have h := (hfirst.add hexp).add hlast
  simp only [mul_zero, zero_add, add_zero] at h
  apply h.congr'
  filter_upwards with Y
  unfold coverageModelLoss
  ring

/-- Paper: lem:coverage (Lemma F.18), the actual coverage-rate limit at the divergent active scale.
-/
theorem coverageMaskLoss_nonneg_eventually {angle κ A : ℝ}
    (hangle : 0 < angle) (hA : 0 ≤ A) :
    ∀ᶠ Y in atTop, 0 ≤ coverageMaskLoss d angle κ A Y := by
  filter_upwards [memberOutBound_nonneg_eventually d hA] with Y hp
  have hr := (varrho_pos d Y).le
  have hc := (paperReserveConstant_pos hangle).le
  unfold coverageMaskLoss
  positivity

/-- Paper: lem:coverage (Lemma F.18), the actual coverage-rate limit at the divergent active scale.
-/
theorem coverageMaskLoss_tendsto_zero {angle κ A : ℝ}
    (hangle : 0 < angle) (hκ : 0 < κ) (hA : 0 ≤ A) :
    Tendsto (coverageMaskLoss d angle κ A) atTop (𝓝 0) := by
  have hfirst := memberOutBound_varrho_blockStep_tendsto_zero d hκ hA
  have hsecond := (memberOutBound_tendsto_zero d hA).div_const (paperReserveConstant angle)
  unfold coverageMaskLoss
  simpa only [zero_div, add_zero] using hfirst.add hsecond

/-- Paper: lem:coverage (Lemma F.18), the actual coverage-rate limit at the divergent active scale.
-/
theorem coverageCountLower_tendsto {angle κ A : ℝ}
    (hangle : 0 < angle) (hκ : 0 < κ) (hA : 0 ≤ A) :
    Tendsto (coverageCountLower d angle κ A) atTop (𝓝 angle) := by
  have hcount := fullBottomCount_normalized_tendsto d hangle.le hκ
  have hmodel := (coverageModelLoss_tendsto_zero d hangle).const_sub 1
  have hmask := coverageMaskLoss_tendsto_zero d hangle hκ hA
  unfold coverageCountLower
  simpa only [sub_zero, mul_one] using (hcount.mul hmodel).sub hmask

/-- Paper: lem:coverage (Lemma F.18), the actual coverage-rate limit at the divergent active scale.
-/
theorem coverageScoreLower_tendsto_one {B : ℕ} (hB : 2 ≤ B)
    {κ A : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) :
    Tendsto (coverageScoreLower d B κ A) atTop (𝓝 1) := by
  have hangle := logRatio_pos d.two_le_a hB
  have hc := paperReserveConstant_pos hangle
  have hC := paperAtomConstant_pos (κ := κ) hangle hc
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hloga := Real.log_pos ha
  have hlogB := Real.log_pos hBr
  have hgain := (gain_ratio_tendsto_one d hκ hC).mul_const (Real.log a / Real.log B)
  have h := (coverageCountLower_tendsto d hangle hκ hA).mul hgain
  have hlimit : logRatio a B * (1 * (Real.log a / Real.log B)) = 1 := by
    unfold logRatio
    field_simp [hloga.ne', hlogB.ne']
  rw [hlimit] at h
  apply h.congr'
  filter_upwards [(L0_tendsto d).eventually_gt_atTop 0] with Y hL
  have hstep : (0 : ℝ) < blockStep d κ Y := by
    apply Nat.cast_pos.mpr
    unfold blockStep
    omega
  change coverageCountLower d (logRatio a B) κ A Y *
    ((Real.log (1 / atomTheta d κ
        (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))) Y) /
          ((blockStep d κ Y : ℝ) * Real.log a)) * (Real.log a / Real.log B)) = _
  unfold coverageScoreLower
  field_simp [hstep.ne', hloga.ne', hlogB.ne']

/-- Paper: lem:coverage (Lemma F.18), the actual coverage-rate limit at the divergent active scale.
-/
theorem coverageModelLoss_lt_one_eventually {angle : ℝ} (hangle : 0 < angle) :
    ∀ᶠ Y in atTop, coverageModelLoss d angle Y < 1 :=
  (coverageModelLoss_tendsto_zero d hangle).eventually_lt_const (by norm_num)

/-- Paper: lem:coverage (Lemma F.18), the actual coverage-rate limit at the divergent active scale.
-/
theorem coverageCountLower_pos_eventually {angle κ A : ℝ}
    (hangle : 0 < angle) (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∀ᶠ Y in atTop, 0 < coverageCountLower d angle κ A Y :=
  (coverageCountLower_tendsto d hangle hκ hA).eventually (eventually_gt_nhds hangle)

/-- Paper: lem:coverage (Lemma F.18), the actual coverage-rate limit at the divergent active scale.
-/
theorem coverageScoreLower_pos_eventually {B : ℕ} (hB : 2 ≤ B)
    {κ A : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∀ᶠ Y in atTop, 0 < coverageScoreLower d B κ A Y :=
  (coverageScoreLower_tendsto_one d hB hκ hA).eventually (eventually_gt_nhds (by norm_num))

end LambertDigits.Normality.Divergence.Exponential.ActiveParameters

#check LambertDigits.Normality.Divergence.Exponential.ActiveParameters.coverageModelLoss_nonneg
#print axioms LambertDigits.Normality.Divergence.Exponential.ActiveParameters.coverageModelLoss_nonneg
#check LambertDigits.Normality.Divergence.Exponential.ActiveParameters.coverageModelLoss_tendsto_zero
#print axioms LambertDigits.Normality.Divergence.Exponential.ActiveParameters.coverageModelLoss_tendsto_zero
#check LambertDigits.Normality.Divergence.Exponential.ActiveParameters.coverageMaskLoss_nonneg_eventually
#print axioms LambertDigits.Normality.Divergence.Exponential.ActiveParameters.coverageMaskLoss_nonneg_eventually
#check LambertDigits.Normality.Divergence.Exponential.ActiveParameters.coverageMaskLoss_tendsto_zero
#print axioms LambertDigits.Normality.Divergence.Exponential.ActiveParameters.coverageMaskLoss_tendsto_zero
#check LambertDigits.Normality.Divergence.Exponential.ActiveParameters.coverageCountLower_tendsto
#print axioms LambertDigits.Normality.Divergence.Exponential.ActiveParameters.coverageCountLower_tendsto
#check LambertDigits.Normality.Divergence.Exponential.ActiveParameters.coverageScoreLower_tendsto_one
#print axioms LambertDigits.Normality.Divergence.Exponential.ActiveParameters.coverageScoreLower_tendsto_one
#check LambertDigits.Normality.Divergence.Exponential.ActiveParameters.coverageModelLoss_lt_one_eventually
#print axioms LambertDigits.Normality.Divergence.Exponential.ActiveParameters.coverageModelLoss_lt_one_eventually
#check LambertDigits.Normality.Divergence.Exponential.ActiveParameters.coverageCountLower_pos_eventually
#print axioms LambertDigits.Normality.Divergence.Exponential.ActiveParameters.coverageCountLower_pos_eventually
#check LambertDigits.Normality.Divergence.Exponential.ActiveParameters.coverageScoreLower_pos_eventually
#print axioms LambertDigits.Normality.Divergence.Exponential.ActiveParameters.coverageScoreLower_pos_eventually
