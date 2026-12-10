/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfCorrelationTranslation
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ScaleGeometry

/-! Literal polynomial auxiliary scale and rounded half-density shifts. -/
namespace LambertDigits.Correlation.Construction
open LambertDigits.Correlation.Interface Filter
open scoped Topology
noncomputable section

/-- Paper: prop:half-import (Proposition E.16(i)), the polynomial auxiliary scale. -/
def halfPolynomialScale (K X : ℝ) : ℝ := (lam X) ^ K

/-- Paper: prop:half-import (Proposition E.16(i)), the exact rounded shift radius. -/
def halfShiftRadius (X : ℝ) : ℝ := (⌈2 * (lam X) ^ (2 : ℕ)⌉₊ : ℝ)

/-- Paper: prop:half-import (Proposition E.16(i)), positivity of the literal radius. -/
theorem halfShiftRadius_nonneg (X : ℝ) : 0 ≤ halfShiftRadius X := Nat.cast_nonneg _

/-- Paper: prop:half-import (Proposition E.16(i)), the rounded radius has quadratic size. -/
theorem halfShiftRadius_eventually_le :
    ∀ᶠ X : ℝ in atTop, halfShiftRadius X ≤ 3 * (lam X) ^ (2 : ℕ) := by
  filter_upwards [tendsto_lam.eventually_ge_atTop 1] with X hlam
  have hh := Nat.ceil_lt_add_one (show 0 ≤ 2 * (lam X) ^ (2 : ℕ) by positivity)
  change halfShiftRadius X < 2 * (lam X) ^ (2 : ℕ) + 1 at hh
  nlinarith

/-- Paper: prop:half-import (Proposition E.16(i)), any fixed logarithmic
    power is eventually below the admissible square-root endpoint. -/
theorem halfLambdaPower_le_sqrt (k : ℝ) (hk : 1 ≤ k) :
    ∀ᶠ X : ℝ in atTop, (lam X) ^ k ≤ Real.sqrt X := by
  filter_upwards [lam_power_lt_siScale (b := 1) (by norm_num) hk,
    as_eventually_exp_sqrt_lam_le_sqrt 1 1 (by norm_num)] with X hpoly hroot
  exact hpoly.le.trans (by simpa only [siScale, lam, one_mul] using hroot)

/-- Paper: prop:half-import (Proposition E.16(i)), the actual rounded
    boundary loss is o(lambda^(-2)). -/
theorem halfShiftRadius_weighted_tendsto_zero :
    Tendsto (fun X : ℝ => (lam X) ^ (2 : ℕ) * halfShiftRadius X / Real.sqrt X)
      atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (tendsto_lam.const_div_atTop 3)
  · exact Eventually.of_forall (fun X => by
      exact div_nonneg (mul_nonneg (sq_nonneg _) (halfShiftRadius_nonneg X)) (Real.sqrt_nonneg X))
  · filter_upwards [halfShiftRadius_eventually_le, halfLambdaPower_le_sqrt 5 (by norm_num),
      tendsto_lam.eventually_ge_atTop 1] with X hR hpow hlam
    have hlam0 : 0 < lam X := by linarith
    norm_num only [Real.rpow_ofNat] at hpow
    calc
      (lam X) ^ (2 : ℕ) * halfShiftRadius X / Real.sqrt X ≤
          (lam X) ^ (2 : ℕ) * (3 * (lam X) ^ (2 : ℕ)) / Real.sqrt X := by gcongr
      _ = 3 * (lam X) ^ (4 : ℕ) / Real.sqrt X := by ring
      _ ≤ 3 * (lam X) ^ (4 : ℕ) / (lam X) ^ (5 : ℕ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ = 3 / lam X := by field_simp

/-- Paper: prop:half-import (Proposition E.16(i)), growth of the auxiliary scale. -/
theorem halfPolynomialScale_tendsto {K : ℝ} (hK : 0 < K) :
    Tendsto (halfPolynomialScale K) atTop atTop :=
  (tendsto_rpow_atTop hK).comp tendsto_lam

/-- Paper: prop:half-import (Proposition E.16(i)), all numerical
    criterion and translation ranges hold after a uniform threshold. -/
theorem halfPolynomialScale_eventually {K : ℝ} (hK : 400 ≤ K)
    (A₀ : ℕ) (hA₀ : 1000 ≤ A₀) (L₀ : ℝ) :
    ∀ᶠ X : ℝ in atTop,
      L₀ ≤ halfPolynomialScale K X ∧ 0 < X ∧
      (halfPolynomialScale K X) ^ A₀ ≤ Real.log X / 3 ∧
      ShortIntervalRange X (halfPolynomialScale K X) ∧
      2 * halfShiftRadius X ≤ (halfPolynomialScale K X) ^ (1 / 100 : ℝ) ∧
      halfShiftRadius X ≤ Real.sqrt X / 4 ∧ 8 ≤ Real.sqrt X := by
  obtain ⟨L₁,hL₁,hgeometry⟩ := freeScaleGeometry A₀ hA₀
  have hK0 : 0 < K := by linarith
  filter_upwards [(halfPolynomialScale_tendsto hK0).eventually_ge_atTop (max L₀ L₁),
    lam_power_lt_siScale (b := 1) (by norm_num) (show 1 ≤ K by linarith),
    siScale_power_le_third_log 1 (A₀ : ℝ),
    halfShiftRadius_eventually_le, halfLambdaPower_le_sqrt 3 (by norm_num),
    tendsto_lam.eventually_ge_atTop 12,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 8,
    eventually_gt_atTop (0 : ℝ)] with X hL hcomp hscale hR hpow hlam hsqrt hX
  have hlam0 : 0 < lam X := by linarith
  have hlam1 : 1 ≤ lam X := by linarith
  have hL0 : 0 ≤ halfPolynomialScale K X := (Real.rpow_pos_of_pos hlam0 K).le
  have hL₁X : L₁ ≤ halfPolynomialScale K X := (le_max_right _ _).trans hL
  have hscale' : (halfPolynomialScale K X) ^ A₀ ≤ Real.log X / 3 := by
    have hh := pow_le_pow_left₀ hL0 hcomp.le A₀
    exact hh.trans (by simpa only [Real.rpow_natCast] using hscale)
  have hgeom := (hgeometry (halfPolynomialScale K X) X hL₁X hX hscale').1
  have hgap : 2 * halfShiftRadius X ≤ (halfPolynomialScale K X) ^ (1 / 100 : ℝ) := by
    calc
      2 * halfShiftRadius X ≤ 6 * (lam X) ^ (2 : ℕ) := by linarith
      _ ≤ (lam X) ^ (4 : ℕ) := by nlinarith [sq_nonneg ((lam X)^2 - 6)]
      _ = (lam X) ^ (4 : ℝ) := by norm_num
      _ ≤ (lam X) ^ (K * (1 / 100 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hlam1 (by linarith)
      _ = (halfPolynomialScale K X) ^ (1 / 100 : ℝ) := Real.rpow_mul hlam0.le _ _
  norm_num only [Real.rpow_ofNat] at hpow
  have hsmall : halfShiftRadius X ≤ Real.sqrt X / 4 := by
    have hh : 4 * halfShiftRadius X ≤ (lam X) ^ (3 : ℕ) := by
      calc
        4 * halfShiftRadius X ≤ 12 * (lam X) ^ (2 : ℕ) := by linarith
        _ ≤ lam X * (lam X) ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right hlam (sq_nonneg _)
        _ = (lam X) ^ (3 : ℕ) := by ring
    linarith
  exact ⟨(le_max_left _ _).trans hL,hX,hscale',hgeom,hgap,hsmall,hsqrt⟩

/-- Paper: prop:half-import (Proposition E.16(i)), the normalized
    saving at L=lambda^K tends to zero when K tau>2. -/
theorem halfPolynomialSaving_tendsto_zero {K τ : ℝ} (hKT : 2 < K * τ) :
    Tendsto (fun X : ℝ => (lam X) ^ (2 : ℕ) * (halfPolynomialScale K X) ^ (-τ))
      atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show 0 < K*τ-2 by linarith)).comp tendsto_lam
  apply h.congr'
  filter_upwards [tendsto_lam.eventually_gt_atTop 0] with X hlam
  dsimp only [Function.comp_def,halfPolynomialScale]
  rw [← Real.rpow_mul hlam.le]
  rw [show (lam X) ^ (2 : ℕ) = (lam X) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_add hlam]
  congr 1
  ring

#print axioms halfPolynomialScale_eventually
#print axioms halfShiftRadius_weighted_tendsto_zero
#print axioms halfPolynomialSaving_tendsto_zero
end
end LambertDigits.Correlation.Construction
