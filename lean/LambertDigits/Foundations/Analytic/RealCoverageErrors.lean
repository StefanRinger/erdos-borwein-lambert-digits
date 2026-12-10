import LambertDigits.Foundations.Analytic.RealCoverageParameters

/-! The finite coverage-error algebra at real parameters. -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology

namespace LambertDigits.Foundations.Analytic.RealCoverage

variable (scale mean : ℝ → ℝ)

/-- Paper: lem:coverage (Lemma F.18), absorption of the actual finite cell and mask losses.
-/
theorem cellModelLossLe {angle : ℝ} (hangle : 0 < angle) {Y : ℝ}
    (hH : 0 < cellHeight mean Y) (hr : 0 < roughness scale Y) {K : ℕ}
    (hK : (cellHeight mean Y : ℝ) / (2 * angle) ≤ K) :
    7 / ((K : ℝ) * roughness scale Y) +
        Real.exp (-(((K : ℝ) * roughness scale Y) / 2 * (tolerance scale Y : ℝ) * centralPoissonConstant /
          (cellHeight mean Y : ℝ))) +
      8 / (((K : ℝ) * roughness scale Y) * centralPoissonConstant) ≤
        modelLoss scale mean angle Y := by
  have hHr : (0 : ℝ) < cellHeight mean Y := Nat.cast_pos.mpr hH
  have hc := centralPoissonConstant_pos
  have hm : roughness scale Y * (cellHeight mean Y : ℝ) / (2 * angle) ≤ (K : ℝ) * roughness scale Y := by
    calc
      _ = ((cellHeight mean Y : ℝ) / (2 * angle)) * roughness scale Y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK hr.le
  have hfirst : 7 / ((K : ℝ) * roughness scale Y) ≤
      14 * angle / (roughness scale Y * (cellHeight mean Y : ℝ)) := by
    calc
      _ ≤ 7 / (roughness scale Y * (cellHeight mean Y : ℝ) / (2 * angle)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hm
      _ = _ := by field_simp; ring
  have hlast : 8 / (((K : ℝ) * roughness scale Y) * centralPoissonConstant) ≤
      16 * angle / (roughness scale Y * (cellHeight mean Y : ℝ) * centralPoissonConstant) := by
    calc
      _ ≤ 8 / ((roughness scale Y * (cellHeight mean Y : ℝ) / (2 * angle)) * centralPoissonConstant) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right hm hc.le)
      _ = _ := by field_simp; ring
  have hexponent : (centralPoissonConstant / (4 * angle)) * (roughness scale Y * (tolerance scale Y : ℝ)) ≤
      ((K : ℝ) * roughness scale Y) / 2 * (tolerance scale Y : ℝ) * centralPoissonConstant / (cellHeight mean Y : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hm
      (by positivity : 0 ≤ (tolerance scale Y : ℝ) * centralPoissonConstant / (2 * (cellHeight mean Y : ℝ)))
    calc
      _ = (roughness scale Y * (cellHeight mean Y : ℝ) / (2 * angle)) *
          ((tolerance scale Y : ℝ) * centralPoissonConstant / (2 * (cellHeight mean Y : ℝ))) := by
        field_simp [hHr.ne', hangle.ne']
        <;> ring
      _ ≤ _ := hh
      _ = _ := by ring
  have hexp := Real.exp_le_exp.mpr (neg_le_neg hexponent)
  simpa only [modelLoss, neg_mul] using add_le_add (add_le_add hfirst hexp) hlast

/-- Paper: lem:coverage (Lemma F.18), absorption of the actual finite cell and mask losses.
-/
theorem maskCostLe (a κ : ℝ) {angle A : ℝ} (hangle : 0 < angle) {Y : ℝ}
    (hH : 0 < cellHeight mean Y) (hr : 0 < roughness scale Y) (hp : 0 ≤ memberOutBound scale A Y) :
    (1 + ((cellHeight mean Y / blockStep a κ scale mean Y : ℕ) : ℝ) / reserveThreshold scale mean angle Y) *
      roughness scale Y * memberOutBound scale A Y * (blockStep a κ scale mean Y : ℝ) ≤
        maskLoss a κ scale mean angle A Y := by
  have hHr : (0 : ℝ) < cellHeight mean Y := Nat.cast_pos.mpr hH
  have hc := paperReserveConstant_pos hangle
  have hmul : ((cellHeight mean Y / blockStep a κ scale mean Y : ℕ) : ℝ) * (blockStep a κ scale mean Y : ℝ) ≤
      (cellHeight mean Y : ℝ) := by exact_mod_cast Nat.div_mul_le_self (cellHeight mean Y) (blockStep a κ scale mean Y)
  have hfrac : (((cellHeight mean Y / blockStep a κ scale mean Y : ℕ) : ℝ) * (blockStep a κ scale mean Y : ℝ)) /
      (cellHeight mean Y : ℝ) ≤ 1 := (div_le_one hHr).mpr hmul
  calc
    _ = memberOutBound scale A Y * roughness scale Y * (blockStep a κ scale mean Y : ℝ) +
        (memberOutBound scale A Y / paperReserveConstant angle) *
          ((((cellHeight mean Y / blockStep a κ scale mean Y : ℕ) : ℝ) * (blockStep a κ scale mean Y : ℝ)) /
            (cellHeight mean Y : ℝ)) := by
      unfold reserveThreshold
      field_simp
      <;> ring
    _ ≤ memberOutBound scale A Y * roughness scale Y * (blockStep a κ scale mean Y : ℝ) +
        (memberOutBound scale A Y / paperReserveConstant angle) * 1 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hfrac (div_nonneg hp hc.le))
    _ = _ := by rw [mul_one]; rfl

end LambertDigits.Foundations.Analytic.RealCoverage
