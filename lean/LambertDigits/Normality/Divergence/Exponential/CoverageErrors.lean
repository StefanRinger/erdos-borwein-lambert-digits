import LambertDigits.Normality.Divergence.Exponential.CoverageRates

/-! Elementary absorption of the actual cell and mask loss into the rates. -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology

namespace LambertDigits.Normality.Divergence.Exponential.ActiveParameters

variable {a : ℕ} (d : MStarDataDiv a)

/-- Paper: lem:coverage (Lemma F.18), absorption of the actual finite cell and mask losses.
-/
theorem cell_model_loss_le {angle : ℝ} (hangle : 0 < angle) {Y : ℕ}
    (hH : 0 < cellH d Y) {K : ℕ}
    (hK : (cellH d Y : ℝ) / (2 * angle) ≤ K) :
    7 / ((K : ℝ) * varrho d Y) +
        Real.exp (-(((K : ℝ) * varrho d Y) / 2 * (L0 d Y : ℝ) * centralPoissonConstant /
          (cellH d Y : ℝ))) +
      8 / (((K : ℝ) * varrho d Y) * centralPoissonConstant) ≤
        coverageModelLoss d angle Y := by
  have hHr : (0 : ℝ) < cellH d Y := Nat.cast_pos.mpr hH
  have hr := varrho_pos d Y
  have hc := centralPoissonConstant_pos
  have hm : varrho d Y * (cellH d Y : ℝ) / (2 * angle) ≤ (K : ℝ) * varrho d Y := by
    calc
      _ = ((cellH d Y : ℝ) / (2 * angle)) * varrho d Y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK hr.le
  have hfirst : 7 / ((K : ℝ) * varrho d Y) ≤
      14 * angle / (varrho d Y * (cellH d Y : ℝ)) := by
    calc
      _ ≤ 7 / (varrho d Y * (cellH d Y : ℝ) / (2 * angle)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hm
      _ = _ := by field_simp; ring
  have hlast : 8 / (((K : ℝ) * varrho d Y) * centralPoissonConstant) ≤
      16 * angle / (varrho d Y * (cellH d Y : ℝ) * centralPoissonConstant) := by
    calc
      _ ≤ 8 / ((varrho d Y * (cellH d Y : ℝ) / (2 * angle)) * centralPoissonConstant) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right hm hc.le)
      _ = _ := by field_simp; ring
  have hexponent : (centralPoissonConstant / (4 * angle)) * (varrho d Y * (L0 d Y : ℝ)) ≤
      ((K : ℝ) * varrho d Y) / 2 * (L0 d Y : ℝ) * centralPoissonConstant / (cellH d Y : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hm
      (by positivity : 0 ≤ (L0 d Y : ℝ) * centralPoissonConstant / (2 * (cellH d Y : ℝ)))
    calc
      _ = (varrho d Y * (cellH d Y : ℝ) / (2 * angle)) *
          ((L0 d Y : ℝ) * centralPoissonConstant / (2 * (cellH d Y : ℝ))) := by
        field_simp [hHr.ne', hangle.ne']
        <;> ring
      _ ≤ _ := hh
      _ = _ := by ring
  have hexp := Real.exp_le_exp.mpr (neg_le_neg hexponent)
  simpa only [coverageModelLoss, neg_mul] using add_le_add (add_le_add hfirst hexp) hlast

/-- Paper: lem:coverage (Lemma F.18), absorption of the actual finite cell and mask losses.
-/
theorem mask_cost_le {angle κ A : ℝ} (hangle : 0 < angle) {Y : ℕ}
    (hH : 0 < cellH d Y) (hp : 0 ≤ memberOutBound d A Y) :
    (1 + ((cellH d Y / blockStep d κ Y : ℕ) : ℝ) / reserveThreshold d angle Y) *
      varrho d Y * memberOutBound d A Y * (blockStep d κ Y : ℝ) ≤
        coverageMaskLoss d angle κ A Y := by
  have hHr : (0 : ℝ) < cellH d Y := Nat.cast_pos.mpr hH
  have hr := varrho_pos d Y
  have hc := paperReserveConstant_pos hangle
  have hmul : ((cellH d Y / blockStep d κ Y : ℕ) : ℝ) * (blockStep d κ Y : ℝ) ≤
      (cellH d Y : ℝ) := by exact_mod_cast Nat.div_mul_le_self (cellH d Y) (blockStep d κ Y)
  have hfrac : (((cellH d Y / blockStep d κ Y : ℕ) : ℝ) * (blockStep d κ Y : ℝ)) /
      (cellH d Y : ℝ) ≤ 1 := (div_le_one hHr).mpr hmul
  calc
    _ = memberOutBound d A Y * varrho d Y * (blockStep d κ Y : ℝ) +
        (memberOutBound d A Y / paperReserveConstant angle) *
          ((((cellH d Y / blockStep d κ Y : ℕ) : ℝ) * (blockStep d κ Y : ℝ)) /
            (cellH d Y : ℝ)) := by
      unfold reserveThreshold
      field_simp
      <;> ring
    _ ≤ memberOutBound d A Y * varrho d Y * (blockStep d κ Y : ℝ) +
        (memberOutBound d A Y / paperReserveConstant angle) * 1 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hfrac (div_nonneg hp hc.le))
    _ = _ := by rw [mul_one]; rfl

#check cell_model_loss_le
#print axioms cell_model_loss_le
#check mask_cost_le
#print axioms mask_cost_le

end LambertDigits.Normality.Divergence.Exponential.ActiveParameters
