import LambertDigits.Resonance.Geometry.Converse.CellWindow
import LambertDigits.Normality.Divergence.Exponential.GainScales

/-!
# Actual full-cell and bottom-block counts

The two roundings are the actual integer endpoints and floor H/(k+L0).
The final normalized block count is derived from both, not postulated.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology

namespace LambertDigits.Normality.Divergence.Exponential

/-- Paper: lem:coverage (Lemma F.18), the actual full-cell counting scale.
-/
theorem paperCellNumbers_card (angle μ : ℝ) (L H : ℕ) :
    (paperCellNumbers angle μ L H).card =
      (-4-⌈(-angle*(L : ℝ)+2*μ)/(H : ℝ)⌉).toNat := by
  rw [paperCellNumbers, Int.card_Icc]
  congr 1

/-- Paper: lem:coverage (Lemma F.18), the actual full-cell counting scale.
-/
theorem paperCellNumbers_length_bounds {angle μ : ℝ} {L H : ℕ}
    (hangle : 0 ≤ angle) (hμ : 0 ≤ μ) (hH : 0 < H) :
    angle*(L : ℝ)-2*μ-5*(H : ℝ) ≤
        ((paperCellNumbers angle μ L H).card : ℝ)*(H : ℝ) ∧
      ((paperCellNumbers angle μ L H).card : ℝ)*(H : ℝ) ≤ angle*(L : ℝ) := by
  let x : ℝ := (-angle*(L : ℝ)+2*μ)/(H : ℝ)
  let z : ℤ := -4-⌈x⌉
  have hHreal : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hc : (paperCellNumbers angle μ L H).card=z.toNat := paperCellNumbers_card angle μ L H
  have hlo := Int.le_ceil x
  have hhi := Int.ceil_lt_add_one x
  have hx : x*(H : ℝ) = -angle*(L : ℝ)+2*μ := by dsimp only [x]; field_simp
  have hz : (z : ℝ) = -4-(⌈x⌉ : ℝ) := by dsimp only [z]; norm_cast
  rw [hc]
  constructor
  · have hcast : (z : ℝ) ≤ (z.toNat : ℝ) := by
      exact_mod_cast (show z ≤ (z.toNat : ℤ) by omega)
    have ht := mul_le_mul_of_nonneg_right hcast hHreal.le
    nlinarith
  · by_cases hz0 : 0 ≤ z
    · have hcast : (z.toNat : ℝ)=(z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz0
      rw [hcast]
      nlinarith
    · have hzero : z.toNat=0 := by omega
      simp only [hzero, Nat.cast_zero, zero_mul]
      exact mul_nonneg hangle (Nat.cast_nonneg _)

namespace ActiveParameters

variable {a : ℕ} (d : MStarDataDiv a)

/-- Paper: lem:coverage (Lemma F.18), the actual full-cell counting scale.
-/
theorem ell_div_lambda_sq_tendsto_one :
    Tendsto (fun Y => (ell d Y : ℝ)/lambda d Y^2) atTop (𝓝 1) := by
  exact d.activeWordLength_ratio_tendsto_one.comp tendsto_natCast_atTop_atTop

/-- Paper: lem:coverage (Lemma F.18), the actual full-cell counting scale.
-/
theorem lambda_div_ell_tendsto_zero :
    Tendsto (fun Y => lambda d Y/(ell d Y : ℝ)) atTop (𝓝 0) := by
  have hi : Tendsto (fun Y => 1/lambda d Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (lambda_tendsto d)
  have h := hi.div (ell_div_lambda_sq_tendsto_one d) (by norm_num)
  simp only [zero_div] at h
  apply h.congr'
  filter_upwards [(lambda_tendsto d).eventually_gt_atTop 0,
    (ell_tendsto d).eventually_gt_atTop 0] with Y hlam hell
  have he : (ell d Y : ℝ) ≠ 0 := by exact_mod_cast hell.ne'
  change (1/lambda d Y)/((ell d Y : ℝ)/lambda d Y^2)=lambda d Y/(ell d Y : ℝ)
  field_simp [hlam.ne', he]

/-- Paper: lem:coverage (Lemma F.18), the actual full-cell counting scale.
-/
theorem mu_div_ell_tendsto_zero  :
    Tendsto (fun Y => mu d Y/(ell d Y : ℝ)) atTop (𝓝 0) := by
  have h := (mu_div_lambda_tendsto d).mul (lambda_div_ell_tendsto_zero d)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [(lambda_tendsto d).eventually_gt_atTop 0] with Y hlam
  field_simp

/-- Paper: lem:coverage (Lemma F.18), the actual full-cell counting scale.
-/
theorem cellH_div_ell_tendsto_zero  :
    Tendsto (fun Y => (cellH d Y : ℝ)/(ell d Y : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun Y => by positivity) _ (mu_div_ell_tendsto_zero d)
  filter_upwards [(cellH_tendsto d).eventually_ge_atTop 1] with Y hH
  have hHr : (1 : ℝ) ≤ cellH d Y := by exact_mod_cast hH
  have hsq := poissonCellHeight_sq_le (mu_nonneg d Y)
  have hle : (cellH d Y : ℝ) ≤ mu d Y := by
    change (cellH d Y : ℝ)^2 ≤ mu d Y at hsq
    nlinarith
  exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

def fullCellCount  (angle : ℝ) (Y : ℕ) : ℕ :=
  (paperCellNumbers angle (mu d Y) (ell d Y) (cellH d Y)).card

/-- Paper: lem:coverage (Lemma F.18), the actual full-cell counting scale.
-/
theorem fullCellCount_length_tendsto 
    {angle : ℝ} (hangle : 0 ≤ angle) :
    Tendsto (fun Y => (fullCellCount d angle Y : ℝ)*(cellH d Y : ℝ)/(ell d Y : ℝ))
      atTop (𝓝 angle) := by
  have hlo := ((mu_div_ell_tendsto_zero d).const_mul 2).neg.add_const angle
  have hlo' := hlo.sub ((cellH_div_ell_tendsto_zero d).const_mul 5)
  simp only [mul_zero, neg_zero, zero_add, sub_zero] at hlo'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo' tendsto_const_nhds
  · filter_upwards [(cellH_tendsto d).eventually_gt_atTop 0,
      (ell_tendsto d).eventually_gt_atTop 0] with Y hH hL
    have h := (paperCellNumbers_length_bounds (L := ell d Y) hangle (mu_nonneg d Y) hH).1
    have hh := div_le_div_of_nonneg_right h (Nat.cast_nonneg (ell d Y) : (0 : ℝ) ≤ ell d Y)
    have hL0 : (ell d Y : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    simpa only [fullCellCount, sub_div, mul_div_assoc, mul_div_cancel_right₀ _ hL0,
      neg_mul, neg_div, neg_add_eq_sub] using hh
  · filter_upwards [(cellH_tendsto d).eventually_gt_atTop 0,
      (ell_tendsto d).eventually_gt_atTop 0] with Y hH hL
    have h := (paperCellNumbers_length_bounds (L := ell d Y) hangle (mu_nonneg d Y) hH).2
    have hh := div_le_div_of_nonneg_right h (Nat.cast_nonneg (ell d Y) : (0 : ℝ) ≤ ell d Y)
    have hL0 : (ell d Y : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    simpa only [fullCellCount, mul_div_cancel_right₀ _ hL0] using hh

#print axioms paperCellNumbers_length_bounds
#print axioms mu_div_ell_tendsto_zero
#print axioms fullCellCount_length_tendsto

end ActiveParameters
end LambertDigits.Normality.Divergence.Exponential
