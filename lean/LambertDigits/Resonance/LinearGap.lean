import LambertDigits.Resonance.LinearBudget
import LambertDigits.MultiValue.Model.Exponential.AdaptiveMeanScales
import LambertDigits.MultiValue.Model.Exponential.AdaptiveWidth

/-! # Exponential decay of the enlarged pivot envelope -/

noncomputable section
open Filter Finset Real
open scoped Topology
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters

variable {a : Fin 2 → ℕ} {d : MultiValueData a} (p : WindowPivot d)

theorem mean_le_reference (d : MultiValueData a) (Y : ℕ) :
    d.classWindowMass Y 0 ≤ D (d.classWindowMass Y 0) (MembershipParameters.center d Y 0) :=
  le_add_of_nonneg_right (Int.cast_nonneg (MembershipParameters.center_nonneg d Y 0))

private theorem reference_upper :
    ∀ᶠ Y : ℕ in atTop, D (d.classWindowMass Y 0) (MembershipParameters.center d Y 0) ≤
      2 * (2 / p.share) * (p.cellH Y : ℝ) ^ 2 := by
  filter_upwards [p.sum_center_le_lambda_eventually, p.lambda_le_cellH_sq_eventually,
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.mu_bounds_eventually
      d.majorantModel] with Y hcenter hΛ hwindow
  have hμ : d.classWindowMass Y 0 ≤ lambda d Y := by
    have h := single_le_sum (s := univ) (fun b _ => d.classWindowMass_nonneg (Y : ℝ) b)
      (mem_univ (0 : Fin 2))
    rw [d.sum_classWindowMass] at h
    exact h.trans hwindow.2
  have hv : (MembershipParameters.center d Y 0 : ℝ) ≤ lambda d Y :=
    (single_le_sum (s := univ)
      (fun b _ => Int.cast_nonneg (MembershipParameters.center_nonneg d Y b))
      (mem_univ (0 : Fin 2))).trans hcenter
  unfold D
  linarith

/-- The extra linear scale is polynomial in the height. The exponential
factor at the upper edge of the cell absorbs it uniformly. -/
private theorem enlarged_envelope :
    Tendsto (fun Y : ℕ => 2 * D (d.classWindowMass Y 0) (MembershipParameters.center d Y 0) *
      p.rhoMax Y * p.base Y ^ (-4 * (p.cellH Y : ℝ))) atTop (𝓝 0) := by
  have hu := (p.polynomial_base_decay (by norm_num : (0 : ℝ) < 1) 2).const_mul
    (4 * (2 / p.share))
  simp only [rpow_ofNat, neg_one_mul, mul_zero] at hu
  apply squeeze_zero' _ _ hu
  · filter_upwards with Y
    have hD := (d.classWindowMass_nonneg _ _).trans (mean_le_reference d Y)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD) (p.rhoMax_pos Y).le)
      (rpow_nonneg (p.base_pos Y).le _)
  · filter_upwards [reference_upper p,
      p.twice_weighted_radius_add_one_le_half_cellH_eventually] with Y hD hr
    have hb : p.rhoMax Y * p.base Y ^ (-4 * (p.cellH Y : ℝ)) ≤
        p.base Y ^ (-(p.cellH Y : ℝ)) := by
      unfold WindowPivot.rhoMax
      rw [← rpow_add (p.base_pos Y)]
      apply rpow_le_rpow_of_exponent_le (p.base_one_le Y)
      have hw := (p.totalWeight_bounds Y).1
      have hr₀ : 0 ≤ p.totalWeight Y * L0 d Y := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) (p.cellH Y)]
    rw [mul_assoc (2 * D _ _), ← mul_assoc (4 * _)]
    exact mul_le_mul (by linarith) hb
      (mul_nonneg (p.rhoMax_pos Y).le (rpow_nonneg (p.base_pos Y).le _))
      (by have := p.share_pos; positivity)

theorem gap_eventually (κ : ℝ) {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℕ in atTop, 2 * D (d.classWindowMass Y 0) (MembershipParameters.center d Y 0) *
      p.rhoMax Y * p.base Y ^ (-4 * (p.cellH Y : ℝ)) * (1 + p.tailFactor κ B Y) <
      1 / |(d.coeff 1 : ℝ)| - (1 / (B : ℝ) ^ d.wordLengthNat Y) / |(d.coeff 1 : ℝ)| := by
  have hgap := (enlarged_envelope p).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add (p.tailFactor_tendsto_zero κ hB))
  rw [zero_mul] at hgap
  have hB' : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hp : Tendsto (fun Y => (B : ℝ) ^ d.wordLengthNat Y) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hB').comp d.wordLengthNat_tendsto
  have ht : Tendsto (fun Y => (1 : ℝ) / (B : ℝ) ^ d.wordLengthNat Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hp
  have hc := one_div_pos.mpr (abs_pos.mpr (exceptional_constant_ne_zero d))
  filter_upwards [hgap.eventually_lt_const (half_pos hc),
    (ht.div_const |(d.coeff 1 : ℝ)|).eventually_le_const
      (by rw [zero_div]; exact half_pos hc)] with Y h₁ h₂
  linarith

end LambertDigits.Resonance.Lattice.Linear
