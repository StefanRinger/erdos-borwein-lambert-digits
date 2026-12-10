import LambertDigits.Normality.Divergence.ZeroSupportCRT
import LambertDigits.Normality.Divergence.ZeroSupportEuler
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.SupportDensityLocal

/-! # Exact support formula for the divergence class -/

noncomputable section
open Filter Finset LambertDigits.Resonance.ZeroBlocks
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence

/-- Paper: lem:zero:support (Lemma 6.1). Copied local support argument for the divergence data. -/
def localSupportIndicator {a : ℕ} (d : MStarDataDiv a) (p v : ℕ) : ℝ :=
  if d.localFactor p v ≠ 0 then 1 else 0

/-- Paper: lem:zero:support (Lemma 6.1). Copied local support argument for the divergence data. -/
theorem localSupportIndicator_nonneg {a : ℕ} (d : MStarDataDiv a) (p v : ℕ) :
    0 ≤ localSupportIndicator d p v := by
  unfold localSupportIndicator
  split_ifs <;> norm_num

/-- Paper: lem:zero:support (Lemma 6.1). Copied local support argument for the divergence data. -/
theorem localSupportIndicator_le_one {a : ℕ} (d : MStarDataDiv a) (p v : ℕ) :
    localSupportIndicator d p v ≤ 1 := by
  unfold localSupportIndicator
  split_ifs <;> norm_num

/-- Paper: lem:zero:support (Lemma 6.1). Copied local support argument for the divergence data. -/
theorem truncatedLocalSupportFactor_formula {a p : ℕ} (d : MStarDataDiv a)
    (w : ℕ) (hp : Nat.Prime p) :
    truncatedLocalSupportFactor d w p =
      (1 - (p : ℝ)⁻¹) * (∑ v ∈ range (supportExponent w p),
        localSupportIndicator d p v * ((p : ℝ)⁻¹) ^ v) +
      localSupportIndicator d p (supportExponent w p - 1) *
        ((p : ℝ)⁻¹) ^ supportExponent w p := by
  rw [← capped_observable_mean hp (supportExponent_pos w p) (localSupportIndicator d p)]
  unfold truncatedLocalSupportFactor predicateResidueDensity
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    localSupportIndicator]

/-- Paper: lem:zero:support (Lemma 6.1). Copied local support argument for the divergence data. -/
theorem support_weight_summable {a p : ℕ} (d : MStarDataDiv a)
    (hp : Nat.Prime p) :
    Summable (fun v : ℕ => localSupportIndicator d p v * ((p : ℝ)⁻¹) ^ v) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq : ‖(p : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp0)]
    exact (inv_lt_one₀ hp0).mpr (by exact_mod_cast hp.one_lt)
  apply (summable_geometric_of_norm_lt_one hq).of_nonneg_of_le
  · intro v
    exact mul_nonneg (localSupportIndicator_nonneg d p v) (by positivity)
  · intro v
    exact mul_le_of_le_one_left (by positivity) (localSupportIndicator_le_one d p v)

/-- Paper: lem:zero:support (Lemma 6.1). Copied local support argument for the divergence data. -/
theorem truncatedLocalSupportFactor_error {a p : ℕ} (d : MStarDataDiv a)
    (w : ℕ) (hp : Nat.Prime p) :
    |truncatedLocalSupportFactor d w p - localSupportFactor d p| ≤
      ((p : ℝ)⁻¹) ^ supportExponent w p := by
  let q : ℝ := (p : ℝ)⁻¹
  let e : ℕ := supportExponent w p
  let f : ℕ → ℝ := fun v => localSupportIndicator d p v * q ^ v
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := (inv_lt_one₀ hp0).mpr (by exact_mod_cast hp.one_lt)
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hf : Summable f := support_weight_summable d hp
  have hsplit : (∑ v ∈ range e, f v) + (∑' v : ℕ, f (v + e)) = ∑' v : ℕ, f v :=
    hf.sum_add_tsum_nat_add e
  have hgeometric : Summable (fun v : ℕ => q ^ (v + e)) :=
    (summable_geometric_of_norm_lt_one hnorm).comp_injective
      (i := fun v : ℕ => v + e) (fun _ _ h => Nat.add_right_cancel h)
  have htail0 : 0 ≤ (1 - q) * (∑' v : ℕ, f (v + e)) := by
    apply mul_nonneg (sub_nonneg.mpr hq1.le)
    exact tsum_nonneg (fun v => mul_nonneg (localSupportIndicator_nonneg d p (v + e))
      (pow_nonneg hq0 _))
  have htail1 : (1 - q) * (∑' v : ℕ, f (v + e)) ≤ q ^ e := by
    have hh : (∑' v : ℕ, f (v + e)) ≤ ∑' v : ℕ, q ^ (v + e) :=
      (hf.comp_injective (i := fun v : ℕ => v + e)
        (fun _ _ h => Nat.add_right_cancel h)).tsum_le_tsum
        (fun v => mul_le_of_le_one_left (pow_nonneg hq0 _)
          (localSupportIndicator_le_one d p (v + e))) hgeometric
    calc
      _ ≤ (1 - q) * (∑' v : ℕ, q ^ (v + e)) :=
        mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hq1.le)
      _ = q ^ e := by
        simp_rw [pow_add]
        rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hnorm, ← mul_assoc,
          mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hq1)), one_mul]
  have htop0 : 0 ≤ localSupportIndicator d p (e - 1) * q ^ e :=
    mul_nonneg (localSupportIndicator_nonneg d p (e - 1)) (pow_nonneg hq0 _)
  have htop1 : localSupportIndicator d p (e - 1) * q ^ e ≤ q ^ e :=
    mul_le_of_le_one_left (pow_nonneg hq0 _) (localSupportIndicator_le_one d p (e - 1))
  have hlocal : localSupportFactor d p = (1 - q) * (∑' v : ℕ, f v) := by
    unfold localSupportFactor
    congr 1
    apply tsum_congr
    intro v
    simp only [f, q, localSupportIndicator, ite_mul, one_mul, zero_mul]
  rw [truncatedLocalSupportFactor_formula d w hp, hlocal, ← hsplit]
  change |(1 - q) * (∑ v ∈ range e, f v) +
      localSupportIndicator d p (e - 1) * q ^ e -
      (1 - q) * ((∑ v ∈ range e, f v) + (∑' v : ℕ, f (v + e)))| ≤ q ^ e
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Paper: lem:zero:support (Lemma 6.1). Copied local support argument for the divergence data. -/
theorem truncatedLocalSupportFactor_nonneg {a : ℕ} (d : MStarDataDiv a) (w p : ℕ) :
    0 ≤ truncatedLocalSupportFactor d w p := by
  unfold truncatedLocalSupportFactor predicateResidueDensity
  positivity

/-- Paper: lem:zero:support (Lemma 6.1). Copied local support argument for the divergence data. -/
theorem truncatedLocalSupportFactor_le_one {a p : ℕ} (d : MStarDataDiv a)
    (w : ℕ) (hp : Nat.Prime p) : truncatedLocalSupportFactor d w p ≤ 1 := by
  have hp0 : (0 : ℝ) < (p ^ supportExponent w p : ℕ) := by
    exact_mod_cast pow_pos hp.pos (supportExponent w p)
  unfold truncatedLocalSupportFactor predicateResidueDensity
  apply (div_le_one hp0).mpr
  exact_mod_cast (card_filter_le (range (p ^ supportExponent w p))
    (fun n => d.localFactor p (cappedValuation p (supportExponent w p) n) ≠ 0)).trans_eq
      (card_range _)

#check @localSupportIndicator
#print axioms localSupportIndicator
#check @localSupportIndicator_nonneg
#print axioms localSupportIndicator_nonneg
#check @localSupportIndicator_le_one
#print axioms localSupportIndicator_le_one
#check @truncatedLocalSupportFactor_formula
#print axioms truncatedLocalSupportFactor_formula
#check @support_weight_summable
#print axioms support_weight_summable
#check @truncatedLocalSupportFactor_error
#print axioms truncatedLocalSupportFactor_error
#check @truncatedLocalSupportFactor_nonneg
#print axioms truncatedLocalSupportFactor_nonneg
#check @truncatedLocalSupportFactor_le_one
#print axioms truncatedLocalSupportFactor_le_one

end LambertDigits.Normality.Divergence
