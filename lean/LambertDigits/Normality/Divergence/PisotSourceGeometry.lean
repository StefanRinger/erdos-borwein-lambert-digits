import LambertDigits.Normality.Divergence.PisotTailLimit

/-! The exact two-stage source sample and common signed ceiling geometry. -/
noncomputable section
open Finset Filter LambertDigits.Pisot.Transfer
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.MStarDataDiv
variable {a : ℕ}

/-- Paper: thm:J (Theorem 7.1), all actual residue classes are large
    enough for the literal uniform two-stage source. -/
theorem eventually_four_modulusNat_le_sampleSize (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, 4 * (d.modulusNat Y : ℝ) ≤ d.activeSampleSizeNat Y := by
  filter_upwards [d.modulusNat_div_sampleSize_tendsto_zero.eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 4), d.activeSampleSizeNat_tendsto.eventually_gt_atTop 0]
    with Y hQ hN
  have hNp : (0 : ℝ) < d.activeSampleSizeNat Y := Nat.cast_pos.mpr hN
  change (d.modulusNat Y : ℝ) / (d.activeSampleSizeNat Y : ℝ) ≤ 1/4 at hQ
  have hh := (div_le_iff₀ hNp).mp hQ
  linarith

/-- Paper: thm:J (Theorem 7.1), the actual sample; the singleton branch
    merely totalizes the definition before the eventual nonempty range. -/
def pisotArithmeticSourceSample (d : MStarDataDiv a) (Y : ℕ) : LambertDigits.Averages.Sample ℕ :=
  if h : 2 * (d.modulusNat Y : ℝ) ≤ d.activeSampleSizeNat Y then
    arithmeticSourceSample (d.activeSampleSizeNat Y) (d.modulusNat Y) (d.modulusNat_pos Y) h
  else LambertDigits.Averages.Sample.uniformOn {0} (by simp)

/-- Paper: thm:J (Theorem 7.1), exact actual source support and weights. -/
theorem eventually_pisotArithmeticSourceSample (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop,
      (d.pisotArithmeticSourceSample Y).s = LambertDigits.Arithmetic.Model.sample (d.activeSampleSizeNat Y : ℝ) ∧
      (d.pisotArithmeticSourceSample Y).w =
        LambertDigits.Arithmetic.Model.pointMass (d.activeSampleSizeNat Y : ℝ) (d.modulusNat Y) := by
  filter_upwards [d.eventually_four_modulusNat_le_sampleSize] with Y hQ
  have hQ2 : 2 * (d.modulusNat Y : ℝ) ≤ d.activeSampleSizeNat Y := by
    have := Nat.cast_nonneg (α := ℝ) (d.modulusNat Y)
    linarith
  simp only [pisotArithmeticSourceSample, dif_pos hQ2, arithmeticSourceSample, and_self]

/-- Paper: thm:J (Theorem 7.1), the common padding is eventually
    bounded by the square of the actual active mass. -/
theorem eventually_pisotPaddingNat_sq_bound (d : MStarDataDiv a) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop, (d.pisotPaddingNat c Y : ℝ) ≤ d.activeScale (Y : ℝ)^2 := by
  let C := 4 / (d.tailExponent*c)
  have hC : 0 < C := div_pos (by norm_num) (mul_pos d.tailExponent_pos hc)
  filter_upwards [(d.activeScale_tendsto.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (C+1)]
    with Y hA
  change C+1 ≤ d.activeScale (Y : ℝ) at hA
  have harg : 4*d.activeScale (Y : ℝ)/(d.tailExponent*c) = C*d.activeScale (Y : ℝ) := by
    dsimp [C]; ring
  have hh : (d.pisotPaddingNat c Y : ℝ) < C*d.activeScale (Y : ℝ)+1 := by
    unfold pisotPaddingNat
    rw [harg]
    exact Nat.ceil_lt_add_one (mul_nonneg hC.le (d.activeScale_pos (Y : ℝ)).le)
  have htwo := d.activeScale_ge_two (Y : ℝ)
  nlinarith [mul_nonneg (sub_nonneg.mpr hA) (d.activeScale_pos (Y : ℝ)).le]

/-- Paper: thm:J (Theorem 7.1), the literal padding is negligible
    against the output scale on all natural scales. -/
theorem pisotPaddingNat_div_scale_tendsto_zero (d : MStarDataDiv a) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun Y : ℕ => (d.pisotPaddingNat c Y : ℝ)/(Y : ℝ)) atTop (𝓝 0) := by
  have hb : ∀ᶠ Y : ℕ in atTop, (d.pisotPaddingNat c Y : ℝ) ≤
      4 * LambertDigits.Digits.Foundation.EntropyTransfer.profileTailLogLog Y ^ (2 : ℕ) := by
    filter_upwards [d.eventually_pisotPaddingNat_sq_bound hc,
      d.eventually_activeScale_nat_le_loglog] with Y hH hA
    have hh := pow_le_pow_left₀ (d.activeScale_pos (Y : ℝ)).le hA 2
    nlinarith
  simpa only [Real.rpow_one] using
    LambertDigits.Digits.Foundation.EntropyTransfer.nat_loglog_polynomial_div_rpow_tendsto_zero
      (d.pisotPaddingNat c) (by norm_num : (0 : ℝ) ≤ 4) 2
      (by norm_num : (0 : ℝ) < 1) hb

/-- Paper: thm:J (Theorem 7.1), the complete common signed read block
    fits in the true output window eventually. -/
theorem eventually_pisot_cut_lengths (d : MStarDataDiv a) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop, d.wordLengthNat Y + 2*d.pisotPaddingNat c Y + 2 ≤ Y := by
  filter_upwards [d.wordLengthNat_div_scale_tendsto_zero.eventually_le_const
      (by norm_num : (0 : ℝ) < 1/4),
    (d.pisotPaddingNat_div_scale_tendsto_zero hc).eventually_le_const
      (by norm_num : (0 : ℝ) < 1/4), eventually_ge_atTop (8 : ℕ)] with Y hL hH hY
  have hYp : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hL' := (div_le_iff₀ hYp).mp hL
  have hH' := (div_le_iff₀ hYp).mp hH
  have hY8 : (8 : ℝ) ≤ Y := by exact_mod_cast hY
  exact_mod_cast (show (d.wordLengthNat Y : ℝ) + 2*(d.pisotPaddingNat c Y : ℝ)+2 ≤ (Y : ℝ) by nlinarith)

/-- Paper: thm:J (Theorem 7.1), actual ceiling sites lie between Y
    and 4Y+1 throughout the true dilated arithmetic sample. -/
theorem pisot_actual_ceiling_bounds (d : MStarDataDiv a) {Y e n : ℕ}
    (he : e ∈ LambertDigits.Foundations.Entropy.dilations (d.dilationNat Y))
    (hn : n ∈ LambertDigits.Arithmetic.Model.sample (d.activeSampleSizeNat Y : ℝ)) :
    (Y : ℝ) < LambertDigits.Arithmetic.Model.coverIndex e n ∧ (LambertDigits.Arithmetic.Model.coverIndex e n : ℝ) < 4*Y+1 := by
  have he0 := LambertDigits.Foundations.Entropy.dilatation_pos he
  have heR : (0 : ℝ) < e := by exact_mod_cast he0
  have heD : (e : ℝ) ≤ d.dilationNat Y := by exact_mod_cast LambertDigits.Foundations.Entropy.dilatation_le he
  have hD2 : d.dilationNat Y ≤ 2*e := by have := (mem_Ioc.mp he).1; omega
  have hD2R : (d.dilationNat Y : ℝ) ≤ 2*e := by exact_mod_cast hD2
  have hnlo : (d.activeSampleSizeNat Y : ℝ) < n := Nat.lt_of_floor_lt (mem_Ioc.mp hn).1
  have hnhi : (n : ℝ) ≤ 2*(d.activeSampleSizeNat Y : ℝ) :=
    (show (n : ℝ) ≤ ⌊2*(d.activeSampleSizeNat Y : ℝ)⌋₊ from by exact_mod_cast (mem_Ioc.mp hn).2).trans
      (Nat.floor_le (by positivity))
  have hlow : (Y : ℝ) < (n : ℝ)/e := by
    apply (lt_div_iff₀ heR).mpr
    have hm := mul_le_mul_of_nonneg_left heD (Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)
    simp only [activeSampleSizeNat, Nat.cast_mul, dilationNat] at hnlo hm
    nlinarith
  have hhigh : (n : ℝ)/e ≤ 4*Y := by
    apply (div_le_iff₀ heR).mpr
    have hm := mul_le_mul_of_nonneg_right hD2R (Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)
    simp only [activeSampleSizeNat, Nat.cast_mul, dilationNat] at hnhi hm
    nlinarith
  have hceil := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) heR.le)
  change (LambertDigits.Arithmetic.Model.coverIndex e n : ℝ) < (n : ℝ)/e+1 at hceil
  exact ⟨hlow.trans_le (Nat.le_ceil _), by linarith⟩

/-- Paper: thm:J (Theorem 7.1), every signed common cut and every
    forward iterate share the true arithmetic source geometry. -/
theorem eventually_pisot_commonCut_source_bounds (d : MStarDataDiv a) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop,
      2*d.wordLengthNat Y ≤ d.activeSampleSizeNat Y ∧
      ∀ e ∈ LambertDigits.Foundations.Entropy.dilations (d.dilationNat Y),
      ∀ n ∈ LambertDigits.Arithmetic.Model.sample (d.activeSampleSizeNat Y : ℝ),
        d.pisotPaddingNat c Y < LambertDigits.Arithmetic.Model.coverIndex e n ∧
          LambertDigits.Arithmetic.Model.coverIndex e n ≤ d.activeSampleSizeNat Y := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (d.activeDilation_tendsto.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 5,
    d.eventually_pisot_cut_lengths hc] with Y hY hD hlen
  change 5 ≤ d.dilationNat Y at hD
  constructor
  · change 2*d.wordLengthNat Y ≤ d.dilationNat Y * Y
    calc
      _ ≤ 2*Y := Nat.mul_le_mul_left 2 (by omega)
      _ ≤ _ := Nat.mul_le_mul_right Y (by omega)
  · intro e he n hn
    obtain ⟨hlo, hhi⟩ := d.pisot_actual_ceiling_bounds he hn
    have hloN : Y < LambertDigits.Arithmetic.Model.coverIndex e n := by exact_mod_cast hlo
    have hhiN : LambertDigits.Arithmetic.Model.coverIndex e n < 4*Y+1 := by exact_mod_cast hhi
    constructor
    · omega
    · change LambertDigits.Arithmetic.Model.coverIndex e n ≤ d.dilationNat Y * Y
      exact (show LambertDigits.Arithmetic.Model.coverIndex e n ≤ 4*Y by omega).trans
        (Nat.mul_le_mul_right Y (by omega))

end LambertDigits.Normality.Divergence.MStarDataDiv
