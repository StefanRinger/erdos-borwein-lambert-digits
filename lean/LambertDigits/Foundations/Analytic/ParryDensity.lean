import LambertDigits.Pisot.Parry.ParryMass
import Mathlib.MeasureTheory.Measure.WithDensity

/-! literal density conversion. The actual normalized measure is
put into the literal real density formula of Appendix. No invariance,
ergodicity or entropy statement is assumed by this conversion.
-/

noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:parrymarkov (Lemma A.13, the requested density formula),
the actual endpoint orbit is the unchanged greedy beta map at one. -/
def parryDensityTerm (β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Ico (0 : ℝ) ((LambertDigits.Pisot.Geometry.betaMap β)^[n] 1) then (β ^ n)⁻¹ else 0

/-- Paper: lem:parrymarkov (Lemma A.13, the requested density formula),
the true real normalization series retains the endpoint at n=0. -/
def parryDensityNormalizer (β : ℝ) : ℝ :=
  ∑' n : ℕ, (β ^ n)⁻¹ * (LambertDigits.Pisot.Geometry.betaMap β)^[n] 1

/-- Paper: lem:parrymarkov (Lemma A.13, the requested density formula),
the literal real quotient defining the density. -/
def parryDensity (β x : ℝ) : ℝ :=
  (∑' n : ℕ, parryDensityTerm β n x) / parryDensityNormalizer β

/-- Paper: lem:parrymarkov (Lemma A.13), the actual geometric weights
are summable for every real base greater than one. -/
theorem parryDensityWeightsSummable {β : ℝ} (hβ : 1 < β) :
    Summable (fun n : ℕ => (β ^ n)⁻¹) := by
  simpa only [one_div] using
    (summable_one_div_pow_of_le (m := β) (f := fun n => n) hβ
      (fun _ => le_rfl))

/-- Paper: lem:parrymarkov (Lemma A.13), every original density
summand is nonnegative. -/
theorem parryDensityTermNonnegative {β : ℝ} (hβ : 1 < β) (n : ℕ) (x : ℝ) :
    0 ≤ parryDensityTerm β n x := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  unfold parryDensityTerm
  split_ifs <;> positivity

/-- Paper: lem:parrymarkov (Lemma A.13), the actual numerator is a
convergent real series at every point, including interval boundaries. -/
theorem parryDensityNumeratorSummable {β : ℝ} (hβ : 1 < β) (x : ℝ) :
    Summable (fun n : ℕ => parryDensityTerm β n x) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  apply Summable.of_nonneg_of_le (fun n => parryDensityTermNonnegative hβ n x)
    (fun n => ?_) (parryDensityWeightsSummable hβ)
  unfold parryDensityTerm
  split_ifs <;> first | exact le_rfl | positivity

/-- Paper: lem:parrymarkov (Lemma A.13), the actual real normalizing
series is summable; the endpoint orbit always lies in [0,1]. -/
theorem parryDensityNormalizerSummable {β : ℝ} (hβ : 1 < β) :
    Summable (fun n : ℕ => (β ^ n)⁻¹ * (LambertDigits.Pisot.Geometry.betaMap β)^[n] 1) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (inv_nonneg.mpr (pow_nonneg hβ0.le _))
      (LambertDigits.Pisot.Geometry.betaMap_iterate_one_mem_Icc β n).1)
    (fun n => ?_) (parryDensityWeightsSummable hβ)
  exact mul_le_of_le_one_right (inv_nonneg.mpr (pow_nonneg hβ0.le _))
    (LambertDigits.Pisot.Geometry.betaMap_iterate_one_mem_Icc β n).2

/-- Paper: lem:parrymarkov (Lemma A.13), the original raw measure has
exactly the real denominator displayed in the paper. -/
theorem parryRawMeasureMassReal {β : ℝ} (hβ : 1 < β) :
    LambertDigits.Pisot.Geometry.parryRawMeasure β univ = ENNReal.ofReal (parryDensityNormalizer β) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  rw [parryDensityNormalizer, ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (inv_nonneg.mpr (pow_nonneg hβ0.le _))
      (LambertDigits.Pisot.Geometry.betaMap_iterate_one_mem_Icc β n).1)
    (parryDensityNormalizerSummable hβ)]
  rw [LambertDigits.Pisot.Geometry.parryRawMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.restrict_apply_univ,
    Real.volume_Ico, sub_zero, smul_eq_mul]
  apply tsum_congr
  intro n
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hβ0.le _))]

/-- Paper: lem:parrymarkov (Lemma A.13), the denominator is at
least one, because the original n=0 term is retained. -/
theorem parryDensityNormalizerOneLe {β : ℝ} (hβ : 1 < β) :
    1 ≤ parryDensityNormalizer β := by
  have h := LambertDigits.Pisot.Geometry.one_le_parryRawMeasure_univ β
  rw [parryRawMeasureMassReal hβ] at h
  exact ENNReal.one_le_ofReal.mp h

/-- Paper: lem:parrymarkov (Lemma A.13), the actual raw measure
is Lebesgue measure with the real numerator density, with no change of
the endpoint orbit or interval convention. -/
theorem parryRawMeasureDensity {β : ℝ} (hβ : 1 < β) :
    LambertDigits.Pisot.Geometry.parryRawMeasure β =
      volume.withDensity (fun x => ENNReal.ofReal (∑' n : ℕ, parryDensityTerm β n x)) := by
  let F : ℕ → ℝ → ℝ≥0∞ := fun n x => ENNReal.ofReal (parryDensityTerm β n x)
  have hF (n : ℕ) : F n = (Ico (0 : ℝ) ((LambertDigits.Pisot.Geometry.betaMap β)^[n] 1)).indicator
      (fun _ => ENNReal.ofReal ((β ^ n)⁻¹)) := by
    funext x
    by_cases hx : x ∈ Ico (0 : ℝ) ((LambertDigits.Pisot.Geometry.betaMap β)^[n] 1)
    · simp only [F, parryDensityTerm, Set.indicator, if_pos hx]
    · simp only [F, parryDensityTerm, Set.indicator, if_neg hx, ENNReal.ofReal_zero]
  have hFmeas (n : ℕ) : Measurable (F n) := by
    rw [hF]
    exact measurable_const.indicator measurableSet_Ico
  have hsum : (fun x => ENNReal.ofReal (∑' n : ℕ, parryDensityTerm β n x)) =
      ∑' n : ℕ, F n := by
    funext x
    rw [Pi.tsum_apply (Pi.summable.2 (fun _ => ENNReal.summable))]
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun n => parryDensityTermNonnegative hβ n x)
      (parryDensityNumeratorSummable hβ x)
  rw [hsum, withDensity_tsum hFmeas, LambertDigits.Pisot.Geometry.parryRawMeasure]
  apply congrArg Measure.sum
  funext n
  rw [hF, withDensity_indicator measurableSet_Ico, withDensity_const]

/-- Paper: lem:parrymarkov (Lemma A.13), the original normalized
Parry measure has the literal full real density formula. -/
theorem parryMeasureDensityFormula {β : ℝ} (hβ : 1 < β) :
    LambertDigits.Pisot.Geometry.parryMeasure β = volume.withDensity (fun x => ENNReal.ofReal (parryDensity β x)) := by
  have hden : 0 < parryDensityNormalizer β :=
    lt_of_lt_of_le zero_lt_one (parryDensityNormalizerOneLe hβ)
  have hscale : (ENNReal.ofReal (parryDensityNormalizer β))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hden))
  rw [LambertDigits.Pisot.Geometry.parryMeasure, parryRawMeasureMassReal hβ, parryRawMeasureDensity hβ,
    ← withDensity_smul' _ _ hscale]
  apply congrArg (Measure.withDensity volume)
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, parryDensity]
  rw [ENNReal.ofReal_div_of_pos hden]
  simp only [div_eq_mul_inv, mul_comm]

end LambertDigits.Foundations.Analytic
