import LambertDigits.Pisot.Geometry.Cube

/-!
# The actual normalized Lebesgue measure on the cube-shift parameter box

The raw measure is the pullback of product Lebesgue measure along the
measurable inclusion of `[0, 1/J)^q`. Its pushforward is precisely the
restriction of Lebesgue measure to that box. Normalization uses the actual
box mass, whose exact value is `(1/J)^q`.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LambertDigits.Pisot.Geometry

/-- The subtype inclusion of the actual parameter box is a measurable embedding. -/
theorem measurableEmbedding_cubeTheta_val (q J : ℕ) :
    MeasurableEmbedding (Subtype.val : CubeTheta q J → Fin q → ℝ) :=
  MeasurableEmbedding.subtype_coe (measurableSet_cubeShiftBox q J)

/-- Exact Lebesgue mass of the half-open parameter box, including dimension zero. -/
theorem cubeShiftBox_volume (q J : ℕ) :
    volume (cubeShiftBox q J) = ENNReal.ofReal ((1 / (J : ℝ)) ^ q) := by
  classical
  simp only [cubeShiftBox, volume_pi_pi, Real.volume_Ico, sub_zero,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (div_nonneg zero_le_one (Nat.cast_nonneg J))]

theorem cubeShiftBox_volume_pos (q : ℕ) {J : ℕ} (hJ : 0 < J) :
    0 < volume (cubeShiftBox q J) := by
  rw [cubeShiftBox_volume, ENNReal.ofReal_pos]
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  exact pow_pos (one_div_pos.mpr hJr) q

theorem cubeShiftBox_volume_lt_top (q J : ℕ) :
    volume (cubeShiftBox q J) < ⊤ := by
  rw [cubeShiftBox_volume]
  exact ENNReal.ofReal_lt_top

/-- Product Lebesgue measure pulled back to the literal shift-box subtype. -/
def cubeThetaRawMeasure (q J : ℕ) : Measure (CubeTheta q J) :=
  (volume : Measure (Fin q → ℝ)).comap
    (Subtype.val : CubeTheta q J → Fin q → ℝ)

/-- The raw subtype measure evaluates a set by its actual ambient image. -/
theorem cubeThetaRawMeasure_apply (q J : ℕ) (s : Set (CubeTheta q J)) :
    cubeThetaRawMeasure q J s =
      volume ((Subtype.val : CubeTheta q J → Fin q → ℝ) '' s) :=
  comap_subtype_coe_apply (measurableSet_cubeShiftBox q J) volume s

theorem cubeThetaRawMeasure_univ (q J : ℕ) :
    cubeThetaRawMeasure q J Set.univ = volume (cubeShiftBox q J) := by
  rw [cubeThetaRawMeasure_apply, Set.image_univ, Subtype.range_coe]

/-- Pushing the raw subtype measure back into the ambient space gives
exactly the restricted Lebesgue measure. -/
theorem cubeThetaRawMeasure_map (q J : ℕ) :
    (cubeThetaRawMeasure q J).map
      (Subtype.val : CubeTheta q J → Fin q → ℝ) =
        volume.restrict (cubeShiftBox q J) :=
  map_comap_subtype_coe (measurableSet_cubeShiftBox q J) volume

/-- The paper's normalized Lebesgue measure on `[0, 1/J)^q`. -/
def cubeThetaMeasure (q J : ℕ) : Measure (CubeTheta q J) :=
  (volume (cubeShiftBox q J))⁻¹ • cubeThetaRawMeasure q J

theorem cubeThetaMeasure_apply (q J : ℕ) (s : Set (CubeTheta q J)) :
    cubeThetaMeasure q J s = (volume (cubeShiftBox q J))⁻¹ *
      volume ((Subtype.val : CubeTheta q J → Fin q → ℝ) '' s) := by
  rw [cubeThetaMeasure, Measure.smul_apply, smul_eq_mul, cubeThetaRawMeasure_apply]

/-- The ambient image is the normalized restriction to the same real box. -/
theorem cubeThetaMeasure_map (q J : ℕ) :
    (cubeThetaMeasure q J).map
      (Subtype.val : CubeTheta q J → Fin q → ℝ) =
        (volume (cubeShiftBox q J))⁻¹ • volume.restrict (cubeShiftBox q J) := by
  rw [cubeThetaMeasure, Measure.map_smul, cubeThetaRawMeasure_map]
  exact measurable_subtype_coe.aemeasurable

theorem cubeThetaMeasure_univ (q : ℕ) {J : ℕ} (hJ : 0 < J) :
    cubeThetaMeasure q J Set.univ = 1 := by
  rw [cubeThetaMeasure, Measure.smul_apply, smul_eq_mul, cubeThetaRawMeasure_univ]
  exact ENNReal.inv_mul_cancel (ne_of_gt (cubeShiftBox_volume_pos q hJ))
    (ne_of_lt (cubeShiftBox_volume_lt_top q J))

/-- No abstract probability assumption is needed for the shift parameter. -/
theorem cubeThetaMeasure_isProbabilityMeasure (q : ℕ) {J : ℕ} (hJ : 0 < J) :
    IsProbabilityMeasure (cubeThetaMeasure q J) :=
  ⟨cubeThetaMeasure_univ q hJ⟩

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.cubeShiftBox_volume
#print axioms LambertDigits.Pisot.Geometry.cubeThetaRawMeasure_map
#print axioms LambertDigits.Pisot.Geometry.cubeThetaMeasure_map
#print axioms LambertDigits.Pisot.Geometry.cubeThetaMeasure_isProbabilityMeasure
