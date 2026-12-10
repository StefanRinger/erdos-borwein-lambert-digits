import LambertDigits.Pisot.Geometry.CubeMass
import LambertDigits.Pisot.Transfer.PerturbationEntropy
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ExampleArithmeticAssembly
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # The actual averaged mismatch probability of shifted cubes

The shift measure remains the normalized Lebesgue measure on `[0,1/J)^q`.
The scalar calculation uses an integral over exactly one period of the
integer-floor crossing indicator, including the half-open endpoint convention.
-/

noncomputable section

open Finset Real Set Filter MeasureTheory
open scoped Classical Topology ENNReal

namespace LambertDigits.Pisot.Transfer

/-- Crossing an integer grid boundary during a displacement `d`. -/
def floorCrossing (d t : ℝ) : ℝ := if ⌊t + d⌋ = ⌊t⌋ then 0 else 1

theorem measurable_floorCrossing (d : ℝ) : Measurable (floorCrossing d) := by
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_eq_fun (Int.measurable_floor.comp (measurable_id.add_const d))
    Int.measurable_floor

theorem floorCrossing_nonneg (d t : ℝ) : 0 ≤ floorCrossing d t := by
  unfold floorCrossing
  split_ifs <;> norm_num

theorem floorCrossing_le_one (d t : ℝ) : floorCrossing d t ≤ 1 := by
  unfold floorCrossing
  split_ifs <;> norm_num

theorem floorCrossing_periodic (d : ℝ) : Function.Periodic (floorCrossing d) 1 := by
  intro t
  simp only [floorCrossing, show t + 1 + d = (t + d) + 1 by ring,
    Int.floor_add_one, add_left_inj]

theorem floorCrossing_intervalIntegrable (d a b : ℝ) :
    IntervalIntegrable (floorCrossing d) volume a b := by
  apply (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b).mono_fun'
    (measurable_floorCrossing d).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by
    change ‖floorCrossing d t‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (floorCrossing_nonneg d t)]
    exact floorCrossing_le_one d t)

/-- The exact unit-period integral; no endpoint of a half-open cell is discarded algebraically. -/
theorem integral_floorCrossing_unit {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    (∫ t in (0 : ℝ)..1, floorCrossing d t) = d := by
  have hleft : (∫ t in (0 : ℝ)..(1 - d), floorCrossing d t) = 0 := by
    calc
      _ = ∫ _t in (0 : ℝ)..(1 - d), (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
        intro t ht
        rcases ht with ⟨hta, htb⟩
        have ht0 : ⌊t⌋ = (0 : ℤ) := Int.floor_eq_zero_iff.mpr ⟨hta.le, by linarith⟩
        have htd0 : ⌊t + d⌋ = (0 : ℤ) :=
          Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
        simp only [floorCrossing, ht0, htd0, ↓reduceIte]
      _ = 0 := by simp
  have hright : (∫ t in (1 - d)..(1 : ℝ), floorCrossing d t) = d := by
    calc
      _ = ∫ _t in (1 - d)..(1 : ℝ), (1 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
        intro t ht
        rcases ht with ⟨hta, htb⟩
        have ht0 : ⌊t⌋ = (0 : ℤ) :=
          Int.floor_eq_zero_iff.mpr ⟨by linarith, htb⟩
        have htd : (1 : ℤ) ≤ ⌊t + d⌋ := Int.le_floor.mpr (by norm_num; linarith)
        have hne : ⌊t + d⌋ ≠ ⌊t⌋ := by rw [ht0]; omega
        simp only [floorCrossing, hne, ↓reduceIte]
      _ = d := by simp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (floorCrossing_intervalIntegrable d 0 (1 - d))
    (floorCrossing_intervalIntegrable d (1 - d) 1), hleft, hright, zero_add]

/-- Equal fine-grid floors have equal cube labels after quotienting by the integer lattice. -/
theorem mismatch_cubeCoordinate_eq_of_scaled_floor_eq {J : ℕ} (hJ : 0 < J)
    (θ x y : ℝ) (h : ⌊(J : ℝ) * (x - θ)⌋ = ⌊(J : ℝ) * (y - θ)⌋) :
    LambertDigits.Pisot.Geometry.cubeCoordinate J hJ θ (x : UnitAddCircle) =
      LambertDigits.Pisot.Geometry.cubeCoordinate J hJ θ (y : UnitAddCircle) := by
  have hbase : ⌊x - θ⌋ = ⌊y - θ⌋ := by
    rw [← Int.natCast_mul_floor_div_cancel hJ.ne' (x - θ),
      ← Int.natCast_mul_floor_div_cancel hJ.ne' (y - θ), h]
  have hfract (a : ℝ) :
      ⌊(J : ℝ) * Int.fract a⌋ = ⌊(J : ℝ) * a⌋ - (J : ℤ) * ⌊a⌋ := by
    have heq : (J : ℝ) * Int.fract a = (J : ℝ) * a - ((J : ℤ) * ⌊a⌋ : ℤ) := by
      simp only [Int.fract, Int.cast_mul, Int.cast_natCast]
      ring
    rw [heq, Int.floor_sub_intCast]
  apply Fin.ext
  change ⌊(J : ℝ) * LambertDigits.Digits.Laws.circleRep
      ((x : UnitAddCircle) - (θ : UnitAddCircle))⌋₊ =
    ⌊(J : ℝ) * LambertDigits.Digits.Laws.circleRep
      ((y : UnitAddCircle) - (θ : UnitAddCircle))⌋₊
  rw [← AddCircle.coe_sub, ← AddCircle.coe_sub,
    LambertDigits.Digits.Laws.circleRep_coe, LambertDigits.Digits.Laws.circleRep_coe,
    ← Int.floor_toNat, ← Int.floor_toNat, hfract, hfract, h, hbase]

/-- The exact one-coordinate marginal of the shift box. -/
def scalarShiftMeasure (J : ℕ) : Measure ℝ :=
  ENNReal.ofReal (J : ℝ) • volume.restrict (Set.Ico (0 : ℝ) (1 / (J : ℝ)))

theorem scalarShiftMeasure_isProbabilityMeasure {J : ℕ} (hJ : 0 < J) :
    IsProbabilityMeasure (scalarShiftMeasure J) := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  constructor
  simp only [scalarShiftMeasure, Measure.smul_apply, Measure.restrict_apply_univ,
    smul_eq_mul, Real.volume_Ico, sub_zero]
  rw [← ENNReal.ofReal_mul hJr.le, mul_one_div_cancel hJr.ne', ENNReal.ofReal_one]

theorem cubeThetaMeasure_map_coordinate {q J : ℕ} (hJ : 0 < J) (i : Fin q) :
    (LambertDigits.Pisot.Geometry.cubeThetaMeasure q J).map (fun θ => θ.val i) = scalarShiftMeasure J := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hLr : 0 < 1 / (J : ℝ) := one_div_pos.mpr hJr
  let L : ℝ≥0∞ := ENNReal.ofReal (1 / (J : ℝ))
  have hL0 : L ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hLr)
  have hLt : L ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq : 1 ≤ q := by have := i.isLt; omega
  have hpow : L ^ q = L ^ (q - 1) * L := by
    calc
      L ^ q = L ^ (q - 1 + 1) := by congr 1; omega
      _ = _ := pow_succ _ _
  have hfactor : (L ^ q)⁻¹ * L ^ (q - 1) = ENNReal.ofReal (J : ℝ) := by
    rw [hpow, ENNReal.mul_inv (Or.inl (pow_ne_zero _ hL0)) (Or.inl (ENNReal.pow_ne_top hLt))]
    calc
      (L ^ (q - 1))⁻¹ * L⁻¹ * L ^ (q - 1) =
          ((L ^ (q - 1))⁻¹ * L ^ (q - 1)) * L⁻¹ := by ac_rfl
      _ = L⁻¹ := by rw [ENNReal.inv_mul_cancel (pow_ne_zero _ hL0) (ENNReal.pow_ne_top hLt), one_mul]
      _ = ENNReal.ofReal (J : ℝ) := by
        dsimp [L]
        rw [← ENNReal.ofReal_inv_of_pos hLr]
        congr 1
        field_simp
  have hmap : (LambertDigits.Pisot.Geometry.cubeThetaMeasure q J).map (fun θ => θ.val i) =
      ((LambertDigits.Pisot.Geometry.cubeThetaMeasure q J).map
        (Subtype.val : LambertDigits.Pisot.Geometry.CubeTheta q J → Fin q → ℝ)).map (Function.eval i) := by
    rw [Measure.map_map (measurable_pi_apply i) measurable_subtype_coe]
    rfl
  rw [hmap, LambertDigits.Pisot.Geometry.cubeThetaMeasure_map, Measure.map_smul _ (measurable_pi_apply i).aemeasurable]
  have hrestrict : (volume : Measure (Fin q → ℝ)).restrict (LambertDigits.Pisot.Geometry.cubeShiftBox q J) =
      Measure.pi (fun _ : Fin q => volume.restrict (Set.Ico (0 : ℝ) (1 / (J : ℝ)))) := by
    exact Measure.restrict_pi_pi (fun _ : Fin q => (volume : Measure ℝ))
      (fun _ => Set.Ico (0 : ℝ) (1 / (J : ℝ)))
  rw [hrestrict, Measure.pi_map_eval, smul_smul]
  have hmass : volume (LambertDigits.Pisot.Geometry.cubeShiftBox q J) = L ^ q := by
    rw [LambertDigits.Pisot.Geometry.cubeShiftBox_volume, ENNReal.ofReal_pow hLr.le]
  have hprod : (∏ j ∈ (Finset.univ : Finset (Fin q)).erase i,
      (volume.restrict (Set.Ico (0 : ℝ) (1 / (J : ℝ)))) Set.univ) = L ^ (q - 1) := by
    simp only [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, L]
  rw [hmass, hprod, hfactor]
  rfl

/-- Integrating a scalar function against the one-coordinate law is the normalized
Lebesgue integral on the literal fundamental interval. -/
theorem scalarShiftMeasure_integral {J : ℕ} (hJ : 0 < J) (f : ℝ → ℝ) :
    (∫ θ, f θ ∂scalarShiftMeasure J) =
      (J : ℝ) * ∫ θ in (0 : ℝ)..(1 / (J : ℝ)), f θ := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [scalarShiftMeasure, integral_smul_measure, ENNReal.toReal_ofReal hJr.le,
    intervalIntegral.integral_of_le (le_of_lt (one_div_pos.mpr hJr)),
    integral_Ico_eq_integral_Ioc, smul_eq_mul]

/-- Every positive fine-grid displacement crosses a proportion exactly equal
to its length, as long as that displacement is at most one grid spacing. -/
theorem integral_scaled_floorCrossing {J : ℕ} (hJ : 0 < J) (x : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδJ : (J : ℝ) * δ ≤ 1) :
    (∫ θ, floorCrossing ((J : ℝ) * δ) ((J : ℝ) * (x - θ))
      ∂scalarShiftMeasure J) = (J : ℝ) * δ := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [scalarShiftMeasure_integral hJ]
  have harg (θ : ℝ) : (J : ℝ) * (x - θ) = -(J : ℝ) * θ + (J : ℝ) * x := by ring
  simp_rw [harg]
  rw [intervalIntegral.integral_comp_mul_add _ (neg_ne_zero.mpr hJr.ne')]
  have hlo : -(J : ℝ) * 0 + (J : ℝ) * x = (J : ℝ) * x := by ring
  have hhi : -(J : ℝ) * (1 / (J : ℝ)) + (J : ℝ) * x = (J : ℝ) * x - 1 := by
    field_simp
    ring
  rw [hlo, hhi, intervalIntegral.integral_symm]
  have hp := (floorCrossing_periodic ((J : ℝ) * δ)).intervalIntegral_add_eq
    ((J : ℝ) * x - 1) 0
  simp only [sub_add_cancel, zero_add] at hp
  rw [hp, integral_floorCrossing_unit (mul_nonneg hJr.le hδ) hδJ]
  simp only [smul_eq_mul, inv_neg, neg_mul_neg]
  field_simp

/-- The literal scalar cube-label disagreement indicator. -/
def scalarCubeMismatch (J : ℕ) (hJ : 0 < J) (x y θ : ℝ) : ℝ :=
  if LambertDigits.Pisot.Geometry.cubeCoordinate J hJ θ (x : UnitAddCircle) =
    LambertDigits.Pisot.Geometry.cubeCoordinate J hJ θ (y : UnitAddCircle) then 0 else 1

theorem scalarCubeMismatch_nonneg (J : ℕ) (hJ : 0 < J) (x y θ : ℝ) :
    0 ≤ scalarCubeMismatch J hJ x y θ := by
  unfold scalarCubeMismatch
  split_ifs <;> norm_num

theorem scalarCubeMismatch_le_one (J : ℕ) (hJ : 0 < J) (x y θ : ℝ) :
    scalarCubeMismatch J hJ x y θ ≤ 1 := by
  unfold scalarCubeMismatch
  split_ifs <;> norm_num

theorem scalarCubeMismatch_comm (J : ℕ) (hJ : 0 < J) (x y : ℝ) :
    scalarCubeMismatch J hJ x y = scalarCubeMismatch J hJ y x := by
  funext θ
  simp only [scalarCubeMismatch, eq_comm]

theorem measurable_scalarCubeMismatch (J : ℕ) (hJ : 0 < J) (x y : ℝ) :
    Measurable (scalarCubeMismatch J hJ x y) := by
  apply Measurable.ite _ measurable_const measurable_const
  apply measurableSet_eq_fun
  · exact Measurable.comp
      (g := fun z : ℝ × UnitAddCircle => LambertDigits.Pisot.Geometry.cubeCoordinate J hJ z.1 z.2)
      (f := fun θ : ℝ => (θ, (x : UnitAddCircle)))
      (LambertDigits.Pisot.Geometry.measurable_cubeCoordinate J hJ) (measurable_id.prodMk measurable_const)
  · exact Measurable.comp
      (g := fun z : ℝ × UnitAddCircle => LambertDigits.Pisot.Geometry.cubeCoordinate J hJ z.1 z.2)
      (f := fun θ : ℝ => (θ, (y : UnitAddCircle)))
      (LambertDigits.Pisot.Geometry.measurable_cubeCoordinate J hJ) (measurable_id.prodMk measurable_const)

theorem integrable_scalarCubeMismatch (J : ℕ) (hJ : 0 < J) (x y : ℝ) :
    Integrable (scalarCubeMismatch J hJ x y) (scalarShiftMeasure J) := by
  letI := scalarShiftMeasure_isProbabilityMeasure hJ
  apply (integrable_const (μ := scalarShiftMeasure J) (1 : ℝ)).mono'
    (measurable_scalarCubeMismatch J hJ x y).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun θ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (scalarCubeMismatch_nonneg J hJ x y θ)]
    exact scalarCubeMismatch_le_one J hJ x y θ)

theorem scalarCubeMismatch_le_floorCrossing (J : ℕ) (hJ : 0 < J) (x δ θ : ℝ) :
    scalarCubeMismatch J hJ x (x + δ) θ ≤
      floorCrossing ((J : ℝ) * δ) ((J : ℝ) * (x - θ)) := by
  by_cases hsame : LambertDigits.Pisot.Geometry.cubeCoordinate J hJ θ (x : UnitAddCircle) =
      LambertDigits.Pisot.Geometry.cubeCoordinate J hJ θ ((x + δ : ℝ) : UnitAddCircle)
  · simpa only [scalarCubeMismatch, hsame, ↓reduceIte] using
      floorCrossing_nonneg ((J : ℝ) * δ) ((J : ℝ) * (x - θ))
  · have hfloor : ⌊(J : ℝ) * (x - θ)⌋ ≠ ⌊(J : ℝ) * (x + δ - θ)⌋ :=
      fun h => hsame (mismatch_cubeCoordinate_eq_of_scaled_floor_eq hJ θ x (x + δ) h)
    have harg : (J : ℝ) * (x - θ) + (J : ℝ) * δ = (J : ℝ) * (x + δ - θ) := by ring
    simp only [scalarCubeMismatch, hsame, ↓reduceIte, floorCrossing, harg, Ne.symm hfloor]
    exact le_rfl

theorem integral_scalarCubeMismatch_le_one (J : ℕ) (hJ : 0 < J) (x y : ℝ) :
    (∫ θ, scalarCubeMismatch J hJ x y θ ∂scalarShiftMeasure J) ≤ 1 := by
  letI := scalarShiftMeasure_isProbabilityMeasure hJ
  have h := integral_mono (integrable_scalarCubeMismatch J hJ x y)
    (integrable_const (μ := scalarShiftMeasure J) (1 : ℝ))
    (scalarCubeMismatch_le_one J hJ x y)
  simpa using h

theorem integral_scalarCubeMismatch_le_of_nonneg (J : ℕ) (hJ : 0 < J)
    (x : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ θ, scalarCubeMismatch J hJ x (x + δ) θ ∂scalarShiftMeasure J) ≤ (J : ℝ) * δ := by
  by_cases hδJ : (J : ℝ) * δ ≤ 1
  · letI := scalarShiftMeasure_isProbabilityMeasure hJ
    have hm : Measurable (fun θ : ℝ =>
        floorCrossing ((J : ℝ) * δ) ((J : ℝ) * (x - θ))) :=
      (measurable_floorCrossing _).comp (measurable_const.mul (measurable_const.sub measurable_id))
    have hi : Integrable (fun θ : ℝ =>
        floorCrossing ((J : ℝ) * δ) ((J : ℝ) * (x - θ))) (scalarShiftMeasure J) := by
      apply (integrable_const (μ := scalarShiftMeasure J) (1 : ℝ)).mono' hm.aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (floorCrossing_nonneg _ _)]
        exact floorCrossing_le_one _ _)
    exact (integral_mono (integrable_scalarCubeMismatch J hJ x (x + δ)) hi
      (scalarCubeMismatch_le_floorCrossing J hJ x δ)).trans_eq
      (integral_scaled_floorCrossing hJ x hδ hδJ)
  · exact (integral_scalarCubeMismatch_le_one J hJ x (x + δ)).trans (le_of_not_ge hδJ)

/-- Exact grid-spacing constant `J`, including either sign and arbitrary large displacements. -/
theorem integral_scalarCubeMismatch_le_abs (J : ℕ) (hJ : 0 < J) (x δ : ℝ) :
    (∫ θ, scalarCubeMismatch J hJ x (x + δ) θ ∂scalarShiftMeasure J) ≤ (J : ℝ) * |δ| := by
  rcases le_total 0 δ with hδ | hδ
  · simpa only [abs_of_nonneg hδ] using integral_scalarCubeMismatch_le_of_nonneg J hJ x hδ
  · have h := integral_scalarCubeMismatch_le_of_nonneg J hJ (x + δ) (neg_nonneg.mpr hδ)
    simpa only [add_neg_cancel_right, scalarCubeMismatch_comm J hJ (x + δ) x,
      abs_of_nonpos hδ] using h

/-- Transport of the one-dimensional mismatch to an actual coordinate of the
normalized `q`-dimensional shift box. -/
theorem integral_scalarCubeMismatch_coordinate {q J : ℕ} (hJ : 0 < J)
    (i : Fin q) (x y : ℝ) :
    (∫ θ : LambertDigits.Pisot.Geometry.CubeTheta q J, scalarCubeMismatch J hJ x y (θ.val i)
      ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) =
      ∫ t, scalarCubeMismatch J hJ x y t ∂scalarShiftMeasure J := by
  rw [← cubeThetaMeasure_map_coordinate hJ i]
  exact (integral_map_of_stronglyMeasurable
    ((measurable_pi_apply i).comp measurable_subtype_coe)
    (measurable_scalarCubeMismatch J hJ x y).stronglyMeasurable).symm

/-- The literal cube-label disagreement, with no replacement shift space. -/
def cubeMismatch {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (x y : Fin q → ℝ) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) : ℝ :=
  if LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient x) =
    LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient y) then 0 else 1

theorem cubeMismatch_nonneg {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (x y : Fin q → ℝ) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) :
    0 ≤ cubeMismatch J hJ x y θ := by
  unfold cubeMismatch
  split_ifs <;> norm_num

theorem cubeMismatch_le_one {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (x y : Fin q → ℝ) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) :
    cubeMismatch J hJ x y θ ≤ 1 := by
  unfold cubeMismatch
  split_ifs <;> norm_num

theorem measurable_cubeMismatch {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (x y : Fin q → ℝ) : Measurable (cubeMismatch J hJ x y) := by
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_eq_fun
    ((LambertDigits.Pisot.Geometry.measurable_cubeLabel_theta J hJ _).comp measurable_subtype_coe)
    ((LambertDigits.Pisot.Geometry.measurable_cubeLabel_theta J hJ _).comp measurable_subtype_coe)

theorem integrable_cubeMismatch {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (x y : Fin q → ℝ) :
    Integrable (cubeMismatch J hJ x y) (LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) := by
  letI := LambertDigits.Pisot.Geometry.cubeThetaMeasure_isProbabilityMeasure q hJ
  apply (integrable_const (μ := LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) (1 : ℝ)).mono'
    (measurable_cubeMismatch J hJ x y).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun θ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (cubeMismatch_nonneg J hJ x y θ)]
    exact cubeMismatch_le_one J hJ x y θ)

theorem cubeMismatch_le_sum_coordinate {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (x y : Fin q → ℝ) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) :
    cubeMismatch J hJ x y θ ≤
      ∑ i : Fin q, scalarCubeMismatch J hJ (x i) (y i) (θ.val i) := by
  by_cases h : LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient x) =
      LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient y)
  · simp only [cubeMismatch, h, ↓reduceIte]
    exact Finset.sum_nonneg (fun i _ => scalarCubeMismatch_nonneg J hJ _ _ _)
  · have hne : ¬ ∀ i, LambertDigits.Pisot.Geometry.cubeCoordinate J hJ (θ.val i) (x i : UnitAddCircle) =
        LambertDigits.Pisot.Geometry.cubeCoordinate J hJ (θ.val i) (y i : UnitAddCircle) := by
      intro hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := not_forall.mp hne
    calc
      cubeMismatch J hJ x y θ = 1 := by simp only [cubeMismatch, h, ↓reduceIte]
      _ = scalarCubeMismatch J hJ (x i) (y i) (θ.val i) := by
        simp only [scalarCubeMismatch, hi, ↓reduceIte]
      _ ≤ _ := Finset.single_le_sum
        (fun j _ => scalarCubeMismatch_nonneg J hJ _ _ _) (Finset.mem_univ i)

theorem integrable_scalarCubeMismatch_coordinate {q J : ℕ} (hJ : 0 < J)
    (i : Fin q) (x y : ℝ) :
    Integrable (fun θ : LambertDigits.Pisot.Geometry.CubeTheta q J => scalarCubeMismatch J hJ x y (θ.val i))
      (LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) := by
  letI := LambertDigits.Pisot.Geometry.cubeThetaMeasure_isProbabilityMeasure q hJ
  apply (integrable_const (μ := LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) (1 : ℝ)).mono'
    ((measurable_scalarCubeMismatch J hJ x y).comp
      ((measurable_pi_apply i).comp measurable_subtype_coe)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun θ => by
    change ‖scalarCubeMismatch J hJ x y (θ.val i)‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (scalarCubeMismatch_nonneg J hJ x y (θ.val i))]
    exact scalarCubeMismatch_le_one J hJ x y (θ.val i))

/-- The shift-averaged mismatch is at most one. -/
theorem integral_cubeMismatch_le_one {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (x y : Fin q → ℝ) :
    (∫ θ, cubeMismatch J hJ x y θ ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤ 1 := by
  letI := LambertDigits.Pisot.Geometry.cubeThetaMeasure_isProbabilityMeasure q hJ
  have h := integral_mono (integrable_cubeMismatch J hJ x y)
    (integrable_const (μ := LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) (1 : ℝ))
    (cubeMismatch_le_one J hJ x y)
  simpa using h

/-- Sharp grid constant `J` times the coordinate `ℓ¹` displacement. -/
theorem integral_cubeMismatch_le_l1 {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (x δ : Fin q → ℝ) :
    (∫ θ, cubeMismatch J hJ x (x + δ) θ ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
      (J : ℝ) * ∑ i : Fin q, |δ i| := by
  calc
    _ ≤ ∫ θ, ∑ i : Fin q, scalarCubeMismatch J hJ (x i) ((x + δ) i) (θ.val i)
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J := by
      exact integral_mono (integrable_cubeMismatch J hJ x (x + δ))
        (integrable_finsetSum _ (fun i _ => integrable_scalarCubeMismatch_coordinate hJ i _ _))
        (cubeMismatch_le_sum_coordinate J hJ x (x + δ))
    _ = ∑ i : Fin q, ∫ θ, scalarCubeMismatch J hJ (x i) ((x + δ) i) (θ.val i)
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J :=
      integral_finsetSum _ (fun i _ => integrable_scalarCubeMismatch_coordinate hJ i _ _)
    _ ≤ ∑ i : Fin q, (J : ℝ) * |δ i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_scalarCubeMismatch_coordinate hJ i]
      exact integral_scalarCubeMismatch_le_abs J hJ (x i) (δ i)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- The combined mismatch bound needed for fractional-moment truncations. -/
theorem integral_cubeMismatch_le_min {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (x δ : Fin q → ℝ) :
    (∫ θ, cubeMismatch J hJ x (x + δ) θ ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
      min 1 ((J : ℝ) * ∑ i : Fin q, |δ i|) :=
  le_min (integral_cubeMismatch_le_one J hJ x (x + δ))
    (integral_cubeMismatch_le_l1 J hJ x δ)

/-- Converting a geometric mismatch bound to an arbitrary moment of order in `[0,1]`. -/
theorem min_one_le_rpow {t η : ℝ} (ht : 0 ≤ t) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    min 1 t ≤ t ^ η := by
  by_cases ht1 : t ≤ 1
  · rw [min_eq_right ht1]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' ht ht1 hη hη1
  · rw [min_eq_left (le_of_not_ge ht1)]
    exact Real.one_le_rpow (le_of_not_ge ht1) hη

theorem integral_cubeMismatch_le_moment {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (x δ : Fin q → ℝ) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    (∫ θ, cubeMismatch J hJ x (x + δ) θ ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
      (J : ℝ) ^ η * (∑ i : Fin q, |δ i|) ^ η := by
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hsum : 0 ≤ ∑ i : Fin q, |δ i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have h := (integral_cubeMismatch_le_min J hJ x δ).trans
    (min_one_le_rpow (mul_nonneg hJ0 hsum) hη hη1)
  simpa only [Real.mul_rpow hJ0 hsum] using h

/-- Finite-source Fubini for the actual joint cube observations. The source weights
are the original sample weights, and the outer measure is the cube-shift measure.
-/
theorem integral_sampleMismatch_cube_eq {Ω : Type*} {q : ℕ}
    (J : ℕ) (hJ : 0 < J) (S : LambertDigits.Averages.Sample Ω)
    (x y : Ω → Fin q → ℝ) :
    (∫ θ : LambertDigits.Pisot.Geometry.CubeTheta q J,
      sampleMismatch S
        (fun ω => LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x ω)))
        (fun ω => LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (y ω)))
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) =
      ∑ ω ∈ S.s, S.w ω *
        ∫ θ, cubeMismatch J hJ (x ω) (y ω) θ ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J := by
  have heq (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) :
      sampleMismatch S
        (fun ω => LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x ω)))
        (fun ω => LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (y ω))) =
      ∑ ω ∈ S.s, S.w ω * cubeMismatch J hJ (x ω) (y ω) θ := by
    unfold sampleMismatch
    apply Finset.sum_congr rfl
    intro ω _
    unfold cubeMismatch
    split_ifs <;> simp
  simp_rw [heq]
  rw [integral_finsetSum _ (fun ω _ =>
    (integrable_cubeMismatch J hJ (x ω) (y ω)).const_mul (S.w ω))]
  apply Finset.sum_congr rfl
  intro ω _
  exact integral_const_mul _ _

theorem integral_sampleMismatch_cube_le_moment {Ω : Type*} {q : ℕ}
    (J : ℕ) (hJ : 0 < J) (S : LambertDigits.Averages.Sample Ω)
    (x δ : Ω → Fin q → ℝ) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    (∫ θ : LambertDigits.Pisot.Geometry.CubeTheta q J,
      sampleMismatch S
        (fun ω => LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x ω)))
        (fun ω => LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x ω + δ ω)))
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
      (J : ℝ) ^ η * ∑ ω ∈ S.s, S.w ω * (∑ i : Fin q, |δ ω i|) ^ η := by
  rw [integral_sampleMismatch_cube_eq]
  calc
    _ ≤ ∑ ω ∈ S.s, S.w ω * ((J : ℝ) ^ η * (∑ i : Fin q, |δ ω i|) ^ η) := by
      apply Finset.sum_le_sum
      intro ω hω
      exact mul_le_mul_of_nonneg_left (integral_cubeMismatch_le_moment J hJ
        (x ω) (δ ω) hη hη1) (S.w_nonneg ω hω)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      ring

theorem integral_sampleMismatch_cube_le_l1 {Ω : Type*} {q : ℕ}
    (J : ℕ) (hJ : 0 < J) (S : LambertDigits.Averages.Sample Ω)
    (x δ : Ω → Fin q → ℝ) :
    (∫ θ : LambertDigits.Pisot.Geometry.CubeTheta q J,
      sampleMismatch S
        (fun ω => LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x ω)))
        (fun ω => LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x ω + δ ω)))
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
      (J : ℝ) * ∑ ω ∈ S.s, S.w ω * ∑ i : Fin q, |δ ω i| := by
  simpa only [Real.rpow_one] using
    integral_sampleMismatch_cube_le_moment J hJ S x δ (η := 1) zero_le_one le_rfl

theorem perturbationEntropyCost_cube (J q : ℕ) (ε : ℝ) :
    perturbationEntropyCost (J ^ q) ε =
      Real.binEntropy ε / Real.log 2 + (q : ℝ) * ε * Real.logb 2 J := by
  unfold perturbationEntropyCost
  rw [Nat.cast_pow, Real.logb_pow]
  ring

/-- (M3), simultaneously in both conditional directions, for the literal shifted
cube arrays and a fractional-moment truncation estimate on the original finite source.
The index type `κ` may in particular be the block positions `D × Fin ℓ`. -/
theorem cube_array_M3 {Ω κ : Type*} [Countable Ω] [Fintype κ] {q : ℕ}
    (J : ℕ) (hJ : 0 < J) (S : LambertDigits.Averages.Sample Ω)
    (x δ : Ω → κ → Fin q → ℝ) {η e : ℝ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hmoment : ∀ k, (∑ ω ∈ S.s, S.w ω * (∑ i : Fin q, |δ ω k i|) ^ η) ≤ e)
    (hsmall : (J : ℝ) ^ η * e ≤ 1 / 2) :
    let X : LambertDigits.Pisot.Geometry.CubeTheta q J → Ω → κ → (Fin q → Fin J) := fun θ ω k =>
      LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x ω k))
    let Y : LambertDigits.Pisot.Geometry.CubeTheta q J → Ω → κ → (Fin q → Fin J) := fun θ ω k =>
      LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x ω k + δ ω k))
    (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit (LambertDigits.Foundations.Entropy.samplesMass S) (X θ) (Y θ)
      ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
      (Fintype.card κ : ℝ) * perturbationEntropyCost (J ^ q) ((J : ℝ) ^ η * e) ∧
    (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit (LambertDigits.Foundations.Entropy.samplesMass S) (Y θ) (X θ)
      ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
      (Fintype.card κ : ℝ) * perturbationEntropyCost (J ^ q) ((J : ℝ) ^ η * e) := by
  letI : NeZero J := ⟨hJ.ne'⟩
  letI := LambertDigits.Pisot.Geometry.cubeThetaMeasure_isProbabilityMeasure q hJ
  dsimp only
  let X : LambertDigits.Pisot.Geometry.CubeTheta q J → Ω → κ → (Fin q → Fin J) := fun θ ω k =>
    LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x ω k))
  let Y : LambertDigits.Pisot.Geometry.CubeTheta q J → Ω → κ → (Fin q → Fin J) := fun θ ω k =>
    LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x ω k + δ ω k))
  have hX (ω : Ω) (k : κ) : Measurable (fun θ => X θ ω k) :=
    (LambertDigits.Pisot.Geometry.measurable_cubeLabel_theta J hJ _).comp measurable_subtype_coe
  have hY (ω : Ω) (k : κ) : Measurable (fun θ => Y θ ω k) :=
    (LambertDigits.Pisot.Geometry.measurable_cubeLabel_theta J hJ _).comp measurable_subtype_coe
  have hm (k : κ) :
      (∫ θ, sampleMismatch S (fun ω => X θ ω k) (fun ω => Y θ ω k)
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤ (J : ℝ) ^ η * e := by
    exact (integral_sampleMismatch_cube_le_moment J hJ S
      (fun ω => x ω k) (fun ω => δ ω k) hη hη1).trans
      (mul_le_mul_of_nonneg_left (hmoment k) (Real.rpow_nonneg (Nat.cast_nonneg J) η))
  have hforward := integral_conditionalEntropy_array_le
    (LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) S X Y hX hY ((J : ℝ) ^ η * e) hsmall hm
  have hreverse := integral_conditionalEntropy_array_symm_le
    (LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) S X Y hX hY ((J : ℝ) ^ η * e) hsmall hm
  simpa only [Fintype.card_fun, Fintype.card_fin] using And.intro hforward hreverse

/-- The same M3 estimate under an arbitrary coupling. Both actual arrays must
factor through the *same* arithmetic source; its exact marginal is the finite sample.
No independence or conditioning on the remainder variable is asserted. -/
theorem cube_array_M3_coupled {Ω ι κ : Type*} [Countable ι] [Fintype κ] {q : ℕ}
    (J : ℕ) (hJ : 0 < J) (S : LambertDigits.Averages.Sample ι)
    (p : Ω → ℝ) (hp : Summable p) (source : Ω → ι)
    (hsource : LambertDigits.Foundations.Entropy.imageMass p source = LambertDigits.Foundations.Entropy.samplesMass S)
    (x δ : ι → κ → Fin q → ℝ)
    (X Y : LambertDigits.Pisot.Geometry.CubeTheta q J → Ω → κ → (Fin q → Fin J))
    (hX : ∀ θ ω k, X θ ω k =
      LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x (source ω) k)))
    (hY : ∀ θ ω k, Y θ ω k =
      LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val
        (LambertDigits.Pisot.Geometry.torusQuotient (x (source ω) k + δ (source ω) k)))
    {η e : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hmoment : ∀ k, (∑ i ∈ S.s, S.w i * (∑ j : Fin q, |δ i k j|) ^ η) ≤ e)
    (hsmall : (J : ℝ) ^ η * e ≤ 1 / 2) :
    (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit p (X θ) (Y θ)
      ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
      (Fintype.card κ : ℝ) * perturbationEntropyCost (J ^ q) ((J : ℝ) ^ η * e) ∧
    (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit p (Y θ) (X θ)
      ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
      (Fintype.card κ : ℝ) * perturbationEntropyCost (J ^ q) ((J : ℝ) ^ η * e) := by
  let U : LambertDigits.Pisot.Geometry.CubeTheta q J → ι → κ → (Fin q → Fin J) := fun θ i k =>
    LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x i k))
  let V : LambertDigits.Pisot.Geometry.CubeTheta q J → ι → κ → (Fin q → Fin J) := fun θ i k =>
    LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x i k + δ i k))
  have hX' (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) : X θ = fun ω => U θ (source ω) := by
    funext ω k
    exact hX θ ω k
  have hY' (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) : Y θ = fun ω => V θ (source ω) := by
    funext ω k
    exact hY θ ω k
  have hf (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) :
      LambertDigits.Foundations.Entropy.conditionalEntropyBit p (X θ) (Y θ) =
        LambertDigits.Foundations.Entropy.conditionalEntropyBit (LambertDigits.Foundations.Entropy.samplesMass S) (U θ) (V θ) := by
    rw [hX', hY']
    exact LambertDigits.Foundations.Entropy.conditional_entropy_bit_source_law hp source S hsource (U θ) (V θ)
  have hr (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) :
      LambertDigits.Foundations.Entropy.conditionalEntropyBit p (Y θ) (X θ) =
        LambertDigits.Foundations.Entropy.conditionalEntropyBit (LambertDigits.Foundations.Entropy.samplesMass S) (V θ) (U θ) := by
    rw [hY', hX']
    exact LambertDigits.Foundations.Entropy.conditional_entropy_bit_source_law hp source S hsource (V θ) (U θ)
  have h := cube_array_M3 J hJ S x δ hη hη1 hmoment hsmall
  constructor
  · exact (integral_congr_ae (Filter.Eventually.of_forall hf)).trans_le h.1
  · exact (integral_congr_ae (Filter.Eventually.of_forall hr)).trans_le h.2

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.integral_floorCrossing_unit
#print axioms LambertDigits.Pisot.Transfer.mismatch_cubeCoordinate_eq_of_scaled_floor_eq
#print axioms LambertDigits.Pisot.Transfer.cubeThetaMeasure_map_coordinate
#print axioms LambertDigits.Pisot.Transfer.integral_scaled_floorCrossing
#print axioms LambertDigits.Pisot.Transfer.integral_scalarCubeMismatch_le_abs
#print axioms LambertDigits.Pisot.Transfer.integral_cubeMismatch_le_l1
#print axioms LambertDigits.Pisot.Transfer.integral_cubeMismatch_le_moment
#print axioms LambertDigits.Pisot.Transfer.cube_array_M3
#print axioms LambertDigits.Pisot.Transfer.cube_array_M3_coupled
