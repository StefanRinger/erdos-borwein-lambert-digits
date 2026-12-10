import LambertDigits.Pisot.Transfer.CubeMismatch
import LambertDigits.Pisot.Transfer.CubeMassEntropy

/-!
# Averaged boundary strips of the actual shifted cubes

Endpoints `x - ε` and `x + ε` determine a boundary event. Equal scaled
floors at those endpoints force equal floors throughout the interval.
The already established periodic floor-crossing theorem gives the
averaged bound `2 J ε`.
-/

noncomputable section
open Finset Real Set Filter MeasureTheory
open scoped Classical Topology

namespace LambertDigits.Entropy

/-- The boundary event of width `ε` around a real lift, as a 0/1 function. -/
def floorBand (J : ℕ) (ε x θ : ℝ) : ℝ :=
  LambertDigits.Pisot.Transfer.floorCrossing ((J : ℝ) * (2 * ε)) ((J : ℝ) * (x - ε - θ))

theorem floorBand_nonneg (J : ℕ) (ε x θ : ℝ) : 0 ≤ floorBand J ε x θ :=
  LambertDigits.Pisot.Transfer.floorCrossing_nonneg _ _

theorem floorBand_le_one (J : ℕ) (ε x θ : ℝ) : floorBand J ε x θ ≤ 1 :=
  LambertDigits.Pisot.Transfer.floorCrossing_le_one _ _

/-- Joint measurability, also for a varying strip width. -/
theorem measurable_floorBand {Ω : Type*} [MeasurableSpace Ω]
    (J : ℕ) (ε x θ : Ω → ℝ)
    (hε : Measurable ε) (hx : Measurable x) (hθ : Measurable θ) :
    Measurable (fun ω => floorBand J (ε ω) (x ω) (θ ω)) := by
  have hbase : Measurable (fun ω => (J : ℝ) * (x ω - ε ω - θ ω)) :=
    measurable_const.mul ((hx.sub hε).sub hθ)
  have hshift : Measurable (fun ω => (J : ℝ) * (2 * ε ω)) :=
    measurable_const.mul (measurable_const.mul hε)
  unfold floorBand LambertDigits.Pisot.Transfer.floorCrossing
  exact Measurable.ite (measurableSet_eq_fun
    (Int.measurable_floor.comp (hbase.add hshift))
    (Int.measurable_floor.comp hbase)) measurable_const measurable_const

theorem integrable_floorBand (J : ℕ) (hJ : 0 < J) (ε x : ℝ) :
    Integrable (floorBand J ε x) (LambertDigits.Pisot.Transfer.scalarShiftMeasure J) := by
  letI := LambertDigits.Pisot.Transfer.scalarShiftMeasure_isProbabilityMeasure hJ
  apply (integrable_const (μ := LambertDigits.Pisot.Transfer.scalarShiftMeasure J) (1 : ℝ)).mono'
    (measurable_floorBand J (fun _ => ε) (fun _ => x) id
      measurable_const measurable_const measurable_id).aestronglyMeasurable
  exact Eventually.of_forall (fun θ => by
    change ‖floorBand J ε x θ‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (floorBand_nonneg J ε x θ)]
    exact floorBand_le_one J ε x θ)

/-- For arbitrarily large nonnegative widths, with the sharp factor `2 J`. -/
theorem integral_floorBand_le (J : ℕ) (hJ : 0 < J) (x : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∫ θ, floorBand J ε x θ ∂LambertDigits.Pisot.Transfer.scalarShiftMeasure J) ≤ 2 * (J : ℝ) * ε := by
  by_cases hsmall : (J : ℝ) * (2 * ε) ≤ 1
  · have h := LambertDigits.Pisot.Transfer.integral_scaled_floorCrossing hJ (x - ε)
      (show 0 ≤ 2 * ε by positivity) hsmall
    change (∫ θ, floorBand J ε x θ ∂LambertDigits.Pisot.Transfer.scalarShiftMeasure J) =
      (J : ℝ) * (2 * ε) at h
    rw [h]
    nlinarith
  · letI := LambertDigits.Pisot.Transfer.scalarShiftMeasure_isProbabilityMeasure hJ
    have h := integral_mono (integrable_floorBand J hJ ε x)
      (integrable_const (μ := LambertDigits.Pisot.Transfer.scalarShiftMeasure J) (1 : ℝ))
      (floorBand_le_one J ε x)
    have hone : (∫ θ, floorBand J ε x θ ∂LambertDigits.Pisot.Transfer.scalarShiftMeasure J) ≤ 1 := by
      simpa using h
    exact hone.trans (by linarith)

/-- Two distinct cube labels in the ε interval force the boundary event.
Half-open endpoints are explicitly tracked by the floors. -/
theorem floorBand_eq_one_of_cubeCoordinate_ne (J : ℕ) (hJ : 0 < J)
    (ε x y θ : ℝ) (hε : 0 ≤ ε) (hxy : |y - x| ≤ ε)
    (hne : LambertDigits.Pisot.Geometry.cubeCoordinate J hJ θ (x : UnitAddCircle) ≠
      LambertDigits.Pisot.Geometry.cubeCoordinate J hJ θ (y : UnitAddCircle)) :
    floorBand J ε x θ = 1 := by
  have hJr : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hlo : x - ε ≤ y := by linarith [(abs_le.mp hxy).1]
  have hhi : y ≤ x + ε := by linarith [(abs_le.mp hxy).2]
  have hLoX := Int.floor_mono
    (mul_le_mul_of_nonneg_left (show x - ε - θ ≤ x - θ by linarith) hJr)
  have hXHi := Int.floor_mono
    (mul_le_mul_of_nonneg_left (show x - θ ≤ x + ε - θ by linarith) hJr)
  have hLoY := Int.floor_mono
    (mul_le_mul_of_nonneg_left (show x - ε - θ ≤ y - θ by linarith) hJr)
  have hYHi := Int.floor_mono
    (mul_le_mul_of_nonneg_left (show y - θ ≤ x + ε - θ by linarith) hJr)
  have harg : (J : ℝ) * (x - ε - θ) + (J : ℝ) * (2 * ε) =
      (J : ℝ) * (x + ε - θ) := by ring
  have hfloor : ⌊(J : ℝ) * (x + ε - θ)⌋ ≠ ⌊(J : ℝ) * (x - ε - θ)⌋ := by
    intro he
    have hx : ⌊(J : ℝ) * (x - θ)⌋ = ⌊(J : ℝ) * (x - ε - θ)⌋ := by
      exact le_antisymm (hXHi.trans_eq he) hLoX
    have hy : ⌊(J : ℝ) * (y - θ)⌋ = ⌊(J : ℝ) * (x - ε - θ)⌋ := by
      exact le_antisymm (hYHi.trans_eq he) hLoY
    exact hne (LambertDigits.Pisot.Transfer.mismatch_cubeCoordinate_eq_of_scaled_floor_eq hJ θ x y
      (hx.trans hy.symm))
  simp only [floorBand, LambertDigits.Pisot.Transfer.floorCrossing, harg, if_neg hfloor]

/-- The sum of coordinate boundary indicators in the actual cube-placement space. -/
def cubeBand {q : ℕ} (J : ℕ) (ε : ℝ) (x : Fin q → ℝ)
    (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) : ℝ :=
  ∑ i, floorBand J ε (x i) (θ.val i)

theorem cubeBand_nonneg {q : ℕ} (J : ℕ) (ε : ℝ) (x : Fin q → ℝ)
    (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) : 0 ≤ cubeBand J ε x θ :=
  sum_nonneg (fun i _ => floorBand_nonneg J ε (x i) (θ.val i))

theorem cubeBand_le_dimension {q : ℕ} (J : ℕ) (ε : ℝ) (x : Fin q → ℝ)
    (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) : cubeBand J ε x θ ≤ q := by
  calc
    _ ≤ ∑ i : Fin q, (1 : ℝ) :=
      sum_le_sum (fun i _ => floorBand_le_one J ε (x i) (θ.val i))
    _ = q := by simp

theorem measurable_cubeBand {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}
    (J : ℕ) (ε : Ω → ℝ) (x : Ω → Fin q → ℝ)
    (θ : Ω → LambertDigits.Pisot.Geometry.CubeTheta q J)
    (hε : Measurable ε) (hx : Measurable x) (hθ : Measurable θ) :
    Measurable (fun ω => cubeBand J (ε ω) (x ω) (θ ω)) := by
  unfold cubeBand
  apply Finset.measurable_sum
  intro i _
  exact measurable_floorBand J ε (fun ω => x ω i) (fun ω => (θ ω).val i) hε
    ((measurable_pi_apply i).comp hx)
    ((measurable_pi_apply i).comp (measurable_subtype_coe.comp hθ))

theorem integrable_floorBand_coordinate {q J : ℕ} (hJ : 0 < J)
    (ε x : ℝ) (i : Fin q) :
    Integrable (fun θ : LambertDigits.Pisot.Geometry.CubeTheta q J => floorBand J ε x (θ.val i))
      (LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) := by
  letI := LambertDigits.Pisot.Geometry.cubeThetaMeasure_isProbabilityMeasure q hJ
  apply (integrable_const (μ := LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) (1 : ℝ)).mono'
    (measurable_floorBand J (fun _ => ε) (fun _ => x) (fun θ => θ.val i)
      measurable_const measurable_const
      ((measurable_pi_apply i).comp measurable_subtype_coe)).aestronglyMeasurable
  exact Eventually.of_forall (fun θ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (floorBand_nonneg J ε x (θ.val i))]
    exact floorBand_le_one J ε x (θ.val i))

theorem integral_floorBand_coordinate {q J : ℕ} (hJ : 0 < J)
    (ε x : ℝ) (i : Fin q) :
    (∫ θ : LambertDigits.Pisot.Geometry.CubeTheta q J, floorBand J ε x (θ.val i)
      ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) =
      ∫ t, floorBand J ε x t ∂LambertDigits.Pisot.Transfer.scalarShiftMeasure J := by
  rw [← LambertDigits.Pisot.Transfer.cubeThetaMeasure_map_coordinate hJ i]
  exact (integral_map_of_stronglyMeasurable
    ((measurable_pi_apply i).comp measurable_subtype_coe)
    (measurable_floorBand J (fun _ => ε) (fun _ => x) id
      measurable_const measurable_const measurable_id).stronglyMeasurable).symm

/-- The averaged cube boundary costs at most `2 q J ε`, uniformly in its center. -/
theorem integral_cubeBand_le {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (x : Fin q → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (∫ θ, cubeBand J ε x θ ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
      2 * (q : ℝ) * (J : ℝ) * ε := by
  unfold cubeBand
  rw [integral_finsetSum _ (fun i _ => integrable_floorBand_coordinate hJ ε (x i) i)]
  calc
    _ ≤ ∑ i : Fin q, 2 * (J : ℝ) * ε := by
      apply sum_le_sum
      intro i _
      rw [integral_floorBand_coordinate hJ ε (x i) i]
      exact integral_floorBand_le J hJ (x i) hε
    _ = _ := by simp; ring

/-- The maximum-norm diameter bound controls every label change inside
a comparison cell, without a quotient metric or boundary conventions. -/
theorem one_le_cubeBand_of_cubeLabel_ne {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (ε : ℝ) (x y : Fin q → ℝ) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J)
    (hε : 0 ≤ ε) (hxy : ‖y - x‖ ≤ ε)
    (hne : LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient x) ≠
      LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient y)) :
    1 ≤ cubeBand J ε x θ := by
  have hnot : ¬∀ i, LambertDigits.Pisot.Geometry.cubeCoordinate J hJ (θ.val i) (x i : UnitAddCircle) =
      LambertDigits.Pisot.Geometry.cubeCoordinate J hJ (θ.val i) (y i : UnitAddCircle) := by
    exact fun hall => hne (funext hall)
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  have habs : |y i - x i| ≤ ε := by
    calc
      |y i - x i| = ‖(y - x) i‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖y - x‖ := norm_le_pi_norm (y - x) i
      _ ≤ ε := hxy
  have hband := floorBand_eq_one_of_cubeCoordinate_ne J hJ ε (x i) (y i)
    (θ.val i) hε habs hi
  calc
    1 = floorBand J ε (x i) (θ.val i) := hband.symm
    _ ≤ cubeBand J ε x θ :=
      single_le_sum (fun j _ => floorBand_nonneg J ε (x j) (θ.val j)) (mem_univ i)

/-- The elementary Markov step for the later boundary indicator. -/
theorem measureReal_one_le_le_integral_of_nonneg
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hi : Integrable f μ) :
    μ.real {x | 1 ≤ f x} ≤ ∫ x, f x ∂μ := by
  have hE : MeasurableSet {x | 1 ≤ f x} := measurableSet_le measurable_const hm
  rw [← integral_indicator_one hE]
  apply integral_mono ((integrable_const (1 : ℝ)).indicator hE) hi
  intro x
  by_cases hx : 1 ≤ f x
  · simpa [Set.indicator_apply, hx] using hx
  · simpa [Set.indicator_apply, hx] using h0 x

/-- Fubini for an arbitrary measurable center, including `A^k` applied
to a real lift depending on the comparison cell. The bound is independent
of the underlying probability measure. -/
theorem integral_cubeBand_exceptionMass_le
    {X : Type*} [MeasurableSpace X] {q : ℕ}
    (ν : ProbabilityMeasure X) (J : ℕ) (hJ : 0 < J)
    (x : X → Fin q → ℝ) (hx : Measurable x) {ε : ℝ} (hε : 0 ≤ ε) :
    (∫ θ : LambertDigits.Pisot.Geometry.CubeTheta q J,
      (ν : Measure X).real {z | 1 ≤ cubeBand J ε (x z) θ}
      ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤ 2 * (q : ℝ) * (J : ℝ) * ε := by
  letI := LambertDigits.Pisot.Geometry.cubeThetaMeasure_isProbabilityMeasure q hJ
  let μ := LambertDigits.Pisot.Geometry.cubeThetaMeasure q J
  let B : LambertDigits.Pisot.Geometry.CubeTheta q J × X → ℝ := fun p => cubeBand J ε (x p.2) p.1
  have hB : Measurable B := by
    dsimp only [B]
    exact measurable_cubeBand (Ω := LambertDigits.Pisot.Geometry.CubeTheta q J × X) (q := q)
      J (fun _ => ε) (fun p => x p.2) Prod.fst measurable_const
      (hx.comp measurable_snd) measurable_fst
  have hBi : Integrable B (μ.prod (ν : Measure X)) :=
    LambertDigits.Foundations.Entropy.integrable_of_measurable_nonneg_le_const _ B hB q
      (fun p => cubeBand_nonneg J ε (x p.2) p.1)
      (fun p => cubeBand_le_dimension J ε (x p.2) p.1)
  have hEs : MeasurableSet {p : LambertDigits.Pisot.Geometry.CubeTheta q J × X | 1 ≤ B p} :=
    measurableSet_le measurable_const hB
  have hEm : Measurable (fun θ : LambertDigits.Pisot.Geometry.CubeTheta q J =>
      (ν : Measure X).real {z | 1 ≤ B (θ, z)}) :=
    (measurable_measure_prodMk_left (ν := (ν : Measure X)) hEs).ennreal_toReal
  have hEi : Integrable (fun θ : LambertDigits.Pisot.Geometry.CubeTheta q J =>
      (ν : Measure X).real {z | 1 ≤ B (θ, z)}) μ :=
    LambertDigits.Foundations.Entropy.integrable_of_measurable_nonneg_le_const _ _ hEm 1
      (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
  have hsection (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) :
      Integrable (fun z => B (θ, z)) (ν : Measure X) :=
    LambertDigits.Foundations.Entropy.integrable_of_measurable_nonneg_le_const _ _
      (hB.comp (measurable_const.prodMk measurable_id)) q
      (fun z => cubeBand_nonneg J ε (x z) θ)
      (fun z => cubeBand_le_dimension J ε (x z) θ)
  calc
    _ ≤ ∫ θ, ∫ z, B (θ, z) ∂(ν : Measure X) ∂μ := by
      apply integral_mono hEi hBi.integral_prod_left
      intro θ
      exact measureReal_one_le_le_integral_of_nonneg (ν : Measure X) _
        (hB.comp (measurable_const.prodMk measurable_id))
        (fun z => cubeBand_nonneg J ε (x z) θ) (hsection θ)
    _ = ∫ z, ∫ θ, B (θ, z) ∂μ ∂(ν : Measure X) := integral_integral_swap hBi
    _ ≤ ∫ _z, 2 * (q : ℝ) * (J : ℝ) * ε ∂(ν : Measure X) := by
      apply integral_mono hBi.integral_prod_right (integrable_const _)
      intro z
      exact integral_cubeBand_le J hJ (x z) hε
    _ = _ := by simp

end LambertDigits.Entropy

#print axioms LambertDigits.Entropy.integral_floorBand_le
#print axioms LambertDigits.Entropy.floorBand_eq_one_of_cubeCoordinate_ne
#print axioms LambertDigits.Entropy.integral_cubeBand_le
#print axioms LambertDigits.Entropy.one_le_cubeBand_of_cubeLabel_ne

#print axioms LambertDigits.Entropy.measureReal_one_le_le_integral_of_nonneg
#print axioms LambertDigits.Entropy.integral_cubeBand_exceptionMass_le
