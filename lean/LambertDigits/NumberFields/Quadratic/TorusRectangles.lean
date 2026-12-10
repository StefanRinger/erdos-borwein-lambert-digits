import LambertDigits.Pisot.Transfer.CubeLimitingEntropy
import LambertDigits.Foundations.Canonical.Pisot_Geometry.IntegerTorus

/-!
# Literal half-open rectangle frequencies from torus Haar genericity

The empirical laws reuse the existing normalized finite sums of Dirac masses.
Their weak limit is the actual product Haar law.  Arbitrary real half-open
coordinate intervals are continuity sets; their masses are their lengths.
The final frequency counts the fractional parts themselves, with denominator N.
-/

noncomputable section
open Filter Finset MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace LambertDigits.NumberFields.Quadratic

open LambertDigits.Pisot.Transfer

/-- The existing finite-orbit measure on the first N positions, as a genuine
probability measure.  The convention at N = 0 is irrelevant to every limit. -/
def naturalTorusLaw {q : ℕ} (x : ℕ → UnitAddTorus (Fin q))
    (N : ℕ) : ProbabilityMeasure (UnitAddTorus (Fin q)) :=
  if hN : 0 < N then
    ⟨finiteOrbitMeasure x (range N),
      finiteOrbitMeasure_probability x _ (nonempty_range_iff.mpr hN.ne')⟩
  else ⟨Measure.dirac (x 0), inferInstance⟩

theorem naturalTorusLaw_coe {q : ℕ} (x : ℕ → UnitAddTorus (Fin q))
    {N : ℕ} (hN : 0 < N) :
    (naturalTorusLaw x N : Measure (UnitAddTorus (Fin q))) =
      finiteOrbitMeasure x (range N) := by
  have heq : naturalTorusLaw x N =
      (⟨finiteOrbitMeasure x (range N),
        finiteOrbitMeasure_probability x _ (nonempty_range_iff.mpr hN.ne')⟩ :
          ProbabilityMeasure (UnitAddTorus (Fin q))) := by
    exact dif_pos hN
  exact congrArg (fun ν : ProbabilityMeasure (UnitAddTorus (Fin q)) =>
    (ν : Measure (UnitAddTorus (Fin q)))) heq

/-- Continuous-test genericity gives weak convergence of the actual empirical
probability measures, without a change of time indices or weights. -/
theorem naturalTorusLaw_tendsto_of_haarGeneric {q : ℕ}
    (x : ℕ → UnitAddTorus (Fin q)) (hx : LambertDigits.Pisot.Geometry.HaarGeneric x) :
    Tendsto (naturalTorusLaw x) atTop (𝓝 (haarLaw q)) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro F
  apply (hx F.toContinuousMap).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  rw [naturalTorusLaw_coe x hN, finiteOrbitMeasure_integral]
  simp only [complexFiniteMean, card_range, LambertDigits.Averages.jointTorusCesaro]
  rfl

/-- A rectangle in canonical torus representatives, with arbitrary real ends. -/
def torusRectangle {q : ℕ} (a b : Fin q → ℝ) : Set (UnitAddTorus (Fin q)) :=
  Set.pi Set.univ (fun i => LambertDigits.Digits.Laws.circleCylinder (a i) (b i))

theorem torusRectangle_eq_iInter {q : ℕ} (a b : Fin q → ℝ) :
    torusRectangle a b =
      ⋂ i : Fin q, (fun z : UnitAddTorus (Fin q) => z i) ⁻¹'
        LambertDigits.Digits.Laws.circleCylinder (a i) (b i) := by
  ext z
  simp only [torusRectangle, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_iInter, Set.mem_preimage]

private theorem unitCircle_haar_eq_volume :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
  simpa only [ENNReal.ofReal_one, one_smul] using
    (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm

theorem torusRectangle_frontier_null {q : ℕ} (a b : Fin q → ℝ) :
    LambertDigits.Averages.jointTorusHaar (Fin q) (frontier (torusRectangle a b)) = 0 := by
  rw [torusRectangle_eq_iInter]
  apply measure_frontier_finite_iInter_zero
  intro i
  apply measure_mono_null ((continuous_apply i).frontier_preimage_subset _)
  change Measure.pi (fun _ : Fin q => AddCircle.haarAddCircle)
    ((fun z : UnitAddTorus (Fin q) => z i) ⁻¹'
      frontier (LambertDigits.Digits.Laws.circleCylinder (a i) (b i))) = 0
  apply Measure.pi_eval_preimage_null
  rw [unitCircle_haar_eq_volume]
  have : NullSingletonClass (volume : Measure UnitAddCircle) :=
    LambertDigits.Digits.Laws.circleLebesgue_nullSingletonClass
  exact LambertDigits.Digits.Laws.measure_frontier_circleCylinder_zero volume (a i) (b i)

theorem torusRectangle_haar_real {q : ℕ} (a b : Fin q → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ 1) :
    (LambertDigits.Averages.jointTorusHaar (Fin q)).real (torusRectangle a b) =
      ∏ i, (b i - a i) := by
  simp only [measureReal_def, LambertDigits.Averages.jointTorusHaar, torusRectangle,
    Measure.pi_pi, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [unitCircle_haar_eq_volume]
  have hh := LambertDigits.Pisot.Geometry.circleLebesgue_circleCylinder_real (ha i) (hb i) (hab i)
  rw [← FiniteMeasure.measureReal_eq_coe_coeFn] at hh
  exact hh

/-- Literal rectangle frequency of the fractional parts of a real vector sequence. -/
def fractionalBoxFrequency {q : ℕ} (y : ℕ → Fin q → ℝ)
    (a b : Fin q → ℝ) (N : ℕ) : ℝ := by
  classical
  exact (((range N).filter (fun n =>
    ∀ i, Int.fract (y n i) ∈ Set.Ico (a i) (b i))).card : ℝ) / N

theorem finiteOrbitMeasure_real_torusRectangle {q : ℕ}
    (y : ℕ → Fin q → ℝ) (a b : Fin q → ℝ) (N : ℕ) :
    (finiteOrbitMeasure (fun n i => (y n i : UnitAddCircle)) (range N)).real
      (torusRectangle a b) = fractionalBoxFrequency y a b N := by
  classical
  rw [finiteOrbitMeasure_real_apply]
  simp only [torusRectangle, Set.mem_pi, Set.mem_univ, true_implies,
    LambertDigits.Digits.Laws.circleCylinder, Set.mem_preimage, LambertDigits.Digits.Laws.circleRep_coe,
    card_range, fractionalBoxFrequency]
  rw [← Finset.sum_filter]
  simp only [sum_const, nsmul_eq_mul, one_mul, div_eq_mul_inv, mul_comm]

/-- Ordinary uniform distribution in the half-open unit cube, expressed by
the genuine frequencies of every rectangle with arbitrary real endpoints. -/
theorem fractionalBoxFrequency_tendsto_of_haarGeneric {q : ℕ}
    (y : ℕ → Fin q → ℝ)
    (hy : LambertDigits.Pisot.Geometry.HaarGeneric (fun n i => (y n i : UnitAddCircle)))
    (a b : Fin q → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ 1) :
    Tendsto (fractionalBoxFrequency y a b) atTop (𝓝 (∏ i, (b i - a i))) := by
  have hw := naturalTorusLaw_tendsto_of_haarGeneric _ hy
  have he := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw
    (E := torusRectangle a b) (torusRectangle_frontier_null a b)
  have hr := (ENNReal.tendsto_toReal
    (measure_ne_top (LambertDigits.Averages.jointTorusHaar (Fin q))
      (torusRectangle a b))).comp he
  change Tendsto (fun N => (naturalTorusLaw (fun n i =>
    (y n i : UnitAddCircle)) N : Measure (UnitAddTorus (Fin q))).real
      (torusRectangle a b)) atTop
    (𝓝 ((LambertDigits.Averages.jointTorusHaar (Fin q)).real (torusRectangle a b))) at hr
  rw [torusRectangle_haar_real a b ha hab hb] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  rw [naturalTorusLaw_coe _ hN, finiteOrbitMeasure_real_torusRectangle]

/-- The consecutive powers in the paper give the actual fractional-coordinate
rectangle frequencies, including the pair case q = 2. -/
theorem powerBoxFrequency_tendsto {q : ℕ} {β t : ℝ}
    (h : LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β t q))
    (a b : Fin q → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ 1) :
    Tendsto (fractionalBoxFrequency (fun n i => β ^ (n + i.val) * t) a b)
      atTop (𝓝 (∏ i, (b i - a i))) :=
  fractionalBoxFrequency_tendsto_of_haarGeneric
    (fun n i => β ^ (n + i.val) * t) h a b ha hab hb

end LambertDigits.NumberFields.Quadratic

#print axioms LambertDigits.NumberFields.Quadratic.naturalTorusLaw_tendsto_of_haarGeneric
#print axioms LambertDigits.NumberFields.Quadratic.torusRectangle_frontier_null
#print axioms LambertDigits.NumberFields.Quadratic.fractionalBoxFrequency_tendsto_of_haarGeneric
#print axioms LambertDigits.NumberFields.Quadratic.powerBoxFrequency_tendsto
