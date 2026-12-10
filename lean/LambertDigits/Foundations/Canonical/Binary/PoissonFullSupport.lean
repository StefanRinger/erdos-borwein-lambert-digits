import LambertDigits.Binary.PoissonSubfamily
import LambertDigits.Foundations.Canonical.Binary.TypeProgression

/-!
# Full support of circle Poisson laws with arbitrarily small nonzero jumps

One positive-rate coordinate suffices to give positive mass to a ball
whose radius is larger than the absolute value of its jump. The other
coordinates are retained as their actual independent random sum.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open MeasureTheory.Measure
open scoped Topology NNReal ENNReal BigOperators
namespace LambertDigits.Binary
open LambertDigits.Digits.Laws
set_option backward.isDefEq.respectTransparency false

theorem exists_nat_circle_step_close_pos {a ε : ℝ} (ha : 0 < a) (haε : a < ε)
    (y z : UnitAddCircle) :
    ∃ n : ℕ, dist ((((n : ℝ) * a : ℝ) : UnitAddCircle) + y) z < ε := by
  let x := circleRep (z - y)
  have hx : 0 ≤ x := (circleRep_mem (z - y)).1
  let n := ⌊x / a⌋₊
  have hnlo : (n : ℝ) ≤ x / a := Nat.floor_le (div_nonneg hx ha.le)
  have hnhi : x / a < (n : ℝ) + 1 := Nat.lt_floor_add_one (x / a)
  have hlow : (n : ℝ) * a ≤ x := (le_div_iff₀ ha).mp hnlo
  have hhigh : x < ((n : ℝ) + 1) * a := (div_lt_iff₀ ha).mp hnhi
  have habs : |(n : ℝ) * a - x| < a := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  refine ⟨n, ?_⟩
  rw [dist_eq_norm]
  have heq : (((n : ℝ) * a : ℝ) : UnitAddCircle) + y - z =
      (((n : ℝ) * a - x : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub]
    change _ = (((n : ℝ) * a : ℝ) : UnitAddCircle) -
      (circleRep (z - y) : UnitAddCircle)
    rw [coe_circleRep]
    abel
  rw [heq]
  exact (circle_norm_le_abs _).trans_lt (habs.trans haε)

theorem exists_nat_circle_step_close {a ε : ℝ} (ha : a ≠ 0) (haε : |a| < ε)
    (y z : UnitAddCircle) :
    ∃ n : ℕ, dist ((((n : ℝ) * a : ℝ) : UnitAddCircle) + y) z < ε := by
  by_cases hapos : 0 < a
  · exact exists_nat_circle_step_close_pos hapos
      (by simpa only [abs_of_pos hapos] using haε) y z
  · have haneg : a < 0 := lt_of_le_of_ne (le_of_not_gt hapos) ha
    obtain ⟨n, hn⟩ := exists_nat_circle_step_close_pos (neg_pos.mpr haneg)
      (by simpa only [abs_of_neg haneg] using haε) (-y) (-z)
    refine ⟨n, ?_⟩
    simpa only [mul_neg, AddCircle.coe_neg, ← neg_add, dist_neg_neg] using hn

theorem poisson_translated_ball_pos (rate : ℝ≥0) (hrate : 0 < rate)
    {a ε : ℝ} (ha : a ≠ 0) (haε : |a| < ε) (y z : UnitAddCircle) :
    0 < (poissonMeasure rate)
      {n : ℕ | (((n : ℝ) * a : ℝ) : UnitAddCircle) + y ∈ Metric.ball z ε} := by
  obtain ⟨n, hn⟩ := exists_nat_circle_step_close ha haε y z
  have hp : 0 < (poissonMeasure rate) {n} := by
    rw [poissonMeasure_singleton, ENNReal.ofReal_pos]
    positivity
  apply hp.trans_le
  apply measure_mono
  intro k hk
  rcases Set.mem_singleton_iff.mp hk with rfl
  exact hn

/-- Splitting off one coordinate is an equality of the actual probability laws. -/
theorem poissonCircleLaw_split_coordinate {ι : Type*} [Countable ι]
    (rate : ι → ℝ≥0) (jump : ι → ℝ)
    (hmoment : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖))
    (i : ι) :
    ∃ ν : Measure UnitAddCircle, IsProbabilityMeasure ν ∧
      poissonCircleLaw rate jump =
        ((poissonMeasure (rate i)).prod ν).map
          (fun p : ℕ × UnitAddCircle => (((p.1 : ℝ) * jump i : ℝ) : UnitAddCircle) + p.2) := by
  classical
  let P := poissonCircleProduct rate
  let C := {j : ι // j ∉ ({i} : Finset ι)}
  let Y : (ι → ℕ) → UnitAddCircle := fun ω => ∑' j : C, poissonCircleTerm jump j ω
  have hmY : Measurable Y := Measurable.tsum (fun j : C => measurable_poissonCircleTerm jump j)
  let ν := P.map Y
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmY.aemeasurable).mpr inferInstance
  refine ⟨ν, inferInstance, ?_⟩
  have hmX : Measurable (fun ω : ι → ℕ => ω i) := by fun_prop
  have hind : IndepFun (fun ω : ι → ℕ => ω i) Y P := by
    have hi := independent_poisson_subfamilies rate (fun _ : Unit => i) (fun j : C => (j : ι))
      (fun _ j hij => j.property (Finset.mem_singleton.mpr hij.symm))
    exact hi.comp (φ := fun v : Unit → ℕ => v ())
      (ψ := poissonCircleSeries (fun j : C => jump j)) (by fun_prop) (by fun_prop)
  have hXlaw : P.map (fun ω : ι → ℕ => ω i) = poissonMeasure (rate i) :=
    (hasLaw_poissonCircle_coordinate rate i).map_eq
  have hsum : poissonCircleSeries jump =ᵐ[P] fun ω =>
      (((ω i : ℝ) * jump i : ℝ) : UnitAddCircle) + Y ω := by
    filter_upwards [poissonCircleTerm_summable_ae rate jump hmoment] with ω hω
    have hs := hω.sum_add_tsum_subtype_compl ({i} : Finset ι)
    simpa only [sum_singleton, poissonCircleSeries, poissonCircleTerm, Y, C]
      using hs.symm
  change P.map (poissonCircleSeries jump) = _
  rw [Measure.map_congr hsum]
  have hp := hind.map_prod_eq_prod_map_map hmX.aemeasurable hmY.aemeasurable
  rw [hXlaw] at hp
  rw [← hp, Measure.map_map (by fun_prop) (hmX.prodMk hmY)]
  rfl

theorem poissonCircleLaw_ball_pos_of_coordinate {ι : Type*} [Countable ι]
    (rate : ι → ℝ≥0) (jump : ι → ℝ)
    (hmoment : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖))
    (i : ι) (hrate : 0 < rate i) (hjump : jump i ≠ 0)
    {ε : ℝ} (hε : |jump i| < ε) (z : UnitAddCircle) :
    0 < poissonCircleLaw rate jump (Metric.ball z ε) := by
  obtain ⟨ν, hν, heq⟩ := poissonCircleLaw_split_coordinate rate jump hmoment i
  letI := hν
  rw [heq, Measure.map_apply (by fun_prop) measurableSet_ball,
    Measure.prod_apply_symm (measurableSet_ball.preimage (by fun_prop))]
  apply (lintegral_pos_iff_support
    (measurable_measure_prodMk_right (measurableSet_ball.preimage (by fun_prop)))).mpr
  have hs : Function.support (fun y : UnitAddCircle =>
      (poissonMeasure (rate i)) ((fun n : ℕ => (n, y)) ⁻¹'
        ((fun p : ℕ × UnitAddCircle => (((p.1 : ℝ) * jump i : ℝ) : UnitAddCircle) + p.2) ⁻¹'
          Metric.ball z ε))) = Set.univ := by
    ext y
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (poisson_translated_ball_pos (rate i) hrate hjump hε y z).ne'
  rw [hs, measure_univ]
  norm_num

/-- Arbitrarily small nonzero positive-rate jumps give full circle support. -/
theorem poissonCircleLaw_isOpenPosMeasure {ι : Type*} [Countable ι]
    (rate : ι → ℝ≥0) (jump : ι → ℝ)
    (hmoment : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ i, 0 < rate i ∧ jump i ≠ 0 ∧ |jump i| < ε) :
    IsOpenPosMeasure (poissonCircleLaw rate jump) := by
  constructor
  intro U hU hne
  obtain ⟨z, hz⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨i, hi, hj, hsmall⟩ := hsmall ε hε
  exact ((poissonCircleLaw_ball_pos_of_coordinate rate jump hmoment i hi hj hsmall z).trans_le
    (measure_mono hball)).ne'

#print axioms exists_nat_circle_step_close
#print axioms poissonCircleLaw_split_coordinate
#print axioms poissonCircleLaw_isOpenPosMeasure

end LambertDigits.Binary
