import LambertDigits.Digits.Laws.PoissonMarksRealization
import LambertDigits.Digits.Laws.Reflection
import LambertDigits.Binary.CircleOrbit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Countable Poisson sums on the circle under a circle-norm moment

The integrable majorant uses the norm of a jump on the circle. No absolute
real first moment of the jump values is assumed. The measure is the literal
independent Poisson product and the series is its actual circle-valued tsum.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology NNReal ENNReal BigOperators

namespace LambertDigits.Binary
open LambertDigits.Digits.Laws

noncomputable section

variable {ι : Type*} [Countable ι]

def poissonCircleProduct (rate : ι → ℝ≥0) : Measure (ι → ℕ) :=
  Measure.infinitePi (fun i => poissonMeasure (rate i))

instance poissonCircleProduct_probability (rate : ι → ℝ≥0) :
    IsProbabilityMeasure (poissonCircleProduct rate) := by
  unfold poissonCircleProduct
  infer_instance

theorem hasLaw_poissonCircle_coordinate (rate : ι → ℝ≥0) (i : ι) :
    HasLaw (fun ω : ι → ℕ => ω i) (poissonMeasure (rate i)) (poissonCircleProduct rate) :=
  (measurePreserving_eval_infinitePi (fun i => poissonMeasure (rate i)) i).hasLaw

theorem independent_poissonCircle_coordinates (rate : ι → ℝ≥0) :
    iIndepFun (fun i => fun ω : ι → ℕ => ω i) (poissonCircleProduct rate) :=
  iIndepFun_infinitePi (fun _ : ι => measurable_id)

def poissonCircleTerm (jump : ι → ℝ) (i : ι) (ω : ι → ℕ) : UnitAddCircle :=
  (((ω i : ℝ) * jump i : ℝ) : UnitAddCircle)

def poissonCircleSeries (jump : ι → ℝ) (ω : ι → ℕ) : UnitAddCircle :=
  ∑' i, poissonCircleTerm jump i ω

@[fun_prop] theorem measurable_poissonCircleTerm (jump : ι → ℝ) (i : ι) :
    Measurable (poissonCircleTerm jump i) := by
  unfold poissonCircleTerm
  fun_prop

@[fun_prop] theorem measurable_poissonCircleSeries (jump : ι → ℝ) :
    Measurable (poissonCircleSeries jump) :=
  Measurable.tsum (measurable_poissonCircleTerm jump)

def poissonCircleNormMajorant (jump : ι → ℝ) (i : ι) (ω : ι → ℕ) : ℝ :=
  (ω i : ℝ) * ‖(jump i : UnitAddCircle)‖

theorem poissonCircleNormMajorant_nonneg (jump : ι → ℝ) (i : ι) (ω : ι → ℕ) :
    0 ≤ poissonCircleNormMajorant jump i ω := by
  unfold poissonCircleNormMajorant
  positivity

theorem poissonCircleTerm_norm_le (jump : ι → ℝ) (i : ι) (ω : ι → ℕ) :
    ‖poissonCircleTerm jump i ω‖ ≤ poissonCircleNormMajorant jump i ω := by
  change ‖(((ω i : ℝ) * jump i : ℝ) : UnitAddCircle)‖ ≤
    (ω i : ℝ) * ‖(jump i : UnitAddCircle)‖
  simpa only [← nsmul_eq_mul, AddCircle.coe_nsmul] using
    (norm_nsmul_le (a := (jump i : UnitAddCircle)) (n := ω i))

theorem integrable_poissonCircleNormMajorant (rate : ι → ℝ≥0)
    (jump : ι → ℝ) (i : ι) :
    Integrable (poissonCircleNormMajorant jump i) (poissonCircleProduct rate) := by
  have h := (measurePreserving_eval_infinitePi
    (fun i => poissonMeasure (rate i)) i).integrable_comp_of_integrable
      (integrable_poisson_natCast (rate i))
  exact h.mul_const ‖(jump i : UnitAddCircle)‖

theorem integral_poissonCircleNormMajorant (rate : ι → ℝ≥0)
    (jump : ι → ℝ) (i : ι) :
    (∫ ω, poissonCircleNormMajorant jump i ω ∂poissonCircleProduct rate) =
      (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖ := by
  unfold poissonCircleNormMajorant
  rw [integral_mul_const]
  congr 1
  calc
    (∫ ω : ι → ℕ, (ω i : ℝ) ∂poissonCircleProduct rate) =
        ∫ n : ℕ, (n : ℝ) ∂poissonMeasure (rate i) :=
      (hasLaw_poissonCircle_coordinate rate i).integral_comp
        (f := fun n : ℕ => (n : ℝ)) (by fun_prop)
    _ = (rate i : ℝ) := integral_poisson_natCast _

/-- Countable-index extension of the existing nonnegative-series adapter. -/
theorem countable_nonnegativeSeries_summable_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : ι → Ω → ℝ}
    (hF : ∀ i, Integrable (F i) P) (hpos : ∀ i ω, 0 ≤ F i ω)
    (hs : Summable (fun i => ∫ ω, F i ω ∂P)) :
    ∀ᵐ ω ∂P, Summable (fun i => F i ω) := by
  have hlin : (∫⁻ ω, ∑' i, ENNReal.ofReal (F i ω) ∂P) ≠ ⊤ := by
    rw [lintegral_tsum (fun i => (hF i).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
    have heq (i : ι) : (∫⁻ ω, ENNReal.ofReal (F i ω) ∂P) =
        ENNReal.ofReal (∫ ω, F i ω ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (hF i) (Eventually.of_forall (hpos i))).symm
    simp_rw [heq]
    exact hs.tsum_ofReal_ne_top
  have hm : AEMeasurable (fun ω => ∑' i, ENNReal.ofReal (F i ω)) P :=
    AEMeasurable.tsum (fun i => (hF i).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  filter_upwards [ae_lt_top' hm hlin] with ω hω
  have hsum := ENNReal.summable_toReal hω.ne
  simpa only [ENNReal.toReal_ofReal (hpos _ _)] using hsum

/-- Absolute summability on the circle; real jump magnitudes need not be integrable. -/
theorem poissonCircleTerm_summable_norm_ae (rate : ι → ℝ≥0) (jump : ι → ℝ)
    (hmoment : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖)) :
    ∀ᵐ ω ∂poissonCircleProduct rate, Summable (fun i => ‖poissonCircleTerm jump i ω‖) := by
  have hmajor : ∀ᵐ ω ∂poissonCircleProduct rate,
      Summable (fun i => poissonCircleNormMajorant jump i ω) := by
    apply countable_nonnegativeSeries_summable_ae
      (integrable_poissonCircleNormMajorant rate jump) (poissonCircleNormMajorant_nonneg jump)
    simpa only [integral_poissonCircleNormMajorant] using hmoment
  filter_upwards [hmajor] with ω hω
  exact Summable.of_nonneg_of_le (fun i => norm_nonneg _)
    (fun i => poissonCircleTerm_norm_le jump i ω) hω

theorem poissonCircleTerm_summable_ae (rate : ι → ℝ≥0) (jump : ι → ℝ)
    (hmoment : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖)) :
    ∀ᵐ ω ∂poissonCircleProduct rate, Summable (fun i => poissonCircleTerm jump i ω) := by
  filter_upwards [poissonCircleTerm_summable_norm_ae rate jump hmoment] with ω hω
  exact hω.of_norm

/-- The law of the literal infinite Poisson series on the unit circle. -/
def poissonCircleLaw (rate : ι → ℝ≥0) (jump : ι → ℝ) : Measure UnitAddCircle :=
  (poissonCircleProduct rate).map (poissonCircleSeries jump)

instance poissonCircleLaw_probability (rate : ι → ℝ≥0) (jump : ι → ℝ) :
    IsProbabilityMeasure (poissonCircleLaw rate jump) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_poissonCircleSeries jump).aemeasurable).mpr inferInstance

/-- The exponent series is absolutely summable by the same circle-norm moment. -/
theorem poissonCircleFourierTerm_summable (rate : ι → ℝ≥0) (jump : ι → ℝ)
    (hmoment : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖)) (h : ℤ) :
    Summable (fun i => (rate i : ℂ) * (phaseChar ((h : ℝ) * jump i) - 1)) := by
  apply (hmoment.mul_left (2 * Real.pi * |(h : ℝ)|)).of_norm_bounded
  intro i
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rate i).coe_nonneg]
  have hi := mul_le_mul_of_nonneg_left
    (norm_phaseChar_int_mul_sub_one_le_circle h (jump i)) (rate i).coe_nonneg
  calc
    _ ≤ (rate i : ℝ) * ((2 * Real.pi * |(h : ℝ)|) * ‖(jump i : UnitAddCircle)‖) := hi
    _ = _ := by ring

theorem sum_poissonCircleTerm_eq (jump : ι → ℝ) (s : Finset ι) (ω : ι → ℕ) :
    (∑ i ∈ s, poissonCircleTerm jump i ω) =
      ((∑ i ∈ s, (ω i : ℝ) * jump i : ℝ) : UnitAddCircle) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [poissonCircleTerm]
  | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi, ih, AddCircle.coe_add]
      rfl

/-- The characteristic function of each literal finite Poisson sum. -/
theorem integral_poissonCirclePartial_phase (rate : ι → ℝ≥0) (jump : ι → ℝ)
    (h : ℤ) (s : Finset ι) :
    (∫ ω, circlePhase h (∑ i ∈ s, poissonCircleTerm jump i ω) ∂poissonCircleProduct rate) =
      Complex.exp (∑ i ∈ s, (rate i : ℂ) * (phaseChar ((h : ℝ) * jump i) - 1)) := by
  classical
  have hX : iIndepFun (fun i : s => fun ω : ι → ℕ => ω i)
      (poissonCircleProduct rate) :=
    (independent_poissonCircle_coordinates rate).precomp
      (g := fun i : s => (i : ι)) Subtype.val_injective
  calc
    _ = ∫ ω, ∏ i : s, phaseChar (((h : ℝ) * jump i) * (ω i : ℝ))
        ∂poissonCircleProduct rate := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ω
      dsimp only
      rw [sum_poissonCircleTerm_eq, circlePhase_coe, mul_sum, phaseChar_sum]
      rw [Finset.prod_coe_sort_eq_attach,
        Finset.prod_attach s (fun i : ι => phaseChar (((h : ℝ) * jump i) * (ω i : ℝ)))]
      apply prod_congr rfl
      intro i hi
      congr 1
      ring
    _ = ∏ i : s, ∫ ω, phaseChar (((h : ℝ) * jump i) * (ω i : ℝ))
        ∂poissonCircleProduct rate :=
      hX.integral_fun_prod_comp
        (f := fun (i : s) (n : ℕ) => phaseChar (((h : ℝ) * jump i) * (n : ℝ)))
        (fun i => (measurable_pi_apply (i : ι)).aemeasurable)
        (fun _ => Measurable.of_discrete.aestronglyMeasurable)
    _ = ∏ i : s, Complex.exp ((rate i : ℂ) * (phaseChar ((h : ℝ) * jump i) - 1)) := by
      apply prod_congr rfl
      intro i hi
      calc
        _ = ∫ n : ℕ, phaseChar (((h : ℝ) * jump i) * (n : ℝ))
            ∂poissonMeasure (rate i) :=
          (hasLaw_poissonCircle_coordinate rate i).integral_comp
            (f := fun n : ℕ => phaseChar (((h : ℝ) * jump i) * (n : ℝ)))
            Measurable.of_discrete.aestronglyMeasurable
        _ = _ := integral_poisson_phaseChar _ _
    _ = _ := by
      rw [← Complex.exp_sum, Finset.sum_coe_sort_eq_attach]
      congr 1
      exact Finset.sum_attach s (fun i : ι => (rate i : ℂ) *
        (phaseChar ((h : ℝ) * jump i) - 1))

/-- Dominated convergence of the actual finite circle sums gives the full Fourier formula. -/
theorem poissonCircleSeries_characteristic (rate : ι → ℝ≥0) (jump : ι → ℝ)
    (hmoment : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖)) (h : ℤ) :
    (∫ ω, circlePhase h (poissonCircleSeries jump ω) ∂poissonCircleProduct rate) =
      Complex.exp (∑' i, (rate i : ℂ) * (phaseChar ((h : ℝ) * jump i) - 1)) := by
  classical
  have hlim : Tendsto (fun s : Finset ι =>
      ∫ ω, circlePhase h (∑ i ∈ s, poissonCircleTerm jump i ω) ∂poissonCircleProduct rate)
      atTop (𝓝 (∫ ω, circlePhase h (poissonCircleSeries jump ω) ∂poissonCircleProduct rate)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    · apply Eventually.of_forall
      intro s
      apply Measurable.aestronglyMeasurable
      apply (continuous_circlePhase h).measurable.comp
      fun_prop
    · exact Eventually.of_forall (fun _ => Eventually.of_forall (fun _ => (norm_circlePhase _ _).le))
    · exact integrable_const 1
    · filter_upwards [poissonCircleTerm_summable_ae rate jump hmoment] with ω hω
      exact (continuous_circlePhase h).tendsto _ |>.comp hω.hasSum
  have hexp := (Complex.continuous_exp.tendsto _).comp
    (poissonCircleFourierTerm_summable rate jump hmoment h).hasSum
  simp only [integral_poissonCirclePartial_phase] at hlim
  exact tendsto_nhds_unique hlim hexp

/-- Fourier transform of the actual probability law, in the existing circle convention. -/
theorem poissonCircleLaw_fourier (rate : ι → ℝ≥0) (jump : ι → ℝ)
    (hmoment : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖)) (h : ℤ) :
    circleFourier (poissonCircleLaw rate jump) h =
      Complex.exp (∑' i, (rate i : ℂ) * (phaseChar ((h : ℝ) * jump i) - 1)) := by
  unfold circleFourier poissonCircleLaw
  rw [integral_map (measurable_poissonCircleSeries jump).aemeasurable
    (continuous_circlePhase h).measurable.aestronglyMeasurable]
  exact poissonCircleSeries_characteristic rate jump hmoment h

/-- Every Fourier coefficient is nonzero, including the first one. -/
theorem poissonCircleLaw_fourier_ne_zero (rate : ι → ℝ≥0) (jump : ι → ℝ)
    (hmoment : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖)) (h : ℤ) :
    circleFourier (poissonCircleLaw rate jump) h ≠ 0 := by
  rw [poissonCircleLaw_fourier rate jump hmoment]
  exact Complex.exp_ne_zero _

#print axioms poissonCircleTerm_summable_norm_ae
#print axioms poissonCircleTerm_summable_ae
#print axioms measurable_poissonCircleSeries
#print axioms poissonCircleFourierTerm_summable
#print axioms integral_poissonCirclePartial_phase
#print axioms poissonCircleSeries_characteristic
#print axioms poissonCircleLaw_fourier
#print axioms poissonCircleLaw_fourier_ne_zero

end
end LambertDigits.Binary
