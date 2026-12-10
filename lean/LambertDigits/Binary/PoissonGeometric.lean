import LambertDigits.Binary.PoissonCircleGeneral
import LambertDigits.Digits.Laws.CircleModelBasis

/-!
# Atomlessness of a geometrically weighted Poisson series

A maximal positive atom of an affine Poisson fixed point would force
infinitely many different atoms of the same mass. This avoids any restriction
on the integer base or a parity argument tied to base two.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology NNReal ENNReal BigOperators

namespace LambertDigits.Binary
open LambertDigits.Digits.Laws

noncomputable section

/-- A finite measure having a point atom has an atom of maximal mass. -/
theorem exists_maximal_atom {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    {x₀ : α} (hx₀ : μ {x₀} ≠ 0) :
    ∃ x : α, 0 < μ {x} ∧ ∀ y : α, μ {y} ≤ μ {x} := by
  classical
  let s : Set α := {x | μ {x₀} ≤ μ {x}}
  have hs : s.Finite :=
    Measure.finite_const_le_meas_of_disjoint_iUnion μ (pos_iff_ne_zero.mpr hx₀)
      (fun x => measurableSet_singleton x)
      (fun x y hxy => by simpa using hxy)
      (measure_ne_top μ _)
  obtain ⟨x, hx, hmax⟩ := Set.exists_max_image s (fun y => μ {y}) hs ⟨x₀, by change μ {x₀} ≤ μ {x₀}; rfl⟩
  refine ⟨x, (pos_iff_ne_zero.mpr hx₀).trans_le hx, ?_⟩
  intro y
  by_cases hy : y ∈ s
  · exact hmax y hy
  · exact (not_le.mp hy).le.trans hx

/-- Full support of the Poisson head excludes every atom of an affine fixed point. -/
theorem nullSingletonClass_of_poisson_affine_fixedPoint
    (rate : ℝ≥0) (hrate : 0 < rate) {b : ℝ} (hb : b ≠ 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hfix : μ = ((poissonMeasure rate).prod μ).map
      (fun p : ℕ × ℝ => ((p.1 : ℝ) + p.2) / b)) :
    NullSingletonClass μ := by
  classical
  constructor
  intro x₀
  by_contra hx₀
  obtain ⟨x, hxpos, hmax⟩ := exists_maximal_atom μ hx₀
  have hmass : μ {x} = ∫⁻ n : ℕ, μ {b * x - n} ∂poissonMeasure rate := by
    conv_lhs => rw [hfix]
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton x)]
    rw [Measure.prod_apply ((measurableSet_singleton x).preimage (by fun_prop))]
    apply lintegral_congr
    intro n
    congr 1
    ext y
    change ((n : ℝ) + y) / b = x ↔ y = b * x - n
    rw [div_eq_iff hb]
    constructor <;> intro h <;> linarith
  have heq : (fun n : ℕ => μ {b * x - n}) =ᵐ[poissonMeasure rate]
      (fun _ => μ {x}) := by
    apply ae_eq_of_ae_le_of_lintegral_le
      (Eventually.of_forall (fun n : ℕ => hmax (b * x - n)))
    · rw [← hmass]
      exact measure_ne_top μ _
    · exact measurable_const.aemeasurable
    · simp only [lintegral_const, measure_univ, mul_one, ← hmass, le_refl]
  have hall (n : ℕ) : μ {b * x - n} = μ {x} := by
    apply (ae_iff_of_countable.mp heq) n
    rw [poissonMeasure_singleton, ENNReal.ofReal_ne_zero_iff]
    positivity
  have hinj : Function.Injective (fun n : ℕ => b * x - (n : ℝ)) := by
    intro n m hnm
    exact_mod_cast (sub_right_injective hnm)
  have hInf : (Set.range (fun n : ℕ => b * x - (n : ℝ))).Infinite :=
    Set.infinite_range_of_injective hinj
  have htop := hInf.meas_eq_top (μ := μ) ⟨μ {x}, hxpos.ne', by
    rintro y ⟨n, rfl⟩
    exact (hall n).ge⟩
  exact measure_ne_top μ _ htop

/-- The positive geometric terms, indexed from one in the denominator. -/
def geometricPoissonTerm (b : ℝ) (j : ℕ) (ω : ℕ → ℕ) : ℝ :=
  (ω j : ℝ) / b ^ (j + 1)

def geometricPoissonSeries (b : ℝ) (ω : ℕ → ℕ) : ℝ :=
  ∑' j, geometricPoissonTerm b j ω

def geometricPoissonLaw (rate : ℝ≥0) (b : ℝ) : Measure ℝ :=
  (columnProduct (poissonMeasure rate)).map (geometricPoissonSeries b)

@[fun_prop] theorem measurable_geometricPoissonTerm (b : ℝ) (j : ℕ) :
    Measurable (geometricPoissonTerm b j) := by
  unfold geometricPoissonTerm
  fun_prop

@[fun_prop] theorem measurable_geometricPoissonSeries (b : ℝ) :
    Measurable (geometricPoissonSeries b) :=
  Measurable.tsum (measurable_geometricPoissonTerm b)

instance geometricPoissonLaw_probability (rate : ℝ≥0) (b : ℝ) :
    IsProbabilityMeasure (geometricPoissonLaw rate b) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_geometricPoissonSeries b).aemeasurable).mpr inferInstance

theorem geometricPoissonTerm_nonneg {b : ℝ} (hb : 0 ≤ b) (j : ℕ) (ω : ℕ → ℕ) :
    0 ≤ geometricPoissonTerm b j ω := by
  unfold geometricPoissonTerm
  positivity

theorem integrable_geometricPoissonTerm (rate : ℝ≥0) (b : ℝ) (j : ℕ) :
    Integrable (geometricPoissonTerm b j) (columnProduct (poissonMeasure rate)) := by
  exact ((measurePreserving_eval_infinitePi
    (fun _ : ℕ => poissonMeasure rate) j).integrable_comp_of_integrable
      (integrable_poisson_natCast rate)).div_const _

theorem integral_geometricPoissonTerm (rate : ℝ≥0) (b : ℝ) (j : ℕ) :
    (∫ ω, geometricPoissonTerm b j ω ∂columnProduct (poissonMeasure rate)) =
      (rate : ℝ) / b ^ (j + 1) := by
  unfold geometricPoissonTerm
  rw [integral_div]
  congr 1
  calc
    _ = ∫ n : ℕ, (n : ℝ) ∂poissonMeasure rate :=
      (hasLaw_column (poissonMeasure rate) j).integral_comp (by fun_prop)
    _ = _ := integral_poisson_natCast rate

theorem summable_geometricPoissonTerm_ae (rate : ℝ≥0) {b : ℝ} (hb : 1 < b) :
    ∀ᵐ ω ∂columnProduct (poissonMeasure rate),
      Summable (fun j => geometricPoissonTerm b j ω) := by
  apply nonnegativeSeries_summable_ae (integrable_geometricPoissonTerm rate b)
    (geometricPoissonTerm_nonneg (by positivity))
  simp_rw [integral_geometricPoissonTerm]
  have hi : |b⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr (lt_trans zero_lt_one hb)), inv_lt_one₀ (by positivity)]
    exact hb
  have hs := (summable_geometric_of_norm_lt_one (x := b⁻¹) (by simpa using hi)).mul_left ((rate : ℝ) / b)
  apply hs.congr
  intro j
  rw [pow_succ, inv_pow]
  ring

theorem geometricPoissonSeries_head_tail (b : ℝ) (ω : ℕ → ℕ)
    (hs : Summable (fun j => geometricPoissonTerm b j ω)) :
    geometricPoissonSeries b ω =
      ((ω 0 : ℝ) + geometricPoissonSeries b (fun j => ω (j + 1))) / b := by
  have h := hs.sum_add_tsum_nat_add 1
  have htail : (∑' j : ℕ, geometricPoissonTerm b (j + 1) ω) =
      geometricPoissonSeries b (fun j => ω (j + 1)) / b := by
    rw [geometricPoissonSeries, ← tsum_div_const]
    apply tsum_congr
    intro j
    unfold geometricPoissonTerm
    rw [pow_succ]
    ring
  rw [sum_range_one, htail] at h
  simp only [geometricPoissonTerm, zero_add, pow_one] at h
  change (ω 0 : ℝ) / b + geometricPoissonSeries b (fun j => ω (j + 1)) / b =
    geometricPoissonSeries b ω at h
  rw [← add_div] at h
  exact h.symm

theorem geometricPoissonLaw_head_tail (rate : ℝ≥0) {b : ℝ} (hb : 1 < b) :
    geometricPoissonLaw rate b =
      ((poissonMeasure rate).prod (geometricPoissonLaw rate b)).map
        (fun p : ℕ × ℝ => ((p.1 : ℝ) + p.2) / b) := by
  have hind : IndepFun (fun ω : BinarySample => ω 0)
      (fun ω : BinarySample => geometricPoissonSeries b (fun j => ω (j + 1)))
      (columnProduct (poissonMeasure rate)) :=
    (columnProduct_head_tail_independent (poissonMeasure rate)).comp measurable_id
      (measurable_geometricPoissonSeries b)
  have hmhead : Measurable (fun ω : BinarySample => ω 0) := by fun_prop
  have hmshift : Measurable (fun ω : BinarySample => fun j => ω (j + 1)) := by fun_prop
  have hmtail := (measurable_geometricPoissonSeries b).comp hmshift
  have hpair := hind.map_prod_eq_prod_map_map hmhead.aemeasurable hmtail.aemeasurable
  have hhead : (columnProduct (poissonMeasure rate)).map (fun ω : BinarySample => ω 0) =
      poissonMeasure rate := (hasLaw_column (poissonMeasure rate) 0).map_eq
  have htail : (columnProduct (poissonMeasure rate)).map
      (fun ω : BinarySample => geometricPoissonSeries b (fun j => ω (j + 1))) =
      geometricPoissonLaw rate b := by
    change (columnProduct (poissonMeasure rate)).map
      (geometricPoissonSeries b ∘ (fun ω : BinarySample => fun j => ω (j + 1))) = _
    rw [← Measure.map_map (measurable_geometricPoissonSeries b) hmshift, columnProduct_map_shift]
    rfl
  simp only [Function.comp_def] at hpair
  rw [hhead, htail] at hpair
  have hmpair : Measurable (fun ω : BinarySample =>
      (ω 0, geometricPoissonSeries b (fun j => ω (j + 1)))) := by
    simpa only [Function.comp_def] using hmhead.prodMk hmtail
  rw [← hpair, Measure.map_map (by fun_prop) hmpair]
  apply Measure.map_congr
  filter_upwards [summable_geometricPoissonTerm_ae rate hb] with ω hω
  exact geometricPoissonSeries_head_tail b ω hω

theorem geometricPoissonLaw_nullSingletonClass (rate : ℝ≥0) (hrate : 0 < rate)
    {b : ℝ} (hb : 1 < b) : NullSingletonClass (geometricPoissonLaw rate b) :=
  nullSingletonClass_of_poisson_affine_fixedPoint rate hrate
    (ne_of_gt (lt_trans zero_lt_one hb)) _ (geometricPoissonLaw_head_tail rate hb)

#print axioms exists_maximal_atom
#print axioms nullSingletonClass_of_poisson_affine_fixedPoint
#print axioms geometricPoissonLaw_head_tail
#print axioms geometricPoissonLaw_nullSingletonClass

end
end LambertDigits.Binary
