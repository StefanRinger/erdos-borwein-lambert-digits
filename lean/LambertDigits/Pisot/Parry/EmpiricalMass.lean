import LambertDigits.Pisot.Geometry.GreedyMeasurability
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Ordinary empirical laws and the discontinuities of the beta map

The empirical law has `N + 1` terms, so it is a probability even at index zero.
The invariance argument below uses continuity sets, not a false assertion that
weak limits commute with every measurable map.
-/

noncomputable section
open Filter Finset MeasureTheory Set
open scoped Topology ENNReal NNReal BigOperators Classical

namespace LambertDigits.Pisot.Parry

/-- The actual first `N + 1` positions of an arbitrary real sequence. -/
def empiricalLaw {α : Type*} [MeasurableSpace α] (x : ℕ → α) (N : ℕ) :
    ProbabilityMeasure α := by
  refine ⟨((N + 1 : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ n ∈ Finset.range (N + 1), Measure.dirac (x n), ?_⟩
  constructor
  simp only [Measure.smul_apply, Measure.finsetSum_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), sum_const, card_range,
    nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by positivity) (by simp)

/-- Set masses of the empirical law are exactly ordinary overlapping counts. -/
theorem empiricalLaw_real_apply {α : Type*} [MeasurableSpace α]
    (x : ℕ → α) (N : ℕ) (s : Set α)
    (hs : MeasurableSet s) :
    (empiricalLaw x N : Measure α).real s =
      (∑ n ∈ range (N + 1), if x n ∈ s then (1 : ℝ) else 0) / (N + 1 : ℕ) := by
  classical
  change (((((N + 1 : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ n ∈ range (N + 1), Measure.dirac (x n)) s).toReal) = _
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [ENNReal.toReal_sum]
  · simp only [Measure.dirac_apply' _ hs, Set.indicator_apply,
      Pi.one_apply, apply_ite, ENNReal.toReal_one, ENNReal.toReal_zero]
    ring
  · intro n hn
    exact measure_ne_top _ _

/-- Exact boundary cancellation for any bounded numerical test sequence. -/
theorem realCesaro_shift_sub (a : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ range (N + 1), a (n + 1)) / (N + 1 : ℕ) -
      (∑ n ∈ range (N + 1), a n) / (N + 1 : ℕ) =
      (a (N + 1) - a 0) / (N + 1 : ℕ) := by
  rw [← sub_div, ← sum_sub_distrib, sum_range_sub]

/-- A single endpoint contribution vanishes along initial intervals. -/
theorem tendsto_realCesaro_shift_sub (a : ℕ → ℝ) (M : ℝ)
    (ha : ∀ n, |a n| ≤ M) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ range (N + 1), a (n + 1)) / (N + 1 : ℕ) -
        (∑ n ∈ range (N + 1), a n) / (N + 1 : ℕ)) atTop (𝓝 0) := by
  have hN : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun N : ℕ => (2 * M) / (N + 1 : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  apply squeeze_zero_norm _ hlim
  intro N
  rw [realCesaro_shift_sub, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (N + 1 : ℕ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (abs_sub _ _).trans (by linarith [ha (N + 1), ha 0])

/-- Weak convergence controls intervals in the correct Portmanteau direction. -/
theorem openInterval_mass_le_limsup_closedInterval
    (μs : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    (hμ : Tendsto μs atTop (𝓝 μ)) (a b : ℝ) :
    (μ : Measure ℝ) (Ioo a b) ≤
      atTop.limsup (fun N => (μs N : Measure ℝ) (Icc a b)) := by
  calc
    _ ≤ atTop.liminf (fun N => (μs N : Measure ℝ) (Ioo a b)) :=
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ isOpen_Ioo
    _ ≤ atTop.liminf (fun N => (μs N : Measure ℝ) (Icc a b)) :=
      liminf_le_liminf (Eventually.of_forall fun N => measure_mono Ioo_subset_Icc_self)
    _ ≤ _ := liminf_le_limsup

/-- The discontinuity set of the actual beta map is contained in a countable
    set of scaled integers. This statement also handles negative real inputs. -/
theorem continuousAt_betaMap_of_not_mem_scaledIntegers {β x : ℝ}
    (hβ : β ≠ 0) (hx : x ∉ Set.range (fun k : ℤ => (k : ℝ) / β)) :
    ContinuousAt (LambertDigits.Pisot.Geometry.betaMap β) x := by
  have hfloor : β * x ≠ (⌊β * x⌋ : ℝ) := by
    intro h
    apply hx
    refine ⟨⌊β * x⌋, ?_⟩
    apply (div_eq_iff hβ).2
    simpa only [mul_comm] using h.symm
  exact (continuousAt_fract hfloor).comp (continuousAt_const.mul continuousAt_id)

/-- For a nonzero beta, every level set of the beta map is countable. -/
theorem countable_betaMap_preimage_singleton {β : ℝ} (hβ : β ≠ 0) (a : ℝ) :
    Set.Countable ((LambertDigits.Pisot.Geometry.betaMap β) ⁻¹' {a}) := by
  apply (Set.countable_range (fun k : ℤ => ((k : ℝ) + a) / β)).mono
  intro x hx
  refine ⟨⌊β * x⌋, ?_⟩
  apply (div_eq_iff hβ).2
  have hxa : Int.fract (β * x) = a := hx
  have hdecomp := Int.floor_add_fract (β * x)
  rw [hxa] at hdecomp
  simpa only [mul_comm] using hdecomp

/-- A half-line pulled back under the discontinuous beta map still has only
    countably many boundary points. No continuity of the whole map is claimed. -/
theorem countable_frontier_betaMap_preimage_Iic {β : ℝ}
    (hβ : β ≠ 0) (a : ℝ) :
    Set.Countable (frontier ((LambertDigits.Pisot.Geometry.betaMap β) ⁻¹' Iic a)) := by
  let D := Set.range (fun k : ℤ => (k : ℝ) / β)
  let E := (LambertDigits.Pisot.Geometry.betaMap β) ⁻¹' {a}
  apply ((Set.countable_range (fun k : ℤ => (k : ℝ) / β)).union
    (countable_betaMap_preimage_singleton hβ a)).mono
  intro x hx
  by_contra h
  have hxD : x ∉ D := fun hd => h (Or.inl hd)
  have hxE : x ∉ E := fun he => h (Or.inr he)
  have hc := continuousAt_betaMap_of_not_mem_scaledIntegers hβ hxD
  have hne : LambertDigits.Pisot.Geometry.betaMap β x ≠ a := hxE
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : (LambertDigits.Pisot.Geometry.betaMap β) ⁻¹' Iic a ∈ 𝓝 x :=
      Filter.mem_of_superset (hc.eventually_lt_const hlt) (fun y hy => show LambertDigits.Pisot.Geometry.betaMap β y ≤ a from hy.le)
    exact hx.2 (mem_interior_iff_mem_nhds.mpr hmem)
  · have hmem : ((LambertDigits.Pisot.Geometry.betaMap β) ⁻¹' Iic a)ᶜ ∈ 𝓝 x :=
      Filter.mem_of_superset (hc.eventually_const_lt hgt) (fun y hy => show ¬ LambertDigits.Pisot.Geometry.betaMap β y ≤ a from not_le.mpr hy)
    have hn : x ∉ closure ((LambertDigits.Pisot.Geometry.betaMap β) ⁻¹' Iic a) := by
      simpa only [interior_compl, mem_compl_iff] using
        (mem_interior_iff_mem_nhds.mpr hmem)
    exact hn hx.1

/-- Absolute continuity makes all beta-pulled-back half-lines continuity sets. -/
theorem null_frontier_betaMap_preimage_Iic {β : ℝ} (hβ : β ≠ 0)
    {μ : Measure ℝ} (hμ : μ ≪ volume) (a : ℝ) :
    μ (frontier ((LambertDigits.Pisot.Geometry.betaMap β) ⁻¹' Iic a)) = 0 :=
  hμ ((countable_frontier_betaMap_preimage_Iic hβ a).measure_zero volume)

/-- Every absolutely continuous weak subsequential limit of a genuine beta
    orbit is invariant, despite the discontinuities of the beta map. -/
theorem betaMap_measurePreserving_of_empirical_limit {β : ℝ} (hβ : β ≠ 0)
    (x : ℕ → ℝ) (hx : ∀ n, x (n + 1) = LambertDigits.Pisot.Geometry.betaMap β (x n))
    (Ns : ℕ → ℕ) (hNs : Tendsto Ns atTop atTop)
    (μ : ProbabilityMeasure ℝ)
    (hlim : Tendsto (fun j => empiricalLaw x (Ns j)) atTop (𝓝 μ))
    (hac : (μ : Measure ℝ) ≪ volume) :
    MeasurePreserving (LambertDigits.Pisot.Geometry.betaMap β) (μ : Measure ℝ) (μ : Measure ℝ) := by
  refine ⟨LambertDigits.Pisot.Geometry.measurable_betaMap β, ?_⟩
  apply Measure.ext_of_Iic
  intro a
  rw [Measure.map_apply (LambertDigits.Pisot.Geometry.measurable_betaMap β) measurableSet_Iic]
  have hfront : (μ : Measure ℝ) (frontier (Iic a)) = 0 := by
    rw [frontier_Iic]
    exact hac (Real.volume_singleton)
  have hbase := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ℝ) (Iic a))).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hfront)
  have hpre := (ENNReal.tendsto_toReal
      (measure_ne_top (μ : Measure ℝ) ((LambertDigits.Pisot.Geometry.betaMap β) ⁻¹' Iic a))).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim
      (null_frontier_betaMap_preimage_Iic hβ hac a))
  let f : ℕ → ℝ := fun n => if x n ∈ Iic a then 1 else 0
  have hf : ∀ n, |f n| ≤ 1 := by
    intro n
    simp only [f]
    split_ifs <;> norm_num
  have hzero := (tendsto_realCesaro_shift_sub f 1 hf).comp hNs
  have hdiff : Tendsto (fun j =>
      (empiricalLaw x (Ns j) : Measure ℝ).real ((LambertDigits.Pisot.Geometry.betaMap β) ⁻¹' Iic a) -
        (empiricalLaw x (Ns j) : Measure ℝ).real (Iic a)) atTop (𝓝 0) := by
    convert hzero using 1
    funext j
    rw [empiricalLaw_real_apply x (Ns j) _
        ((LambertDigits.Pisot.Geometry.measurable_betaMap β) measurableSet_Iic),
      empiricalLaw_real_apply x (Ns j) _ measurableSet_Iic]
    simp only [Function.comp_apply, f, hx, Set.mem_preimage]
    rfl
  have heq : (μ : Measure ℝ).real ((LambertDigits.Pisot.Geometry.betaMap β) ⁻¹' Iic a) -
      (μ : Measure ℝ).real (Iic a) = 0 :=
    tendsto_nhds_unique (hpre.sub hbase) hdiff
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (sub_eq_zero.mp heq)

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.openInterval_mass_le_limsup_closedInterval
#print axioms LambertDigits.Pisot.Parry.countable_frontier_betaMap_preimage_Iic
#print axioms LambertDigits.Pisot.Parry.null_frontier_betaMap_preimage_Iic

#print axioms LambertDigits.Pisot.Parry.betaMap_measurePreserving_of_empirical_limit
