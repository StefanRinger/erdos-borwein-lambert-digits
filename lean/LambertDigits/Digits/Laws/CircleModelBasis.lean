import LambertDigits.Digits.Laws.PoissonMoments
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# The binary random-series measure

Independent natural-valued columns with finite first moment define a measurable,
almost surely convergent binary series. Its raw law and its fractional-part law
are probability measures. All statements use the actual countable product law.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable section

abbrev BinarySample := ℕ → ℕ

/-- The law of the independent identically distributed columns. -/
def columnProduct (ρ : Measure ℕ) : Measure BinarySample :=
  Measure.infinitePi (fun _ : ℕ => ρ)

instance columnProduct_probability (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (columnProduct ρ) := by unfold columnProduct; infer_instance

def binaryTerm (j : ℕ) (ω : BinarySample) : ℝ := (ω j : ℝ) / (2 : ℝ) ^ (j + 1)

def binaryRandomSeries (ω : BinarySample) : ℝ := ∑' j : ℕ, binaryTerm j ω

def binaryRandomTail (R : ℕ) (ω : BinarySample) : ℝ :=
  ∑' j : ℕ, binaryTerm (R + j) ω

def binaryRawLaw (ρ : Measure ℕ) : Measure ℝ := (columnProduct ρ).map binaryRandomSeries

def binaryCircleLaw (ρ : Measure ℕ) : Measure ℝ :=
  (columnProduct ρ).map (fun ω => Int.fract (binaryRandomSeries ω))

@[fun_prop] theorem measurable_binaryTerm (j : ℕ) : Measurable (binaryTerm j) := by
  unfold binaryTerm
  fun_prop

theorem binaryTerm_nonneg (j : ℕ) (ω : BinarySample) : 0 ≤ binaryTerm j ω := by
  unfold binaryTerm
  positivity

@[fun_prop] theorem measurable_binaryRandomSeries : Measurable binaryRandomSeries :=
  Measurable.tsum measurable_binaryTerm

@[fun_prop] theorem measurable_binaryRandomTail (R : ℕ) : Measurable (binaryRandomTail R) :=
  Measurable.tsum (fun j => measurable_binaryTerm (R + j))

theorem binaryRandomSeries_nonneg (ω : BinarySample) : 0 ≤ binaryRandomSeries ω :=
  tsum_nonneg (fun j => binaryTerm_nonneg j ω)

instance binaryRawLaw_probability (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (binaryRawLaw ρ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_binaryRandomSeries.aemeasurable).mpr inferInstance

instance binaryCircleLaw_probability (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (binaryCircleLaw ρ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- A finite sum of nonnegative expected terms gives a finite lower integral of the series. -/
theorem nonnegativeSeries_lintegral_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℕ → Ω → ℝ} (hF : ∀ j, Integrable (F j) P) (hpos : ∀ j ω, 0 ≤ F j ω)
    (hs : Summable (fun j => ∫ ω, F j ω ∂P)) :
    (∫⁻ ω, ∑' j, ENNReal.ofReal (F j ω) ∂P) ≠ ⊤ := by
  rw [lintegral_tsum (fun j => (hF j).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
  have heq (j : ℕ) : (∫⁻ ω, ENNReal.ofReal (F j ω) ∂P) =
      ENNReal.ofReal (∫ ω, F j ω ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (hF j) (Eventually.of_forall (hpos j))).symm
  simp_rw [heq]
  exact hs.tsum_ofReal_ne_top

/-- Nonnegative integrable terms with summable expectations are almost surely summable. -/
theorem nonnegativeSeries_summable_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℕ → Ω → ℝ} (hF : ∀ j, Integrable (F j) P) (hpos : ∀ j ω, 0 ≤ F j ω)
    (hs : Summable (fun j => ∫ ω, F j ω ∂P)) :
    ∀ᵐ ω ∂P, Summable (fun j => F j ω) := by
  have hm : AEMeasurable (fun ω => ∑' j, ENNReal.ofReal (F j ω)) P :=
    AEMeasurable.tsum (fun j => (hF j).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  filter_upwards [ae_lt_top' hm (nonnegativeSeries_lintegral_ne_top hF hpos hs)] with ω hω
  have hsum := ENNReal.summable_toReal hω.ne
  simpa only [ENNReal.toReal_ofReal (hpos _ _)] using hsum

/-- The same hypotheses also make the total series integrable. -/
theorem nonnegativeSeries_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℕ → Ω → ℝ} (hF : ∀ j, Integrable (F j) P) (hpos : ∀ j ω, 0 ≤ F j ω)
    (hs : Summable (fun j => ∫ ω, F j ω ∂P)) :
    Integrable (fun ω => ∑' j, F j ω) P := by
  refine ⟨AEStronglyMeasurable.tsum (fun j => (hF j).aestronglyMeasurable), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun ω => tsum_nonneg (fun j => hpos j ω)))]
  have heq : (fun ω => ENNReal.ofReal (∑' j, F j ω)) =ᵐ[P]
      (fun ω => ∑' j, ENNReal.ofReal (F j ω)) := by
    filter_upwards [nonnegativeSeries_summable_ae hF hpos hs] with ω hω
    exact ENNReal.ofReal_tsum_of_nonneg (fun j => hpos j ω) hω
  rw [lintegral_congr_ae heq]
  exact (nonnegativeSeries_lintegral_ne_top hF hpos hs).lt_top

/-- Each coordinate has precisely the prescribed natural-valued law. -/
theorem hasLaw_column (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (j : ℕ) :
    HasLaw (fun ω : BinarySample => ω j) ρ (columnProduct ρ) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) j).hasLaw

theorem integrable_binaryTerm (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ) (j : ℕ) :
    Integrable (binaryTerm j) (columnProduct ρ) := by
  have hi := (measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) j).integrable_comp_of_integrable hρ
  exact hi.div_const ((2 : ℝ) ^ (j + 1))

theorem integral_binaryTerm (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (j : ℕ) :
    (∫ ω, binaryTerm j ω ∂columnProduct ρ) =
      (∫ n : ℕ, (n : ℝ) ∂ρ) / (2 : ℝ) ^ (j + 1) := by
  unfold binaryTerm
  rw [integral_div]
  congr 1
  exact (hasLaw_column ρ j).integral_comp (by fun_prop)

private theorem hasSum_binary_weights (a : ℝ) :
    HasSum (fun j : ℕ => a / (2 : ℝ) ^ (j + 1)) a := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (a / 2)
  norm_num at h
  apply h.congr_fun
  intro j
  rw [pow_succ]
  simp only [div_pow, one_pow]
  ring

theorem summable_binaryTerm_ae (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ) :
    ∀ᵐ ω ∂columnProduct ρ, Summable (fun j => binaryTerm j ω) := by
  apply nonnegativeSeries_summable_ae (integrable_binaryTerm ρ hρ) binaryTerm_nonneg
  simp_rw [integral_binaryTerm]
  exact (hasSum_binary_weights _).summable

theorem integrable_binaryRandomSeries (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ) :
    Integrable binaryRandomSeries (columnProduct ρ) := by
  apply nonnegativeSeries_integrable (integrable_binaryTerm ρ hρ) binaryTerm_nonneg
  simp_rw [integral_binaryTerm]
  exact (hasSum_binary_weights _).summable

theorem integral_binaryRandomSeries (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ) :
    (∫ ω, binaryRandomSeries ω ∂columnProduct ρ) = ∫ n : ℕ, (n : ℝ) ∂ρ := by
  unfold binaryRandomSeries
  rw [← integral_tsum_of_summable_integral_norm (integrable_binaryTerm ρ hρ)]
  · simp_rw [integral_binaryTerm]
    exact (hasSum_binary_weights _).tsum_eq
  · simp_rw [Real.norm_of_nonneg (binaryTerm_nonneg _ _), integral_binaryTerm]
    exact (hasSum_binary_weights _).summable

private theorem hasSum_binary_tail_weights (a : ℝ) (R : ℕ) :
    HasSum (fun j : ℕ => a / (2 : ℝ) ^ (R + j + 1)) (a / (2 : ℝ) ^ R) := by
  apply (hasSum_binary_weights (a / (2 : ℝ) ^ R)).congr_fun
  intro j
  simp only [div_div, ← pow_add, Nat.add_assoc]

theorem summable_binaryRandomTail_ae (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ) (R : ℕ) :
    ∀ᵐ ω ∂columnProduct ρ, Summable (fun j => binaryTerm (R + j) ω) := by
  apply nonnegativeSeries_summable_ae
    (fun j => integrable_binaryTerm ρ hρ (R + j)) (fun j => binaryTerm_nonneg (R + j))
  simp_rw [integral_binaryTerm]
  exact (hasSum_binary_tail_weights _ R).summable

theorem integrable_binaryRandomTail (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ) (R : ℕ) :
    Integrable (binaryRandomTail R) (columnProduct ρ) := by
  apply nonnegativeSeries_integrable
    (fun j => integrable_binaryTerm ρ hρ (R + j)) (fun j => binaryTerm_nonneg (R + j))
  simp_rw [integral_binaryTerm]
  exact (hasSum_binary_tail_weights _ R).summable

/-- The expected remainder after the first R binary columns is exactly geometric. -/
theorem integral_binaryRandomTail (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ) (R : ℕ) :
    (∫ ω, binaryRandomTail R ω ∂columnProduct ρ) =
      (∫ n : ℕ, (n : ℝ) ∂ρ) / (2 : ℝ) ^ R := by
  unfold binaryRandomTail
  rw [← integral_tsum_of_summable_integral_norm
    (fun j => integrable_binaryTerm ρ hρ (R + j))]
  · simp_rw [integral_binaryTerm]
    exact (hasSum_binary_tail_weights _ R).tsum_eq
  · simp_rw [Real.norm_of_nonneg (binaryTerm_nonneg _ _), integral_binaryTerm]
    exact (hasSum_binary_tail_weights _ R).summable

theorem binaryCircleLaw_eq_map_fract (ρ : Measure ℕ) :
    binaryCircleLaw ρ = (binaryRawLaw ρ).map Int.fract := by
  rw [binaryRawLaw, Measure.map_map (by fun_prop) measurable_binaryRandomSeries]
  rfl

theorem binaryCircleLaw_Ico (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    binaryCircleLaw ρ (Set.Ico 0 1) = 1 := by
  rw [binaryCircleLaw, Measure.map_apply (by fun_prop) measurableSet_Ico]
  have heq : (fun ω : BinarySample => Int.fract (binaryRandomSeries ω)) ⁻¹'
      Set.Ico 0 1 = Set.univ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_univ, iff_true]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [heq, measure_univ]

theorem binaryRawLaw_Ici (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    binaryRawLaw ρ (Set.Ici 0) = 1 := by
  rw [binaryRawLaw, Measure.map_apply measurable_binaryRandomSeries measurableSet_Ici]
  have heq : binaryRandomSeries ⁻¹' Set.Ici 0 = Set.univ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
    exact binaryRandomSeries_nonneg ω
  rw [heq, measure_univ]

/-- Removing the first coordinate preserves the i.i.d. product law. -/
theorem columnProduct_map_shift (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    (columnProduct ρ).map (fun ω : BinarySample => fun j => ω (j + 1)) = columnProduct ρ := by
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ρ) Nat.succ_injective

/-- The head coordinate is independent from the entire infinite tail. -/
theorem columnProduct_head_tail_independent (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    IndepFun (fun ω : BinarySample => ω 0) (fun ω : BinarySample => fun j => ω (j + 1))
      (columnProduct ρ) := by
  have hi : iIndepFun (fun j (ω : BinarySample) => ω j) (columnProduct ρ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ (n : ℕ) => n) (by fun_prop)
  apply IndepFun.indepFun_process (by fun_prop) (fun _ => by fun_prop)
  intro I
  let T : Finset ℕ := I.image Nat.succ
  have hdis : Disjoint ({0} : Finset ℕ) T := by simp [T]
  have h := hi.indepFun_finset {0} T hdis (fun _ => by fun_prop)
  let g : ((i : ({0} : Finset ℕ)) → ℕ) → ℕ := fun v => v ⟨0, by simp⟩
  let q : ((i : T) → ℕ) → ((i : I) → ℕ) := fun v i =>
    v ⟨i.val + 1, mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
  exact h.comp (φ := g) (ψ := q) (by fun_prop) (by fun_prop)

/-- The random series satisfies its exact head/tail recursion wherever it converges. -/
theorem binaryRandomSeries_head_tail (ω : BinarySample)
    (hs : Summable (fun j => binaryTerm j ω)) :
    binaryRandomSeries ω =
      ((ω 0 : ℝ) + binaryRandomSeries (fun j => ω (j + 1))) / 2 := by
  have h := hs.sum_add_tsum_nat_add 1
  have htail : (∑' j : ℕ, binaryTerm (j + 1) ω) =
      binaryRandomSeries (fun j => ω (j + 1)) / 2 := by
    rw [binaryRandomSeries, ← tsum_div_const]
    apply tsum_congr
    intro j
    unfold binaryTerm
    rw [pow_succ]
    ring
  rw [sum_range_one, htail] at h
  simp only [binaryTerm, zero_add, pow_one] at h
  change (ω 0 : ℝ) / 2 + binaryRandomSeries (fun j => ω (j + 1)) / 2 =
    binaryRandomSeries ω at h
  rw [← add_div] at h
  exact h.symm

theorem binaryRawLaw_head_tail (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ) :
    binaryRawLaw ρ =
      (ρ.prod (binaryRawLaw ρ)).map (fun p : ℕ × ℝ => ((p.1 : ℝ) + p.2) / 2) := by
  have hind : IndepFun (fun ω : BinarySample => ω 0)
      (fun ω : BinarySample => binaryRandomSeries (fun j => ω (j + 1))) (columnProduct ρ) :=
    (columnProduct_head_tail_independent ρ).comp measurable_id measurable_binaryRandomSeries
  have hmhead : Measurable (fun ω : BinarySample => ω 0) := by fun_prop
  have hmshift : Measurable (fun ω : BinarySample => fun j => ω (j + 1)) := by fun_prop
  have hmtail := measurable_binaryRandomSeries.comp hmshift
  have hpair := hind.map_prod_eq_prod_map_map hmhead.aemeasurable hmtail.aemeasurable
  have hhead : (columnProduct ρ).map (fun ω : BinarySample => ω 0) = ρ :=
    (hasLaw_column ρ 0).map_eq
  have htail : (columnProduct ρ).map
      (fun ω : BinarySample => binaryRandomSeries (fun j => ω (j + 1))) = binaryRawLaw ρ := by
    change (columnProduct ρ).map
      (binaryRandomSeries ∘ (fun ω : BinarySample => fun j => ω (j + 1))) = binaryRawLaw ρ
    rw [← Measure.map_map measurable_binaryRandomSeries hmshift, columnProduct_map_shift]
    rfl
  simp only [Function.comp_def] at hpair
  rw [hhead, htail] at hpair
  have hmpair : Measurable (fun ω : BinarySample =>
      (ω 0, binaryRandomSeries (fun j => ω (j + 1)))) := by
    simpa only [Function.comp_def] using hmhead.prodMk hmtail
  rw [← hpair, Measure.map_map (by fun_prop) hmpair]
  apply Measure.map_congr
  filter_upwards [summable_binaryTerm_ae ρ hρ] with ω hω
  exact binaryRandomSeries_head_tail ω hω

def poissonCircleLaw : Measure ℝ := binaryCircleLaw poissonOne

instance : IsProbabilityMeasure poissonCircleLaw := by unfold poissonCircleLaw; infer_instance

theorem integral_poissonRandomTail (R : ℕ) :
    (∫ ω, binaryRandomTail R ω ∂columnProduct poissonOne) = 1 / (2 : ℝ) ^ R := by
  rw [integral_binaryRandomTail poissonOne integrable_poissonOne_natCast, integral_poissonOne_natCast]

theorem poissonRawLaw_head_tail :
    binaryRawLaw poissonOne =
      (poissonOne.prod (binaryRawLaw poissonOne)).map
        (fun p : ℕ × ℝ => ((p.1 : ℝ) + p.2) / 2) :=
  binaryRawLaw_head_tail poissonOne integrable_poissonOne_natCast

end
end LambertDigits.Digits.Laws
