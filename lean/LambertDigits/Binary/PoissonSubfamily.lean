import LambertDigits.Binary.PoissonGeometric

/-!
# A nonzero geometric Poisson subfamily makes the full circle law atomless

The proof first obtains an atomless real geometric sum, takes its circle
image under a nonzero scalar, and then adds the independent complementary
Poisson coordinates. No cancellation or positivity assumption is made on
the jumps outside the selected family.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology NNReal ENNReal BigOperators

namespace LambertDigits.Binary
open LambertDigits.Digits.Laws
noncomputable section

/-- A nonzero real scaling followed by reduction modulo one has countable fibers. -/
theorem countable_fiber_circle_mul {A : ℝ} (hA : A ≠ 0) (z : UnitAddCircle) :
    Set.Countable {x : ℝ | ((A * x : ℝ) : UnitAddCircle) = z} := by
  apply (Set.countable_range (fun n : ℤ => (circleRep z + n) / A)).mono
  intro x hx
  have hzero : ((A * x - circleRep z : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, hx, coe_circleRep, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
  simp only [zsmul_eq_mul, mul_one] at hn
  refine ⟨n, ?_⟩
  apply (div_eq_iff hA).mpr
  linarith

/-- Reduction modulo one after any nonzero scaling preserves absence of atoms. -/
theorem nullSingletonClass_map_circle_mul (μ : Measure ℝ) [NullSingletonClass μ]
    {A : ℝ} (hA : A ≠ 0) :
    NullSingletonClass (μ.map (fun x : ℝ => ((A * x : ℝ) : UnitAddCircle))) := by
  constructor
  intro z
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton z)]
  exact (countable_fiber_circle_mul hA z).measure_zero μ

/-- Independence is preserved when either disjoint coordinate family is infinite. -/
theorem independent_poisson_subfamilies {ι κ ν : Type*} [Countable ι]
    (rate : ι → ℝ≥0) (f : κ → ι) (g : ν → ι)
    (hdis : ∀ k l, f k ≠ g l) :
    IndepFun (fun ω : ι → ℕ => fun k => ω (f k))
      (fun ω : ι → ℕ => fun l => ω (g l)) (poissonCircleProduct rate) := by
  classical
  apply IndepFun.process_indepFun_process (fun _ => by fun_prop) (fun _ => by fun_prop)
  intro I J
  let S : Finset ι := I.image f
  let T : Finset ι := J.image g
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hiS hiT
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hiS
    obtain ⟨l, hl, hlf⟩ := Finset.mem_image.mp hiT
    exact hdis k l hlf.symm
  have h := (independent_poissonCircle_coordinates rate).indepFun_finset S T hST
    (fun _ => by fun_prop)
  let F : ((i : S) → ℕ) → ((k : I) → ℕ) :=
    fun v k => v ⟨f k, Finset.mem_image.mpr ⟨k, k.property, rfl⟩⟩
  let G : ((i : T) → ℕ) → ((l : J) → ℕ) :=
    fun v l => v ⟨g l, Finset.mem_image.mpr ⟨l, l.property, rfl⟩⟩
  exact h.comp (φ := F) (ψ := G) (by fun_prop) (by fun_prop)

/-- Adding an independent circle variable cannot create atoms. -/
theorem nullSingletonClass_map_add_of_indep {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → UnitAddCircle}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    [NullSingletonClass (P.map X)] :
    NullSingletonClass (P.map (fun ω => X ω + Y ω)) := by
  haveI : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hmap : P.map (fun ω => X ω + Y ω) =
      ((P.map X).prod (P.map Y)).map (fun p : UnitAddCircle × UnitAddCircle => p.1 + p.2) := by
    rw [← hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
      Measure.map_map (by fun_prop) (hX.prodMk hY)]
    rfl
  rw [hmap]
  constructor
  intro z
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton z),
    Measure.prod_apply_symm ((measurableSet_singleton z).preimage (by fun_prop))]
  have heq (y : UnitAddCircle) :
      (fun x : UnitAddCircle => (x, y)) ⁻¹'
        ((fun p : UnitAddCircle × UnitAddCircle => p.1 + p.2) ⁻¹' {z}) = {z - y} := by
    ext x
    change x + y = z ↔ x = z - y
    exact eq_sub_iff_add_eq.symm
  simp only [heq, measure_singleton, lintegral_zero]

/-- Selecting an injective constant-rate family gives its literal i.i.d. product law. -/
theorem poissonCircleProduct_map_subfamily {ι : Type*} [Countable ι]
    (rate : ι → ℝ≥0) (f : ℕ → ι) (hf : Function.Injective f)
    (lam : ℝ≥0) (hlam : ∀ k, rate (f k) = lam) :
    (poissonCircleProduct rate).map (fun ω : ι → ℕ => fun k => ω (f k)) =
      columnProduct (poissonMeasure lam) := by
  unfold poissonCircleProduct
  rw [Measure.map_infinitePi_infinitePi_of_inj hf]
  simp only [hlam, columnProduct]

/-- A nonzero geometrically weighted constant-rate subfamily forces absence of atoms
for the entire literal Poisson circle sum, regardless of all remaining jumps. -/
theorem poissonCircleLaw_nullSingletonClass_of_geometric_subfamily
    {ι : Type*} [Countable ι] (rate : ι → ℝ≥0) (jump : ι → ℝ)
    (hmoment : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖))
    (f : ℕ → ι) (hf : Function.Injective f) (lam : ℝ≥0) (hlampos : 0 < lam)
    (hlam : ∀ k, rate (f k) = lam) {A b : ℝ} (hA : A ≠ 0) (hb : 1 < b)
    (hjump : ∀ k, jump (f k) = A / b ^ k) :
    NullSingletonClass (poissonCircleLaw rate jump) := by
  classical
  let P := poissonCircleProduct rate
  let sample : (ι → ℕ) → (ℕ → ℕ) := fun ω k => ω (f k)
  let C := {i : ι // i ∉ Set.range f}
  let X : (ι → ℕ) → UnitAddCircle := fun ω =>
    ((A * b * geometricPoissonSeries b (sample ω) : ℝ) : UnitAddCircle)
  let Y : (ι → ℕ) → UnitAddCircle := fun ω =>
    ∑' i : C, poissonCircleTerm jump i ω
  have hb0 : b ≠ 0 := ne_of_gt (lt_trans zero_lt_one hb)
  have hmSample : Measurable sample := by fun_prop
  have hmX : Measurable X := by
    dsimp [X]
    fun_prop
  have hmY : Measurable Y := by
    exact Measurable.tsum (fun i : C => measurable_poissonCircleTerm jump i)
  have hsample : P.map sample = columnProduct (poissonMeasure lam) :=
    poissonCircleProduct_map_subfamily rate f hf lam hlam
  have hXlaw : P.map X = (geometricPoissonLaw lam b).map
      (fun x : ℝ => ((A * b * x : ℝ) : UnitAddCircle)) := by
    calc
      P.map X = (P.map sample).map (fun ω : ℕ → ℕ =>
          ((A * b * geometricPoissonSeries b ω : ℝ) : UnitAddCircle)) := by
        rw [Measure.map_map (by fun_prop) hmSample]
        rfl
      _ = _ := by
        rw [hsample, geometricPoissonLaw, Measure.map_map (by fun_prop)
          (measurable_geometricPoissonSeries b)]
        rfl
  haveI : NullSingletonClass (geometricPoissonLaw lam b) :=
    geometricPoissonLaw_nullSingletonClass lam hlampos hb
  haveI : NullSingletonClass (P.map X) := by
    rw [hXlaw]
    exact nullSingletonClass_map_circle_mul _ (mul_ne_zero hA hb0)
  have hind : IndepFun X Y P := by
    have hi := independent_poisson_subfamilies rate f (fun i : C => (i : ι))
      (fun k i hki => i.property ⟨k, hki⟩)
    exact hi.comp
      (φ := fun ω : ℕ → ℕ => ((A * b * geometricPoissonSeries b ω : ℝ) : UnitAddCircle))
      (ψ := poissonCircleSeries (fun i : C => jump i)) (by fun_prop) (by fun_prop)
  have hgeom : ∀ᵐ ω ∂P, Summable (fun k => geometricPoissonTerm b k (sample ω)) := by
    apply ae_of_ae_map (μ := P) (p := fun u : ℕ → ℕ =>
      Summable (fun k => geometricPoissonTerm b k u)) hmSample.aemeasurable
    rw [hsample]
    exact summable_geometricPoissonTerm_ae lam hb
  have hsum : poissonCircleSeries jump =ᵐ[P] (fun ω => X ω + Y ω) := by
    filter_upwards [poissonCircleTerm_summable_ae rate jump hmoment, hgeom] with ω hω hωgeom
    have hsub : (∑' k, poissonCircleTerm jump (f k) ω) = X ω := by
      have hq := (hωgeom.hasSum.mul_left (A * b)).map
        (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
        (AddCircle.continuous_mk' (1 : ℝ))
      have ht (k : ℕ) : poissonCircleTerm jump (f k) ω =
          (((A * b) * geometricPoissonTerm b k (sample ω) : ℝ) : UnitAddCircle) := by
        unfold poissonCircleTerm geometricPoissonTerm
        rw [hjump k]
        congr 1
        dsimp [sample]
        rw [pow_succ]
        field_simp
      change HasSum (fun k => (((A * b) * geometricPoissonTerm b k (sample ω) : ℝ) :
        UnitAddCircle)) (X ω) at hq
      simpa only [ht] using hq.tsum_eq
    have hsplit := hω.tsum_subtype_add_tsum_subtype_compl (Set.range f)
    have heq : (∑' i : Set.range f, poissonCircleTerm jump i ω) =
        ∑' k, poissonCircleTerm jump (f k) ω := by
      simpa using ((Equiv.ofInjective f hf).tsum_eq
        (fun i : Set.range f => poissonCircleTerm jump i ω)).symm
    rw [heq, hsub] at hsplit
    exact hsplit.symm
  have hlaw : poissonCircleLaw rate jump = P.map (fun ω => X ω + Y ω) :=
    Measure.map_congr hsum
  rw [hlaw]
  exact nullSingletonClass_map_add_of_indep P hmX hmY hind

#print axioms countable_fiber_circle_mul
#print axioms nullSingletonClass_map_circle_mul
#print axioms independent_poisson_subfamilies
#print axioms nullSingletonClass_map_add_of_indep
#print axioms poissonCircleProduct_map_subfamily
#print axioms poissonCircleLaw_nullSingletonClass_of_geometric_subfamily

end
end LambertDigits.Binary
