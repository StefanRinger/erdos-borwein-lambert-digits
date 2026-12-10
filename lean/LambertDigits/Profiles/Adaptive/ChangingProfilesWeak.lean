import LambertDigits.Profiles.Adaptive.ChangingProfiles

/-! # The complete weak limit of the actual changing step profiles

The input vectors may have arbitrary dependence. Only their complete joint
weak limit and its atomless coordinate marginals are used.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Classical Topology ENNReal
namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem changingMapsPortmanteau {r : ℕ}
    {μ : ProbabilityMeasure (Fin r → ℝ)} {μs : ℕ → ProbabilityMeasure (Fin r → ℝ)}
    (hμ : Tendsto μs atTop (𝓝 μ))
    {fs : ℕ → (Fin r → ℝ) → (Fin r → ℤ)} {f : (Fin r → ℝ) → (Fin r → ℤ)}
    (hfs : ∀ i, Measurable (fs i)) (hf : Measurable f)
    {C : Set (Fin r → ℝ)} (hC : MeasurableSet C) (hCnull : (μ : Measure _) Cᶜ = 0)
    (hlokal : ∀ x ∈ C, ∃ U : Set (Fin r → ℝ), IsOpen U ∧ x ∈ U ∧
      ∀ᶠ i : ℕ in atTop, ∀ y ∈ U, fs i y = f x) :
    Tendsto (fun i => (μs i).map (fs i)) atTop
      (𝓝 (μ.map f)) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G hG
  rw [ProbabilityMeasure.map_apply' μ hf.aemeasurable hG.measurableSet]
  apply (le_liminf_iff).mpr
  intro q hq
  let A : Set (Fin r → ℝ) := f ⁻¹' G ∩ C
  have hA : MeasurableSet A := (hG.measurableSet.preimage hf).inter hC
  have hAmass : (μ : Measure _) A = (μ : Measure _) (f ⁻¹' G) :=
    measure_inter_conull hCnull
  obtain ⟨K,hKA,hK,hqK⟩ := hA.exists_lt_isCompact (μ := (μ : Measure (Fin r → ℝ))) (r := q)
    (by rw [hAmass]; exact hq)
  choose U hU hxU hst using fun x : K => hlokal x (hKA x.property).2
  have hcover : K ⊆ ⋃ x : K, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover U hU hcover
  let V : Set (Fin r → ℝ) := ⋃ x ∈ T, U x
  have hVopen : IsOpen V := isOpen_iUnion fun x => isOpen_iUnion fun _ => hU x
  have hqV : q < (μ : Measure _) V := hqK.trans_le (measure_mono hT)
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hVopen
  have hprob : ∀ᶠ i : ℕ in atTop, q < (μs i : Measure _) V :=
    eventually_lt_of_lt_liminf (hqV.trans_le hlim)
  have hinc : ∀ᶠ i : ℕ in atTop, V ⊆ fs i ⁻¹' G := by
    filter_upwards [(Filter.eventually_all_finset T).mpr (fun x _ => hst x)] with i hi
    intro y hy
    obtain ⟨x,hx,hyU⟩ := mem_iUnion₂.mp hy
    change fs i y ∈ G
    rw [hi x hx y hyU]
    exact (hKA x.property).1
  filter_upwards [hprob,hinc] with i hi hsub
  rw [ProbabilityMeasure.map_apply' (μs i) (hfs i).aemeasurable hG.measurableSet]
  exact hi.trans_le (measure_mono hsub)

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem profileVectorContinuityConull {r : ℕ} {g : ℝ → ℤ} (hg : Monotone g)
    (μ : ProbabilityMeasure (Fin r → ℝ))
    (hatom : ∀ j : Fin r, NullSingletonClass (Measure.map (fun x : Fin r → ℝ => x j)
      (μ : Measure (Fin r → ℝ)))) :
    MeasurableSet {x : Fin r → ℝ | ∀ j, ContinuousAt g (x j)} ∧
      (μ : Measure _) {x : Fin r → ℝ | ∀ j, ContinuousAt g (x j)}ᶜ = 0 := by
  have hdisc := hg.countable_not_continuousAt
  have hmeas : MeasurableSet {z : ℝ | ¬ ContinuousAt g z} := hdisc.measurableSet
  constructor
  · have heq : {x : Fin r → ℝ | ∀ j, ContinuousAt g (x j)} =
        ⋂ j : Fin r, (fun x : Fin r → ℝ => x j) ⁻¹' {z : ℝ | ¬ ContinuousAt g z}ᶜ := by
      ext x
      simp
    rw [heq]
    exact MeasurableSet.iInter fun j => hmeas.compl.preimage (measurable_pi_apply j)
  · have hj (j : Fin r) : ∀ᵐ (x : Fin r → ℝ) ∂(μ : Measure (Fin r → ℝ)),
        ContinuousAt g (x j) := by
      letI := hatom j
      apply ae_iff.mpr
      have hz := hdisc.measure_zero (Measure.map (fun x : Fin r → ℝ => x j) (μ : Measure _))
      rw [Measure.map_apply (measurable_pi_apply j) hmeas] at hz
      exact hz
    exact ae_iff.mp (ae_all_iff.mpr hj)

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem changingProfilesWeakLimit {r : ℕ}
    {F : ℕ → ℝ → ℤ} {σ : ℕ → ℕ} {g : ℝ → ℤ}
    (hF : ∀ i, Measurable (F i)) (hg : Monotone g)
    (hstab : StabilizesOnConstantIntervals F σ g)
    {μ : ProbabilityMeasure (Fin r → ℝ)} {μs : ℕ → ProbabilityMeasure (Fin r → ℝ)}
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hatom : ∀ j : Fin r, NullSingletonClass (Measure.map (fun x : Fin r → ℝ => x j)
      (μ : Measure (Fin r → ℝ)))) :
    Tendsto (fun i => (μs i).map (fun x : Fin r → ℝ => fun j => F (σ i) (x j)))
      atTop (𝓝 (μ.map (fun x : Fin r → ℝ => fun j => g (x j)))) := by
  obtain ⟨hC,hnull⟩ := profileVectorContinuityConull hg μ hatom
  apply changingMapsPortmanteau hμ
    (fun i => Measurable.of_eval fun j => (hF (σ i)).comp (measurable_pi_apply j))
    (Measurable.of_eval fun j => hg.measurable.comp (measurable_pi_apply j)) hC hnull
  intro x hx
  exact profileVectorLocallyUniform hg hstab hx

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.changingMapsPortmanteau
#print axioms LambertDigits.Profiles.Adaptive.profileVectorContinuityConull
#print axioms LambertDigits.Profiles.Adaptive.changingProfilesWeakLimit
