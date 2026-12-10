import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Slutsky with the actual changing joint sources

The auxiliary product preserves every full within-scale joint law.
No independence between the arithmetic model and its remainder is assumed.
-/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive

set_option backward.isDefEq.respectTransparency false

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
  (μ : (i : ℕ) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Paper: prop:bounded (Proposition F.33), Step 2. Full-law transport on changing sources.
-/
theorem productSourceJointLaw {F : Type*} [MeasurableSpace F]
    (i : ℕ) (X : Ω i → F) (hX : Measurable X) :
    (Measure.infinitePi μ).map (fun ω => X (ω i)) = (μ i).map X := by
  calc
    (Measure.infinitePi μ).map (fun ω => X (ω i)) =
        ((Measure.infinitePi μ).map (Function.eval i)).map X := by
      simpa only [Function.comp_def] using
        (Measure.map_map hX (measurable_pi_apply i)).symm
    _ = (μ i).map X := by rw [Measure.infinitePi_map_eval]

/-- Paper: prop:bounded (Proposition F.33), Step 2. Full-law transport on changing sources.
-/
theorem productSourceEvent (i : ℕ) (E : Set (Ω i))
    (hE : MeasurableSet E) :
    (Measure.infinitePi μ).real {ω | ω i ∈ E} = (μ i).real E := by
  have h := map_measureReal_apply (μ := Measure.infinitePi μ)
    (measurable_pi_apply i) hE
  rw [Measure.infinitePi_map_eval] at h
  exact h.symm

/-- Paper: prop:bounded (Proposition F.33), Step 2. Full-law transport on changing sources.
-/
theorem distributionOnProductSource
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : (i : ℕ) → Ω i → E} {Z : Ω' → E}
    (hX : ∀ i, Measurable (X i))
    (hlim : TendstoInDistribution X atTop Z μ ν) :
    TendstoInDistribution (fun i (ω : (j : ℕ) → Ω j) => X i (ω i))
      atTop Z (fun _ => Measure.infinitePi μ) ν := by
  refine ⟨fun i => ((hX i).comp (measurable_pi_apply i)).aemeasurable,
    hlim.aemeasurable_limit, ?_⟩
  apply hlim.tendsto.congr
  intro i
  apply Subtype.ext
  exact (productSourceJointLaw μ i (X i) (hX i)).symm

/-- Paper: prop:bounded (Proposition F.33), Step 2. Full-law transport on changing sources.
-/
theorem distributionFromProductSource
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : (i : ℕ) → Ω i → E} {Z : Ω' → E}
    (hX : ∀ i, Measurable (X i))
    (hlim : TendstoInDistribution
      (fun i (ω : (j : ℕ) → Ω j) => X i (ω i))
      atTop Z (fun _ => Measure.infinitePi μ) ν) :
    TendstoInDistribution X atTop Z μ ν := by
  refine ⟨fun i => (hX i).aemeasurable, hlim.aemeasurable_limit, ?_⟩
  apply hlim.tendsto.congr
  intro i
  apply Subtype.ext
  exact productSourceJointLaw μ i (X i) (hX i)

/-- Paper: prop:bounded (Proposition F.33), Step 2. Full-law transport on changing sources.
-/
theorem slutskyChangingSources
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [SecondCountableTopology E] [BorelSpace E]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X Y : (i : ℕ) → Ω i → E} {Z : Ω' → E}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXZ : TendstoInDistribution X atTop Z μ ν)
    (hfehler : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => (μ i).real {ω | ε ≤ ‖Y i ω - X i ω‖}) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z μ ν := by
  let P : Measure ((i : ℕ) → Ω i) := Measure.infinitePi μ
  let Xh : ℕ → ((i : ℕ) → Ω i) → E := fun i ω => X i (ω i)
  let Yh : ℕ → ((i : ℕ) → Ω i) → E := fun i ω => Y i (ω i)
  have hXh : TendstoInDistribution Xh atTop Z (fun _ => P) ν :=
    distributionOnProductSource μ hX hXZ
  have hdiff : TendstoInMeasure P (Yh - Xh) atTop 0 := by
    apply tendstoInMeasure_iff_measureReal_norm.mpr
    intro ε hε
    have htransfer : ∀ i,
        (μ i).real {ω | ε ≤ ‖Y i ω - X i ω‖} =
          P.real {ω | ε ≤ ‖(Yh - Xh) i ω - (0 : E)‖} := by
      intro i
      have hmeas : MeasurableSet {ω : Ω i | ε ≤ ‖Y i ω - X i ω‖} := by
        exact measurableSet_le measurable_const ((hY i).sub (hX i)).norm
      simpa only [P, Xh, Yh, Pi.sub_apply, sub_zero, Set.mem_setOf_eq] using
        (productSourceEvent μ i {ω | ε ≤ ‖Y i ω - X i ω‖} hmeas).symm
    exact (hfehler ε hε).congr htransfer
  have hYh : ∀ i, AEMeasurable (Yh i) P :=
    fun i => ((hY i).comp (measurable_pi_apply i)).aemeasurable
  have hlim : TendstoInDistribution Yh atTop Z (fun _ => P) ν :=
    tendstoInDistribution_of_tendstoInMeasure_sub Yh Z hXh hdiff hYh
  exact distributionFromProductSource μ hY hlim

/-- Paper: prop:bounded (Proposition F.33), Step 2. Full-law transport on changing sources.
-/
theorem slutskyChangingSourcesStrict
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [SecondCountableTopology E] [BorelSpace E]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X Y : (i : ℕ) → Ω i → E} {Z : Ω' → E}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXZ : TendstoInDistribution X atTop Z μ ν)
    (hfehler : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => (μ i).real {ω | ε < ‖Y i ω - X i ω‖}) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z μ ν := by
  apply slutskyChangingSources μ hX hY hXZ
  intro ε hε
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _
    (hfehler (ε / 2) (by positivity))
  intro i
  apply measureReal_mono _ (measure_ne_top (μ i) _)
  intro ω hω
  change ε ≤ ‖Y i ω - X i ω‖ at hω
  change ε / 2 < ‖Y i ω - X i ω‖
  linarith

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.productSourceJointLaw
#print axioms LambertDigits.Profiles.Adaptive.productSourceEvent
#print axioms LambertDigits.Profiles.Adaptive.distributionFromProductSource
#print axioms LambertDigits.Profiles.Adaptive.distributionOnProductSource
#print axioms LambertDigits.Profiles.Adaptive.slutskyChangingSources
#print axioms LambertDigits.Profiles.Adaptive.slutskyChangingSourcesStrict
