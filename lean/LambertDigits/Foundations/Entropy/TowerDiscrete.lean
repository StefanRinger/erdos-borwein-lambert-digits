import LambertDigits.Foundations.Entropy.Tower
import Mathlib.Probability.Independence.Basic

/-! # The discrete independent pivot gives T2

A countable set of separated values and a conditional atom cap give
the bound for a measurably chosen short interval. Independence from
the current σ-algebra makes the unconditional atom cap sufficient.
This connects the independent instance of Lemma to Mathlib's actual
notion of independence.

In the application to the example, the remainder value w is a fixed
parameter and μ is the reference law of the model counts.
The statement does not require independence between the model and
the actually coupled remainder; it does not replace conditioning on W.
-/

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Classical

namespace LambertDigits.Foundations.Entropy

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- A measurably chosen short interval contains at most one of the
countably many separated values. The atom cap may be conditional. -/
theorem conditionalBound_discrete_interval {ι : Type*} [Countable ι]
    {μ : Measure Ω} {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    (Y : Ω → ℝ) (v : ι → ℝ) {sep : ℝ}
    (hsep : ∀ i j, i ≠ j → v i + sep ≤ v j ∨ v j + sep ≤ v i)
    (hrange : ∀ᵐ ω ∂μ, ∃ i, Y ω = v i)
    (L R : Ω → ℝ) (hL : Measurable[G] L) (hR : Measurable[G] R)
    (hwidth : ∀ᵐ ω ∂μ, R ω - L ω < sep) (θ : ℝ≥0∞)
    (hcap : ∀ i, ConditionalBound (mΩ := mΩ) μ G {ω | Y ω = v i} θ) :
    ConditionalBound (mΩ := mΩ) μ G {ω | L ω ≤ Y ω ∧ Y ω ≤ R ω} θ := by
  letI : MeasurableSpace Ω := mΩ
  let E : ι → Set Ω := fun i => {ω | R ω - L ω < sep ∧ L ω ≤ v i ∧ v i ≤ R ω}
  let J : ι → Set Ω := fun i => {ω | Y ω = v i}
  have hE (i : ι) : MeasurableSet[G] (E i) :=
    (measurableSet_lt (hR.sub hL) measurable_const).inter
      ((measurableSet_le hL measurable_const).inter (measurableSet_le measurable_const hR))
  have hdisj : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    rcases hsep i j hij with hs | hs <;>
      linarith [hi.1, hi.2.1, hi.2.2, hj.2.1, hj.2.2]
  have hcover : ∀ᵐ ω ∂μ,
      ω ∈ {ω | L ω ≤ Y ω ∧ Y ω ≤ R ω} → ω ∈ ⋃ i, E i ∩ J i := by
    filter_upwards [hrange, hwidth] with ω hω hwidthω hinterval
    obtain ⟨i, hi⟩ := hω
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    exact ⟨⟨hwidthω, by simpa only [hi] using hinterval⟩, hi⟩
  exact conditionalBound_of_disjoint_selection (mΩ := mΩ) hG _ E J θ hE hdisj hcover hcap

/-- Independence from the current σ-algebra turns the marginal atom cap
into a conditional atom cap. -/
theorem conditionalBound_atom_of_indep {μ : Measure Ω} {G : MeasurableSpace Ω}
    (Y : Ω → ℝ)
    (hindep : Indep G (MeasurableSpace.comap Y (inferInstance : MeasurableSpace ℝ)) μ)
    (y : ℝ) (θ : ℝ≥0∞) (hcap : μ {ω | Y ω = y} ≤ θ) :
    ConditionalBound (mΩ := mΩ) μ G {ω | Y ω = y} θ := by
  letI : MeasurableSpace Ω := mΩ
  intro E hE
  have hA : MeasurableSet[MeasurableSpace.comap Y (inferInstance : MeasurableSpace ℝ)]
      {ω | Y ω = y} := by
    exact ⟨{y}, measurableSet_singleton y, rfl⟩
  rw [(Indep_iff _ _ μ).mp hindep E _ hE hA]
  calc
    μ E * μ {ω | Y ω = y} ≤ μ E * θ := mul_le_mul_right hcap _
    _ = θ * μ E := mul_comm _ _

/-- T2 for a countable independent pivot: interval endpoints may depend
arbitrarily on the known σ-algebra. -/
theorem conditionalBound_discrete_interval_of_indep {ι : Type*} [Countable ι]
    {μ : Measure Ω} {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    (Y : Ω → ℝ) (v : ι → ℝ) {sep : ℝ}
    (hindep : Indep G (MeasurableSpace.comap Y (inferInstance : MeasurableSpace ℝ)) μ)
    (hsep : ∀ i j, i ≠ j → v i + sep ≤ v j ∨ v j + sep ≤ v i)
    (hrange : ∀ᵐ ω ∂μ, ∃ i, Y ω = v i)
    (L R : Ω → ℝ) (hL : Measurable[G] L) (hR : Measurable[G] R)
    (hwidth : ∀ᵐ ω ∂μ, R ω - L ω < sep) (θ : ℝ≥0∞)
    (hcap : ∀ i, μ {ω | Y ω = v i} ≤ θ) :
    ConditionalBound (mΩ := mΩ) μ G {ω | L ω ≤ Y ω ∧ Y ω ≤ R ω} θ :=
  conditionalBound_discrete_interval (mΩ := mΩ) hG Y v hsep hrange L R hL hR hwidth θ
    (fun i => conditionalBound_atom_of_indep (mΩ := mΩ) Y hindep (v i) θ (hcap i))

/-- Data for the independent discrete instance of Lemma.
T2 itself is not assumed: the inputs are only independence, value
separation and marginal atom-mass bounds.
-/
structure DiscreteTowerData (μ : Measure Ω) (ι β : Type*)
    extends TowerGeometry μ ι where
  values : ℕ → β → ℝ
  separation : ℕ → ℝ
  short_interval : ∀ m < P, width + tau m < separation m
  values_separated : ∀ m < P, ∀ i j, i ≠ j →
    values m i + separation m ≤ values m j ∨
      values m j + separation m ≤ values m i
  Y_countable_range : ∀ m < P, ∀ᵐ ω ∂μ, ∃ i, Y m ω = values m i
  Y_independent : ∀ m < P,
    Indep (G m) (MeasurableSpace.comap (Y m) (inferInstance : MeasurableSpace ℝ)) μ
  atom_bound : ∀ m < P, ∀ i,
    μ {ω | Y m ω = values m i} ≤ ENNReal.ofReal (theta m)

/-- Established construction of the T2 data from independent discrete pivots. -/
def DiscreteTowerData.toTowerData {ι β : Type*} [Countable β] {μ : Measure Ω}
    (D : DiscreteTowerData μ ι β) : TowerData μ ι where
  toTowerGeometry := D.toTowerGeometry
  interval_bound := by
    intro m hm L R hL hR hLR
    apply conditionalBound_discrete_interval_of_indep (D.sigma_le m hm)
      (D.Y m) (D.values m) (D.Y_independent m hm) (D.values_separated m hm)
      (D.Y_countable_range m hm) L R hL hR ?_
      (ENNReal.ofReal (D.theta m)) (D.atom_bound m hm)
    exact Filter.Eventually.of_forall fun ω => by
      have h := hLR ω
      linarith [D.short_interval m hm]

/-- The independent countable-pivot instance of the local atom bound.
The final probability concerns the actual sum U. -/
theorem lem_tower_discrete {ι β : Type*} [Countable ι] [Countable β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (D : DiscreteTowerData μ ι β) :
    μ.real (D.U ⁻¹' ⋃ i, Set.Icc (D.a i) (D.b i)) ≤
      ∏ m ∈ Finset.range D.P, D.theta m := lem_tower_real D.toTowerData

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.conditionalBound_discrete_interval
#print axioms LambertDigits.Foundations.Entropy.conditionalBound_discrete_interval
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.conditionalBound_discrete_interval_of_indep
#print axioms LambertDigits.Foundations.Entropy.conditionalBound_discrete_interval_of_indep

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.lem_tower_discrete
#print axioms LambertDigits.Foundations.Entropy.lem_tower_discrete

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.DiscreteTowerData
