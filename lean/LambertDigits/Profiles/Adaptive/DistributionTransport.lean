import LambertDigits.Profiles.Adaptive.ChangingSources
import Mathlib.Tactic.FunProp

/-! # Exact joint-law and affine transport for the actual changing sources -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive

set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Step 2. Exact transport of the full joint law.
-/
theorem distributionOfEqualJointLaws
    {Ω Ξ : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, MeasurableSpace (Ξ i)]
    (μ : (i : ℕ) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : (i : ℕ) → Measure (Ξ i)) [∀ i, IsProbabilityMeasure (ν i)]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
    {X : (i : ℕ) → Ω i → E} {Y : (i : ℕ) → Ξ i → E} {Z : Ω' → E}
    (hY : ∀ i, AEMeasurable (Y i) (ν i))
    (hgesetz : ∀ i, (μ i).map (X i) = (ν i).map (Y i))
    (hlim : TendstoInDistribution X atTop Z μ P) :
    TendstoInDistribution Y atTop Z ν P := by
  refine ⟨hY, hlim.aemeasurable_limit, ?_⟩
  apply hlim.tendsto.congr
  intro i
  apply Subtype.ext
  exact hgesetz i

/-- Paper: prop:bounded (Proposition F.33), Step 2. Exact transport of the full joint law.
-/
theorem distributionEqualJointLawsIff
    {Ω Ξ : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, MeasurableSpace (Ξ i)]
    (μ : (i : ℕ) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : (i : ℕ) → Measure (Ξ i)) [∀ i, IsProbabilityMeasure (ν i)]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
    {X : (i : ℕ) → Ω i → E} {Y : (i : ℕ) → Ξ i → E} {Z : Ω' → E}
    (hX : ∀ i, AEMeasurable (X i) (μ i))
    (hY : ∀ i, AEMeasurable (Y i) (ν i))
    (hgesetz : ∀ i, (μ i).map (X i) = (ν i).map (Y i)) :
    TendstoInDistribution X atTop Z μ P ↔ TendstoInDistribution Y atTop Z ν P := by
  constructor
  · exact distributionOfEqualJointLaws μ ν hY hgesetz
  · exact distributionOfEqualJointLaws ν μ hX (fun i => (hgesetz i).symm)

/-- Paper: prop:bounded (Proposition F.33), Step 2. Exact transport of the full joint law.
-/
theorem distributionAffine
    {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : (i : ℕ) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
    (r : ℕ) {X : (i : ℕ) → Ω i → (Fin r → ℝ)} {Z : Ω' → (Fin r → ℝ)}
    (hX : ∀ i, Measurable (X i))
    (hlim : TendstoInDistribution X atTop Z μ P)
    (a b : ℕ → ℝ) {a₀ b₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    TendstoInDistribution (fun i ω j => a i * X i ω j + b i)
      atTop (fun ω j => a₀ * Z ω j + b₀) μ P := by
  let Q : Measure ((i : ℕ) → Ω i) := Measure.infinitePi μ
  have hx := distributionOnProductSource μ hX hlim
  have hc : TendstoInMeasure Q
      (fun i (_ : (j : ℕ) → Ω j) => (a i, b i)) atTop (fun _ => (a₀, b₀)) := by
    apply tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    exact Filter.Eventually.of_forall (fun _ => ha.prodMk_nhds hb)
  have hg : Continuous (fun x : (Fin r → ℝ) × (ℝ × ℝ) =>
      fun j => x.2.1 * x.1 j + x.2.2) := by fun_prop
  have h := hx.continuous_comp_prodMk_of_tendstoInMeasure_const hg hc
    (fun _ => aemeasurable_const)
  apply distributionFromProductSource μ
    (fun i => by fun_prop)
  exact h

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.distributionOfEqualJointLaws
#print axioms LambertDigits.Profiles.Adaptive.distributionEqualJointLawsIff
#print axioms LambertDigits.Profiles.Adaptive.distributionAffine
