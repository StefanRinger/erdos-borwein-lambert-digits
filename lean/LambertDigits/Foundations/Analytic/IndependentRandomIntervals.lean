import LambertDigits.Foundations.Entropy.Tower
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Moving short intervals for arbitrary independent real pivots. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Classical
namespace LambertDigits.Foundations.Analytic
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Paper: rem:instances (Remark F.14), the conditional short-interval
bound for an independent real pivot, with no countability or discreteness hypothesis. -/
theorem independentRandomIntervalBound {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) (Y : Ω → ℝ) (hY : Measurable[mΩ] Y)
    (hindep : Indep G (MeasurableSpace.comap Y (inferInstance : MeasurableSpace ℝ)) μ)
    (δ : ℝ) (θ : ℝ≥0∞)
    (hcap : ∀ l r : ℝ, l ≤ r → r-l ≤ δ → μ (Y ⁻¹' Set.Icc l r) ≤ θ)
    (L R : Ω → ℝ) (hL : Measurable[G] L) (hR : Measurable[G] R)
    (hwidth : ∀ ω, L ω ≤ R ω ∧ R ω-L ω ≤ δ) :
    LambertDigits.Foundations.Entropy.ConditionalBound (mΩ := mΩ) μ G {ω | L ω ≤ Y ω ∧ Y ω ≤ R ω} θ := by
  letI : MeasurableSpace Ω := mΩ
  intro E hE
  let X : Ω → ℝ × ℝ × ℝ := fun ω =>
    (L ω, R ω, E.indicator (fun _ => (1 : ℝ)) ω)
  have hXG : Measurable[G] X :=
    hL.prodMk (hR.prodMk (measurable_const.indicator hE))
  have hX : Measurable X := hXG.mono hG le_rfl
  have hXY : IndepFun X Y μ := by
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro s t hs ht
    exact (Indep_iff _ _ μ).mp hindep (X ⁻¹' s) (Y ⁻¹' t)
      (hXG hs) ⟨t, ht, rfl⟩
  let S : Set (ℝ × ℝ × ℝ) := {z | z.2.2 = 1}
  let A : Set ((ℝ × ℝ × ℝ) × ℝ) := {p |
    p.1.2.2 = 1 ∧ p.1.1 ≤ p.1.2.1 ∧ p.1.2.1-p.1.1 ≤ δ ∧
      p.1.1 ≤ p.2 ∧ p.2 ≤ p.1.2.1}
  have hS : MeasurableSet S := by dsimp [S]; measurability
  have hA : MeasurableSet A := by dsimp [A]; measurability
  have hXS : μ.map X S = μ E := by
    rw [Measure.map_apply hX hS]
    congr 1
    ext ω
    by_cases h : ω ∈ E <;> simp [X, S, h]
  have hsource : μ (E ∩ {ω | L ω ≤ Y ω ∧ Y ω ≤ R ω}) =
      μ.map (fun ω => (X ω, Y ω)) A := by
    rw [Measure.map_apply (hX.prodMk hY) hA]
    congr 1
    ext ω
    have hrle : R ω ≤ δ + L ω := by linarith [(hwidth ω).2]
    by_cases h : ω ∈ E <;> simp [X, A, h, (hwidth ω).1, hrle]
  rw [hsource, hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    Measure.prod_apply hA]
  calc
    ∫⁻ z, μ.map Y (Prod.mk z ⁻¹' A) ∂μ.map X
      ≤ ∫⁻ z, S.indicator (fun _ => θ) z ∂μ.map X := by
        apply lintegral_mono
        intro z
        change μ.map Y (Prod.mk z ⁻¹' A) ≤ S.indicator (fun _ => θ) z
        by_cases hs : z ∈ S
        · by_cases hw : z.1 ≤ z.2.1 ∧ z.2.1-z.1 ≤ δ
          · have hsection : Prod.mk z ⁻¹' A = Set.Icc z.1 z.2.1 := by
              ext y
              simp only [Set.mem_preimage, A, Set.mem_setOf_eq, Set.mem_Icc]
              exact ⟨fun h => h.2.2.2, fun h => ⟨hs, hw.1, hw.2, h⟩⟩
            rw [hsection, Measure.map_apply hY measurableSet_Icc,
              Set.indicator_of_mem hs]
            exact hcap z.1 z.2.1 hw.1 hw.2
          · have hsection : Prod.mk z ⁻¹' A = ∅ := by
              ext y
              simp only [Set.mem_preimage, A, Set.mem_setOf_eq, Set.mem_empty_iff_false]
              tauto
            simp [hsection]
        · have hsection : Prod.mk z ⁻¹' A = ∅ := by
            ext y
            simp only [Set.mem_preimage, A, Set.mem_setOf_eq, Set.mem_empty_iff_false]
            exact ⟨fun h => hs h.1, False.elim⟩
          simp [hsection]
    _ = θ * μ E := by rw [lintegral_indicator_const hS, hXS]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.independentRandomIntervalBound
