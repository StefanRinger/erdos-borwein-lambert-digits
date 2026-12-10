import LambertDigits.Profiles.Adaptive.SourceMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Bounded nonnegative counter tests on the actual joint coupling

The full vector mismatch is charged once. No probabilistic independence
is asserted for the original source or its remainder.
-/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Finset Real
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Averages
open scoped Classical Topology BigOperators NNReal
namespace LambertDigits.Profiles.Adaptive
open DiscreteLaw
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Step 3.
A bounded nonnegative test changes by at most M on its true mismatch event.
-/
theorem boundedIntegralTransfer {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F G : Ω → ℝ) (E : Ω → Prop)
    {M : ℝ} (hM : 0 ≤ M) (hFmeas : Measurable F) (hGmeas : Measurable G)
    (hEmeas : MeasurableSet {ω | E ω})
    (hF : ∀ ω, 0 ≤ F ω ∧ F ω ≤ M) (hG : ∀ ω, 0 ≤ G ω ∧ G ω ≤ M)
    (heq : ∀ ω, ¬ E ω → F ω = G ω) :
    (∫ ω, F ω ∂P) ≤ (∫ ω, G ω ∂P) + M * P.real {ω | E ω} := by
  have hIF : Integrable F P := (integrable_const M).mono' hFmeas.aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hF ω).1] using (hF ω).2)
  have hIG : Integrable G P := (integrable_const M).mono' hGmeas.aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hG ω).1] using (hG ω).2)
  let H : Ω → ℝ := {ω | E ω}.indicator (fun _ => M)
  have hIH : Integrable H P := (integrable_const M).indicator hEmeas
  have hpoint : ∀ ω, F ω ≤ G ω + H ω := by
    intro ω
    by_cases h : E ω
    · have hval : H ω = M := by simp only [H, Set.indicator, Set.mem_setOf_eq, if_pos h]
      rw [hval]
      exact (hF ω).2.trans (le_add_of_nonneg_left (hG ω).1)
    · have hval : H ω = 0 := by simp only [H, Set.indicator, Set.mem_setOf_eq, if_neg h, Pi.zero_apply]
      rw [heq ω h, hval, add_zero]
  calc
    _ ≤ ∫ ω, G ω + H ω ∂P := integral_mono hIF (hIG.add hIH) hpoint
    _ = _ := by
      rw [integral_add hIG hIH]
      have hI : (∫ ω, H ω ∂P) = P.real {ω | E ω} * M := by
        simpa only [H, smul_eq_mul] using integral_indicator_const (μ := P) M hEmeas
      rw [hI, mul_comm]

namespace Window
open LambertDigits.Arithmetic.Model.PaperParameter (lambda)

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The real integral is the original finite sample mean, with exact normalization.
-/
theorem sourceMeasureRealIntegral (Y : ℝ) (hY : 2 ≤ Y) (A : ℕ → ℝ) :
    (∫ n : ℕ, A n ∂sourceMeasure Y hY) = (sourceSample Y hY).mean A := by
  unfold sourceMeasure
  rw [integralToMeasure, tsum_eq_sum (s := source Y)]
  · simp only [sourceSample, Sample.mean, Sample.uniformOn]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [DiscreteDistribution.uniform_finset_law_mass, if_pos hn, smul_eq_mul]
  · intro n hn
    simp only [DiscreteDistribution.uniform_finset_law_mass, if_neg hn, zero_smul]

/-- Paper: prop:bounded (Proposition F.33), Step 3.
A genuine bounded counter test is transferred to its exact Poisson law,
with the single full-vector discrepancy 4M/λ⁴.
-/
theorem boundedCounterTest {B : ℕ} {Y : ℝ} (hY : 2 ≤ Y)
    (C : ArithmeticCoupling Y (lambda Y) 1 (offsets B Y) (primeWindow Y) (0 : Fin 1))
    (j : Offset (offsets B Y)) (F : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ n, 0 ≤ F n ∧ F n ≤ M) :
    (sourceSample Y hY).mean (fun n => F (count (offsets B Y) (primeWindow Y) n j)) ≤
      (∫ k : ℕ, F k ∂poissonMeasure ⟨mu Y, muNonneg Y⟩) + M * (4 / lambda Y ^ 4) := by
  let E := fun nz : ℕ × (Offset (offsets B Y) → ℕ) =>
    count (offsets B Y) (primeWindow Y) nz.1 ≠ nz.2
  have hbound := boundedIntegralTransfer (toMeasure C.law)
    (fun nz => F (count (offsets B Y) (primeWindow Y) nz.1 j))
    (fun nz => F (nz.2 j)) E hM
    (measurable_of_countable _) (measurable_of_countable _)
    (Set.to_countable _).measurableSet (fun nz => hF _) (fun nz => hF _)
    (fun nz h => by rw [not_ne_iff.mp h])
  have hleft : (∫ nz, F (count (offsets B Y) (primeWindow Y) nz.1 j) ∂toMeasure C.law) =
      (sourceSample Y hY).mean (fun n => F (count (offsets B Y) (primeWindow Y) n j)) := by
    rw [← sourceMeasureRealIntegral Y hY, ← couplingSourceMeasure hY C,
      integral_map measurable_fst.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  have hright : (∫ nz, F (nz.2 j) ∂toMeasure C.law) =
      ∫ k : ℕ, F k ∂poissonMeasure ⟨mu Y, muNonneg Y⟩ := by
    rw [← poissonDistributionToMeasure, ← couplingPoissonCoordinate C j,
      toMeasureMap, integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
  rw [hleft, hright, toMeasureRealEvent] at hbound
  exact hbound.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left C.error hM))

end Window
end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.boundedIntegralTransfer
#print axioms LambertDigits.Profiles.Adaptive.Window.sourceMeasureRealIntegral
#print axioms LambertDigits.Profiles.Adaptive.Window.boundedCounterTest
