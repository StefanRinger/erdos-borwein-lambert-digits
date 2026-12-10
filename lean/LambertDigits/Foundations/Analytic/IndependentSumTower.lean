import LambertDigits.Foundations.Analytic.IndependentPast

/-! The original additive single-site decomposition. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory Finset
open scoped ENNReal Classical
namespace LambertDigits.Foundations.Analytic
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Paper: rem:instances (Remark F.14(a)), the actual independent sum,
its preceding/future decomposition, and the full interval-supremum product. -/
theorem independentSumTowerBound {ι : Type*} [Countable ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : ℕ) (Y : ℕ → Ω → ℝ)
    (hY : ∀ m < P, Measurable (Y m))
    (hindep : iIndepFun (fun i : Fin P => Y i.val) μ)
    (σ : ℝ) (r : ℕ → ℝ) (gap width : ℝ) (hgap : 0 < gap)
    (a b : ι → ℝ) (hab : ∀ i, a i ≤ b i) (hwidth : ∀ i, b i-a i ≤ width)
    (hsep : ∀ i j, i ≠ j → b i+gap ≤ a j ∨ b j+gap ≤ a i)
    (hrange : ∀ m < P, ∀ ω, 0 ≤ Y m ω ∧ Y m ω ≤ r m)
    (hr : ∀ m < P, r m ≤ gap/2)
    (htail : ∀ m < P, ∑ i ∈ Finset.Ico (m+1) P, r i ≤ gap/4) :
    μ.real ((fun ω => σ + ∑ m ∈ Finset.range P, Y m ω) ⁻¹' ⋃ i, Set.Icc (a i) (b i)) ≤
      ∏ m ∈ Finset.range P,
        realIntervalConcentration μ (Y m) (width + ∑ i ∈ Finset.Ico (m+1) P, r i) := by
  have hr0 (m : ℕ) (hm : m < P) : 0 ≤ r m := by
    have ha : ∀ᵐ ω ∂μ, 0 ≤ Y m ω ∧ Y m ω ≤ r m :=
      Eventually.of_forall (hrange m hm)
    obtain ⟨ω, hω⟩ := ha.exists
    exact hω.1.trans hω.2
  let D : LambertDigits.Foundations.Entropy.TowerGeometry μ ι := {
    P := P
    a := a
    b := b
    gap := gap
    width := width
    gap_pos := hgap
    interval_nonempty := hab
    interval_width := hwidth
    interval_separated := hsep
    U := fun ω => σ + ∑ m ∈ Finset.range P, Y m ω
    G := independentPast P Y
    K := fun m ω => σ + ∑ i ∈ Finset.range m, Y i ω
    Y := Y
    T := fun m ω => ∑ i ∈ Finset.Ico (m+1) P, Y i ω
    lower := fun _ _ => 0
    upper := fun m _ => r m
    tau := fun m => ∑ i ∈ Finset.Ico (m+1) P, r i
    theta := fun _ => 0
    sigma_le := fun m _ => independentPastLe P Y hY m
    tau_nonneg := by
      intro m hm
      exact Finset.sum_nonneg fun i hi => hr0 i (Finset.mem_Ico.mp hi).2
    tau_le := htail
    theta_nonneg := by intro m hm; simp
    K_measurable := by
      intro m hm
      apply Measurable.add measurable_const
      exact Finset.measurable_sum _ fun i hi =>
        measurableIndependentPast P Y m i ((Finset.mem_range.mp hi).trans hm)
          (Finset.mem_range.mp hi)
    lower_measurable := by intro m hm; exact measurable_const
    upper_measurable := by intro m hm; exact measurable_const
    decomposition := by
      intro m hm
      refine Eventually.of_forall fun ω => ⟨?_, ?_, ?_⟩
      · have hs := Finset.sum_range_add_sum_Ico (fun i => Y i ω) (Nat.succ_le_of_lt hm)
        rw [Finset.sum_range_succ] at hs
        linarith only [hs]
      · exact Finset.sum_nonneg fun i hi => (hrange i (Finset.mem_Ico.mp hi).2 ω).1
      · exact Finset.sum_le_sum fun i hi => (hrange i (Finset.mem_Ico.mp hi).2 ω).2
    Y_range := by intro m hm; exact Eventually.of_forall (hrange m hm)
    Y_width := by
      intro m hm
      exact Eventually.of_forall fun _ => ⟨hr0 m hm, by simpa using hr m hm⟩
    past_measurable := by
      intro m hm i him
      constructor
      · apply Measurable.add measurable_const
        exact Finset.measurable_sum _ fun k hk =>
          measurableIndependentPast P Y m k (((Finset.mem_range.mp hk).trans him).trans hm)
            ((Finset.mem_range.mp hk).trans him)
      · exact measurableIndependentPast P Y m i (him.trans hm) him }
  exact independentConcentrationTowerBound μ D hY (independentPastCurrent P Y hY hindep)

/-- Paper: rem:instances (Remark F.14(a)), literally U=sigma+sum f_m(zeta_m)
for arbitrary independent measurable, possibly non-discrete coordinates. -/
theorem independentTransformedSumTowerBound {ι : Type*} [Countable ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : ℕ)
    (β : ℕ → Type*) [∀ m, MeasurableSpace (β m)]
    (ζ : ∀ m, Ω → β m) (f : ∀ m, β m → ℝ)
    (hζ : ∀ m < P, Measurable (ζ m)) (hf : ∀ m < P, Measurable (f m))
    (hindep : iIndepFun (fun i : Fin P => ζ i.val) μ)
    (σ : ℝ) (r : ℕ → ℝ) (gap width : ℝ) (hgap : 0 < gap)
    (a b : ι → ℝ) (hab : ∀ i, a i ≤ b i) (hwidth : ∀ i, b i-a i ≤ width)
    (hsep : ∀ i j, i ≠ j → b i+gap ≤ a j ∨ b j+gap ≤ a i)
    (hrange : ∀ m < P, ∀ z, 0 ≤ f m z ∧ f m z ≤ r m)
    (hr : ∀ m < P, r m ≤ gap/2)
    (htail : ∀ m < P, ∑ i ∈ Finset.Ico (m+1) P, r i ≤ gap/4) :
    μ.real ((fun ω => σ + ∑ m ∈ Finset.range P, f m (ζ m ω)) ⁻¹'
      ⋃ i, Set.Icc (a i) (b i)) ≤
      ∏ m ∈ Finset.range P, realIntervalConcentration μ (fun ω => f m (ζ m ω))
        (width + ∑ i ∈ Finset.Ico (m+1) P, r i) := by
  exact independentSumTowerBound μ P (fun m ω => f m (ζ m ω))
    (fun m hm => (hf m hm).comp (hζ m hm))
    (hindep.comp (fun i : Fin P => f i.val) (fun i => hf i.val i.isLt))
    σ r gap width hgap a b hab hwidth hsep (fun m hm ω => hrange m hm (ζ m ω)) hr htail

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.independentSumTowerBound
#print axioms LambertDigits.Foundations.Analytic.independentTransformedSumTowerBound
