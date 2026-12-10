import LambertDigits.Probability.InitialCellRestriction
import LambertDigits.Probability.InitialVoidMeasurable

/-!
# Integrated balances for a measurable cell restriction

The selected cell family has exactly `j` cells in each initial fiber.
The original KL budget and the actually reconditioned S₂ sum decrease
under projection. Every normalized statement explicitly uses the new
denominator `j`; count statistics pull back exactly to the selected
original cells.

Equality of original and new compensators is neither needed nor asserted.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical
open MeasureTheory Finset
namespace LambertDigits.Probability
namespace MeasurableReadField
variable {Ω : Type*} [MeasurableSpace Ω] {J j k : ℕ}
    (F : MeasurableReadField Ω J k) (μ : Measure Ω)
    (T : Ω → targetList J) (hcard : ∀ s, (T s).card = j)
    (hT : ∀ a, MeasurableSet {s | a ∈ T s})

/-- Integrability of the original budget suffices for the actual projected budget. -/
theorem cell_restriction_k_integrable
    (hK : Integrable (fun s => (F.field s).K ()) μ) :
    Integrable (fun s => ((F.cellRestriction T hcard hT).field s).K ()) μ := by
  apply hK.mono' (F.cellRestriction T hcard hT).k_measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun s => by
    rw [Real.norm_eq_abs, abs_of_nonneg
      (((F.cellRestriction T hcard hT).field s).K_nonneg ())]
    exact F.cell_restriction_k_le T hcard hT s)

/-- Averaged data processing under the unchanged original initial mixture. -/
theorem cell_restriction_k_mean_le
    (hK : Integrable (fun s => (F.field s).K ()) μ) :
    (F.cellRestriction T hcard hT).kMean μ ≤ F.kMean μ :=
  integral_mono (F.cell_restriction_k_integrable μ T hcard hT hK) hK
    (F.cell_restriction_k_le T hcard hT)

/-- The decrease of S₂ uses the coarser projected list filtration. -/
theorem cell_restriction_s2_mean_le [IsFiniteMeasure μ] :
    (F.cellRestriction T hcard hT).s2Mean μ ≤ F.s2Mean μ :=
  integral_mono ((F.cellRestriction T hcard hT).S2_integrable μ)
    (F.S2_integrable μ) (F.cell_restriction_s2_le T hcard hT)

/-- Both KL sides are divided by the same new cell count. -/
theorem cell_restriction_k_mean_div_le
    (hK : Integrable (fun s => (F.field s).K ()) μ) :
    (F.cellRestriction T hcard hT).kMean μ / (j : ℝ) ≤ F.kMean μ / (j : ℝ) :=
  div_le_div_of_nonneg_right (F.cell_restriction_k_mean_le μ T hcard hT hK)
    (Nat.cast_nonneg j)

/-- The co-degree factor remains separate from S₂; the denominator is already j. -/
theorem cell_restriction_c_k_mean_div_le
    (hK : Integrable (fun s => (F.field s).K ()) μ) (c : ℝ) (hc : 0 ≤ c) :
    c * (F.cellRestriction T hcard hT).kMean μ / (j : ℝ) ≤
      c * F.kMean μ / (j : ℝ) :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (F.cell_restriction_k_mean_le μ T hcard hT hK) hc)
    (Nat.cast_nonneg j)

/-- S₂ remains a separate error term with the new denominator j. -/
theorem cell_restriction_s2_mean_div_le [IsFiniteMeasure μ] :
    (F.cellRestriction T hcard hT).s2Mean μ / (j : ℝ) ≤ F.s2Mean μ / (j : ℝ) :=
  div_le_div_of_nonneg_right (F.cell_restriction_s2_mean_le μ T hcard hT)
    (Nat.cast_nonneg j)

include hT in
/-- A fixed test of the selected count vector is integrable. -/
theorem cell_restriction_count_integrable [IsProbabilityMeasure μ] (h : (Fin j → ℝ) → ℝ) :
    Integrable (fun s => expectation ((F.field s).P ())
      (fun x => h (fun a => N x (cellEmbedding T hcard s a)))) μ := by
  have heq : (fun s => expectation ((F.field s).P ())
      (fun x => h (fun a => N x (cellEmbedding T hcard s a)))) =
      (fun s => expectation (((F.cellRestriction T hcard hT).field s).P ())
        (fun y => h (N y))) := by
    funext s
    exact (F.cell_restriction_counter_law T hcard hT s h).symm
  rw [heq]
  exact (F.cellRestriction T hcard hT).expectation_constant_integrable μ (fun y => h (N y))

/-- The exact mixed law for every fixed test of the new count vector. -/
theorem cell_restriction_count_mean (h : (Fin j → ℝ) → ℝ) :
    (∫ s, expectation (((F.cellRestriction T hcard hT).field s).P ())
      (fun y => h (N y)) ∂μ) =
      ∫ s, expectation ((F.field s).P ())
        (fun x => h (fun a => N x (cellEmbedding T hcard s a))) ∂μ :=
  integral_congr_ae (Filter.Eventually.of_forall
    (fun s => F.cell_restriction_counter_law T hcard hT s h))

/-- An arbitrary fixed scalar count statistic sums exactly over T(s). -/
theorem cell_restriction_cell_sum (s : Ω) (g : ℝ → ℝ) :
    (∑ a : Fin j, expectation (((F.cellRestriction T hcard hT).field s).P ())
      (fun y => g (N y a))) =
      ∑ a ∈ T s, expectation ((F.field s).P ()) (fun x => g (N x a)) := by
  calc
    _ = ∑ a : Fin j, expectation ((F.field s).P ())
        (fun x => g (N x (cellEmbedding T hcard s a))) := by
      apply Finset.sum_congr rfl
      intro a _
      exact F.cell_restriction_counter_law T hcard hT s (fun v => g (v a))
    _ = _ := sum_cell_embedding T hcard s
      (fun a => expectation ((F.field s).P ()) (fun x => g (N x a)))

include hcard hT in
/-- The count statistic restricted to T(s) is integrable under the initial mixture. -/
theorem cell_restriction_cell_sum_integrable [IsProbabilityMeasure μ] (g : ℝ → ℝ) :
    Integrable (fun s => ∑ a ∈ T s,
      expectation ((F.field s).P ()) (fun x => g (N x a))) μ := by
  have heq : (fun s => ∑ a ∈ T s,
      expectation ((F.field s).P ()) (fun x => g (N x a))) =
      (fun s => ∑ a : Fin j, expectation (((F.cellRestriction T hcard hT).field s).P ())
        (fun y => g (N y a))) := by
    funext s
    exact (F.cell_restriction_cell_sum T hcard hT s g).symm
  rw [heq]
  exact integrable_finsetSum _ (fun a _ =>
    (F.cellRestriction T hcard hT).expectation_constant_integrable μ (fun y => g (N y a)))

/-- The actual mean intensity uses only the new denominator j. -/
theorem cell_restriction_b_mean :
    (F.cellRestriction T hcard hT).bMean μ =
      (∫ s, ∑ a ∈ T s, expectation ((F.field s).P ()) (fun x => N x a) ∂μ) / (j : ℝ) := by
  unfold bMean
  calc
    _ = ∫ s, (∑ a ∈ T s, expectation ((F.field s).P ()) (fun x => N x a)) / (j : ℝ) ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro s
      simp only [ReadField.b, Fintype.sum_unique,
        (F.cellRestriction T hcard hT).unit_π, one_mul]
      rw [F.cell_restriction_cell_sum T hcard hT s (fun t => t)]
    _ = _ := integral_div _ _

/-- The mixed void fraction is likewise normalized by j rather than J. -/
theorem cell_restriction_empty_mean :
    (F.cellRestriction T hcard hT).emptyMean μ =
      (∫ s, ∑ a ∈ T s, expectation ((F.field s).P ())
        (fun x => if N x a = 0 then 1 else 0) ∂μ) / (j : ℝ) := by
  unfold emptyMean
  calc
    _ = ∫ s, (∑ a ∈ T s, expectation ((F.field s).P ())
        (fun x => if N x a = 0 then 1 else 0)) / (j : ℝ) ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro s
      simp only [ReadField.empty, Fintype.sum_unique,
        (F.cellRestriction T hcard hT).unit_π, one_mul]
      rw [F.cell_restriction_cell_sum T hcard hT s (fun t => if t = 0 then 1 else 0)]
    _ = _ := integral_div _ _

/-- The ordered pair count is restricted exactly, without hidden normalization. -/
theorem cell_restriction_p2_mean :
    (F.cellRestriction T hcard hT).p2Mean μ =
      ∫ s, ∑ a ∈ T s, expectation ((F.field s).P ())
        (fun x => N x a * (N x a - 1)) ∂μ := by
  unfold p2Mean
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  simp only [ReadField.P2, Fintype.sum_unique,
    (F.cellRestriction T hcard hT).unit_π, one_mul]
  exact F.cell_restriction_cell_sum T hcard hT s (fun t => t * (t - 1))

include hT in
/-- An initially measurable target vector remains measurable after canonical selection. -/
theorem cell_restriction_target_measurable (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a)) (a : Fin j) :
    Measurable (fun s => lam s (cellEmbedding T hcard s a)) := by
  have hm : Measurable (fun s => ∑ b : Fin J,
      if cellEmbedding T hcard s a = b then lam s b else 0) :=
    Finset.measurable_sum _ (fun b _ => Measurable.ite
      (measurableSet_eq_fun (cell_embedding_measurable T hcard hT a) measurable_const)
      (hlam b) measurable_const)
  simpa using hm

/-- The target-weighted first moment uses the actually selected counts. -/
theorem cell_restriction_flambda_fiber (lam : Ω → Fin J → ℝ) (s : Ω) :
    ((F.cellRestriction T hcard hT).field s).Flambda
      (fun _ a => lam s (cellEmbedding T hcard s a)) =
      ∑ a ∈ T s, lam s a * expectation ((F.field s).P ()) (fun x => N x a) := by
  rw [cell_restriction_field, ReadField.cell_restriction_flambda]
  simp only [Fintype.sum_unique, F.unit_π, one_mul]
  exact sum_cell_embedding T hcard s
    (fun a => lam s a * expectation ((F.field s).P ()) (fun x => N x a))

/-- The target square is restricted exactly to the same cell family fixed in advance. -/
theorem cell_restriction_qlambda_fiber (lam : Ω → Fin J → ℝ) (s : Ω) :
    ((F.cellRestriction T hcard hT).field s).Qlambda
      (fun _ a => lam s (cellEmbedding T hcard s a)) =
      ∑ a ∈ T s, (lam s a)^2 := by
  simp only [ReadField.Qlambda, Fintype.sum_unique,
    (F.cellRestriction T hcard hT).unit_π, one_mul]
  exact sum_cell_embedding T hcard s (fun a => (lam s a)^2)

/-- The exact integrated first target moment, without equality of compensators. -/
theorem cell_restriction_flambda_mean (lam : Ω → Fin J → ℝ) :
    (F.cellRestriction T hcard hT).flambdaMean μ
      (fun s a => lam s (cellEmbedding T hcard s a)) =
      ∫ s, ∑ a ∈ T s, lam s a * expectation ((F.field s).P ()) (fun x => N x a) ∂μ :=
  integral_congr_ae (Filter.Eventually.of_forall
    (fun s => F.cell_restriction_flambda_fiber T hcard hT lam s))

/-- The exact integrated target square. -/
theorem cell_restriction_qlambda_mean (lam : Ω → Fin J → ℝ) :
    (F.cellRestriction T hcard hT).qlambdaMean μ
      (fun s a => lam s (cellEmbedding T hcard s a)) =
      ∫ s, ∑ a ∈ T s, (lam s a)^2 ∂μ :=
  integral_congr_ae (Filter.Eventually.of_forall
    (fun s => F.cell_restriction_qlambda_fiber T hcard hT lam s))

include hcard hT in
/-- The usual bounded measurable target choice also suffices for the selected first moment. -/
theorem cell_restriction_flambda_integrable [IsProbabilityMeasure μ]
    (lam : Ω → Fin J → ℝ) (hlam : ∀ a, Measurable (fun s => lam s a)) {L : ℝ}
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L) :
    Integrable (fun s => ∑ a ∈ T s,
      lam s a * expectation ((F.field s).P ()) (fun x => N x a)) μ := by
  have h := (F.cellRestriction T hcard hT).Flambda_integrable μ
    (fun s a => lam s (cellEmbedding T hcard s a))
    (cell_restriction_target_measurable T hcard hT lam hlam)
    (fun s a => hlam0 s _) (fun s a => hlamL s _)
  exact h.congr (Filter.Eventually.of_forall
    (fun s => F.cell_restriction_flambda_fiber T hcard hT lam s))

include F hcard hT in
/-- The selected target square likewise remains integrable. -/
theorem cell_restriction_qlambda_integrable [IsProbabilityMeasure μ]
    (lam : Ω → Fin J → ℝ) (hlam : ∀ a, Measurable (fun s => lam s a)) {L : ℝ}
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L) :
    Integrable (fun s => ∑ a ∈ T s, (lam s a)^2) μ := by
  have h := (F.cellRestriction T hcard hT).Qlambda_integrable μ
    (fun s a => lam s (cellEmbedding T hcard s a))
    (cell_restriction_target_measurable T hcard hT lam hlam)
    (fun s a => hlam0 s _) (fun s a => hlamL s _)
  exact h.congr (Filter.Eventually.of_forall
    (fun s => F.cell_restriction_qlambda_fiber T hcard hT lam s))

#print axioms cell_restriction_k_integrable
#print axioms cell_restriction_k_mean_le
#print axioms cell_restriction_s2_mean_le
#print axioms cell_restriction_count_mean
#print axioms cell_restriction_b_mean
#print axioms cell_restriction_empty_mean
#print axioms cell_restriction_p2_mean
#print axioms cell_restriction_target_measurable
#print axioms cell_restriction_flambda_mean
#print axioms cell_restriction_qlambda_mean
end MeasurableReadField
end LambertDigits.Probability
