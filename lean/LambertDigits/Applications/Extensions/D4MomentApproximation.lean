import LambertDigits.Applications.Extensions.CarryPhaseApproximation
import LambertDigits.Partial.CappedPrimeProducts

/-! Actual finite mark fibres and their bounded weighted
approximation. No unproved infinite weighted rearrangement is used. -/

noncomputable section
open Finset Filter LambertDigits.Binary
open scoped Classical BigOperators Topology
namespace LambertDigits.Applications.Extensions
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the exact finite
residue density of a retained original mark and source phase. -/
def d4CappedMarkDensity (u a P k : ℕ) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity (fun n =>
    d4TypeUnit (cappedSourceType d4Data 2 P k n) = u ∧
    d4TypePhase (cappedSourceType d4Data 2 P k n) = (a : ℤ) % 2)
    (typeModulus 2 P k)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), actual mark
fibres obey the full prime-and-valuation cutoff error. -/
theorem d4MarkDensityCappedError (u a P k : ℕ) :
    |d4MarkDensity u a - d4CappedMarkDensity u a P k| ≤ badTypeError P k := by
  rw [d4MarkDensityEqTypePredicate]
  have hactual := typePredicateProportion_tendsto d4Data (q := 2) (by norm_num)
    (fun T => d4TypeUnit T = u ∧ d4TypePhase T = (a : ℤ) % 2)
  have hcapped := LambertDigits.Resonance.ZeroBlocks.predicateProportion_tendsto_of_periodic
    (fun n => d4TypeUnit (cappedSourceType d4Data 2 P k n) = u ∧
      d4TypePhase (cappedSourceType d4Data 2 P k n) = (a : ℤ) % 2)
    (typeModulus_pos (by norm_num : 0 < 2) P k)
    (fun n => by rw [cappedSourceType_periodic])
  apply le_of_tendsto ((hactual.sub hcapped).abs)
  exact Eventually.of_forall (fun N =>
    typePredicateProportion_capped_error d4Data 2 P k
      (fun T => d4TypeUnit T = u ∧ d4TypePhase T = (a : ℤ) % 2) N
      (by simp [d4Data, generalDataOfM]))

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the finite
weighted bundle of actual mark fibres before any infinite sum. -/
def d4PartialMarkMoment (M : ℕ) : ℝ :=
  ∑ u ∈ range M, (u : ℝ) * (d4MarkDensity u 0 + d4MarkDensity u 1)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the same finite
weighted bundle in the exact capped residue model. -/
def d4CappedPartialMarkMoment (M P k : ℕ) : ℝ :=
  ∑ u ∈ range M, (u : ℝ) *
    (d4CappedMarkDensity u 0 P k + d4CappedMarkDensity u 1 P k)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the full first
moment of the actual finite capped type, over its true period. -/
def d4CappedUnitMoment (P k : ℕ) : ℝ :=
  LambertDigits.Arithmetic.Model.residueAverage (typeModulus 2 P k)
    (fun n => (d4TypeUnit (cappedSourceType d4Data 2 P k n) : ℝ))

/-- Paper: prop:carry-phase-d4 (Proposition D.2), finite weighted
fibres retain an explicit error that vanishes for each fixed mark cutoff. -/
theorem d4PartialMarkMomentCappedError (M P k : ℕ) :
    |d4PartialMarkMoment M - d4CappedPartialMarkMoment M P k| ≤
      2 * (∑ u ∈ range M, (u : ℝ)) * badTypeError P k := by
  unfold d4PartialMarkMoment d4CappedPartialMarkMoment
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ u ∈ range M, |(u : ℝ) * (d4MarkDensity u 0 + d4MarkDensity u 1) -
        (u : ℝ) * (d4CappedMarkDensity u 0 P k + d4CappedMarkDensity u 1 P k)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ range M, (u : ℝ) * (2 * badTypeError P k) := by
      apply sum_le_sum
      intro u hu
      have h0 := d4MarkDensityCappedError u 0 P k
      have h1 := d4MarkDensityCappedError u 1 P k
      have he : (u : ℝ) * (d4MarkDensity u 0 + d4MarkDensity u 1) -
          (u : ℝ) * (d4CappedMarkDensity u 0 P k + d4CappedMarkDensity u 1 P k) =
          (u : ℝ) * ((d4MarkDensity u 0 - d4CappedMarkDensity u 0 P k) +
            (d4MarkDensity u 1 - d4CappedMarkDensity u 1 P k)) := by ring
      rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg u)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg u)
      exact (abs_add_le _ _).trans (by linarith)
    _ = _ := by rw [← sum_mul]; ring

private theorem residueAverageAdd (Q : ℕ) (f g : ℕ → ℝ) :
    LambertDigits.Arithmetic.Model.residueAverage Q f + LambertDigits.Arithmetic.Model.residueAverage Q g =
      LambertDigits.Arithmetic.Model.residueAverage Q (fun n => f n + g n) := by
  simp only [LambertDigits.Arithmetic.Model.residueAverage, sum_add_distrib, add_div]

private theorem residueAverageMulLeft (Q : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    a * LambertDigits.Arithmetic.Model.residueAverage Q f =
      LambertDigits.Arithmetic.Model.residueAverage Q (fun n => a * f n) := by
  unfold LambertDigits.Arithmetic.Model.residueAverage
  rw [← mul_sum]
  ring

private theorem residueAverageFiniteSum (Q : ℕ) (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ u ∈ S, LambertDigits.Arithmetic.Model.residueAverage Q (f u)) =
      LambertDigits.Arithmetic.Model.residueAverage Q (fun n => ∑ u ∈ S, f u n) := by
  simp only [LambertDigits.Arithmetic.Model.residueAverage, ← sum_div]
  rw [sum_comm]

private theorem finiteMarkFibreWeight (M : ℕ) (T : LocalType) :
    (∑ u ∈ range M, (u : ℝ) *
      ((if d4TypeUnit T = u ∧ d4TypePhase T = (0 : ℤ) % 2 then 1 else 0) +
       (if d4TypeUnit T = u ∧ d4TypePhase T = (1 : ℤ) % 2 then 1 else 0))) ≤
      (d4TypeUnit T : ℝ) := by
  have hphase : d4TypePhase T = 0 ∨ d4TypePhase T = 1 := by
    unfold d4TypePhase
    omega
  have he (u : ℕ) : (u : ℝ) *
      ((if d4TypeUnit T = u ∧ d4TypePhase T = (0 : ℤ) % 2 then 1 else 0) +
       (if d4TypeUnit T = u ∧ d4TypePhase T = (1 : ℤ) % 2 then 1 else 0)) =
      if u = d4TypeUnit T then (d4TypeUnit T : ℝ) else 0 := by
    rcases hphase with hphase | hphase <;>
      by_cases hu : u = d4TypeUnit T <;> simp [hphase, hu, eq_comm]
  simp_rw [he]
  by_cases hm : d4TypeUnit T < M
  · simp [hm, mem_range]
  · simp [hm, mem_range]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), retaining finitely
many exact mark fibres never exceeds the full actual capped mark mean. -/
theorem d4CappedPartialMarkMomentLe (M P k : ℕ) :
    d4CappedPartialMarkMoment M P k ≤ d4CappedUnitMoment P k := by
  unfold d4CappedPartialMarkMoment d4CappedMarkDensity
  simp_rw [LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity_eq_average,
    residueAverageAdd, residueAverageMulLeft]
  rw [residueAverageFiniteSum]
  unfold d4CappedUnitMoment LambertDigits.Arithmetic.Model.residueAverage
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro n hn
  simpa only [Nat.cast_zero, Nat.cast_one] using
    finiteMarkFibreWeight M (cappedSourceType d4Data 2 P k n)

end LambertDigits.Applications.Extensions
