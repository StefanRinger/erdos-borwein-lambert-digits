import LambertDigits.MultiValue.Model.Exponential.ActualCellCoverage
import LambertDigits.MultiValue.Model.Exponential.CellBaseMoments
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.CellCoverageMean

/-! # Averaging the actual full-card coverage over residue classes

the first and second CRT moments concern the
same arithmetic base sets. The complete coupled selected-card count is
then averaged over the true residue modulus.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential.ModelData

open Finset Filter Real LambertDigits.Averages LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
  LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical Topology

variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- the exact average cell lower bound, with
adaptive pivot and real block spacing. Only explicit finite numerical
conditions and the original arithmetic mask bound remain as inputs.
-/
theorem actual_cell_coverage_mean_eventually (P : ℕ → SelectionParameters rank)
    (varianceConstant : ℝ) (hvarianceConstant : 0 ≤ varianceConstant)
    (hmean : Tendsto (fun Y => C.mean Y (P Y).pivot) atTop atTop) :
    ∀ᶠ Y in atTop,
      0 < C.Q Y → 2 * C.Q Y ≤ C.scale Y →
      1 ≤ (P Y).H → 1 ≤ (P Y).L0 →
      ((P Y).H : ℝ) ^ 2 ≤ C.mean Y (P Y).pivot →
      C.mean Y (P Y).pivot ≤ 2 * ((P Y).H : ℝ) ^ 2 →
      goodShiftConstant varianceConstant ≤ (P Y).L0 →
      (∑ b : NonPivot (P Y).pivot, (P Y).theta b ^ 2 * C.mean Y b) ≤
        varianceConstant * C.mean Y (P Y).pivot →
      0 < (P Y).angle → 0 ≤ (P Y).toCellParameters.totalMean (C.mean Y) →
      C.L Y ≤ C.J Y →
      ∀ r : C.Dilation Y, (r : ℕ) * roughPeriod (C.D Y) ∣ C.Q Y →
      ∀ c : ↥(C.actualCellNumbers Y (P Y)),
      0 < cellWindowLength (P Y).angle ((P Y).toCellParameters.effectiveMean (C.mean Y))
        ((P Y).center (P Y).pivot) (P Y).H c →
      ∀ pout : ℝ, 0 ≤ pout → 0 < (P Y).threshold →
      4 * (P Y).threshold ≤
        ((cellWindowLength (P Y).angle ((P Y).toCellParameters.effectiveMean (C.mean Y))
          ((P Y).center (P Y).pivot) (P Y).H c : ℝ) * roughDensity (C.D Y) / 2) *
            fullCardLocalConstant varianceConstant →
      (∀ s ∈ range (C.Q Y), ∀ j ∈ C.actualCellBase Y s (P Y) r c,
        weightedEventMass (C.coupling Y s)
          {z | ¬C.PaperMember Y s (C.remainder Y s z.1) (P Y).center (P Y).L0 r j} ≤ pout) →
      let K := cellWindowLength (P Y).angle ((P Y).toCellParameters.effectiveMean (C.mean Y))
        ((P Y).center (P Y).pivot) (P Y).H c
      let m := (K : ℝ) * roughDensity (C.D Y)
      ((P Y).blocks : ℝ) *
          (1 - 7 / m - Real.exp (-(m / 2 * (P Y).L0 *
            fullCardLocalConstant varianceConstant / (P Y).H)) -
            8 / (m * fullCardLocalConstant varianceConstant)) -
        (1 + ((P Y).blocks : ℝ) / (P Y).threshold) * m * pout ≤
        uniformMean (fun s : Fin (C.Q Y) =>
          ∑' z : ℕ × C.Source Y, C.coupling Y s.val z *
            (C.actualCellPivotCount Y s.val (C.remainder Y s.val z.1) (P Y) z.2 (r, c) : ℝ)) := by
  filter_upwards [C.actual_cell_coverage_eventually P varianceConstant hvarianceConstant hmean]
    with Y hcover
  intro hQ hN hH hL0 hHsq hμH hL hvariance hangle htotal hLJ r hdiv c hK
    pout hp hthreshold hreserve hmask
  letI : NeZero (C.Q Y) := ⟨hQ.ne'⟩
  dsimp only
  apply average_coverage_from_shortage
    (fun s : Fin (C.Q Y) => ((C.actualCellBase Y s.val (P Y) r c).card : ℝ))
    (fun s : Fin (C.Q Y) => ∑' z : ℕ × C.Source Y, C.coupling Y s.val z *
      (C.actualCellPivotCount Y s.val (C.remainder Y s.val z.1) (P Y) z.2 (r, c) : ℝ))
  · intro s
    exact Nat.cast_nonneg _
  · intro s
    exact tsum_nonneg (fun z => mul_nonneg (C.coupling_nonneg Y s.val hQ hN z)
      (Nat.cast_nonneg _))
  · exact mul_pos (Nat.cast_pos.mpr hK)
      (by rw [← RoughnessVariance.primeDensity_primesLE]
          exact RoughnessVariance.primeDensity_pos _ (fun p hp => (Nat.mem_primesLE.mp hp).2))
  · exact Nat.cast_nonneg _
  · exact fullCardLocalConstant_pos _
  · exact Nat.cast_pos.mpr (by omega)
  · exact Nat.cast_nonneg _
  · exact hthreshold
  · exact hp
  · exact C.actualCellBase_mean Y (P Y) c hangle htotal (by omega) hLJ c.property r hQ hdiv
  · simpa only [mul_assoc] using
      C.actualCellBase_shortage Y (P Y) c hangle htotal (by omega) hLJ c.property r hQ hdiv hK
  · intro s hs
    have hh := hcover s.val hQ hN hH hL0 hHsq hμH hL hvariance (r, c) pout hthreshold
      (hreserve.trans (mul_le_mul_of_nonneg_right hs (fullCardLocalConstant_pos _).le))
      (hmask s.val (mem_range.mpr s.isLt))
    convert hh using 1 <;> ring

#print axioms actual_cell_coverage_mean_eventually

end LambertDigits.MultiValue.Model.Exponential.ModelData
