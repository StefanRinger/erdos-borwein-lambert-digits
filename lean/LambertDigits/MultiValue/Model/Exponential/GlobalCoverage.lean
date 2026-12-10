import LambertDigits.MultiValue.Model.Exponential.GlobalCoverageFinite
import LambertDigits.MultiValue.Model.Exponential.CoverageErrors

/-! # The complete full-card coverage estimate

the same concrete cell means are summed and
normalized by the actual row count, word length and changing angle.
The floor loss, model loss and arithmetic mask loss remain explicit.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential.ModelData

open Finset Filter Real LambertDigits.Averages LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
  LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical Topology

variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- exact normalized global bound, without a
limit assumption on the adaptively changing logarithmic angle.
-/
theorem actualMeanPivotCount_normalized_lower (Y : ℕ) (P : SelectionParameters rank)
    (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y)
    (hangle : 0 < P.angle) (htotal : 0 ≤ P.totalMean (C.mean Y))
    (hH : 0 < P.H) (hL : 0 < C.L Y)
    (hrows : 0 < Fintype.card (C.Dilation Y))
    (rho cReserve pout E : ℝ) (hrho : 0 < rho) (hreserve : 0 < cReserve)
    (hpout : 0 ≤ pout) (hthreshold : P.threshold = cReserve * rho * P.H)
    (hcell : ∀ r : C.Dilation Y, ∀ c : ↥(C.actualCellNumbers Y P),
      (P.blocks : ℝ) * (1 - E) - (1 + (P.blocks : ℝ) / P.threshold) *
        (cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c : ℝ) *
          rho * pout ≤ C.actualCellMean Y P (r, c)) :
    ((Fintype.card ↥(C.actualCellNumbers Y P) : ℝ) * P.blocks * (P.gap + P.L0) /
        (P.angle * C.L Y)) * (1 - E) -
        fullCoverageMaskLoss cReserve pout rho (P.gap + P.L0) / P.angle ≤
      C.actualMeanPivotCount Y P * (P.gap + P.L0) /
        ((Fintype.card (C.Dilation Y) : ℝ) * P.angle * C.L Y) := by
  have hstep : 0 < P.gap + (P.L0 : ℝ) :=
    add_pos_of_pos_of_nonneg P.gap_pos (Nat.cast_nonneg _)
  have hHr : (0 : ℝ) < P.H := Nat.cast_pos.mpr hH
  have hLr : (0 : ℝ) < C.L Y := Nat.cast_pos.mpr hL
  have hRr : (0 : ℝ) < Fintype.card (C.Dilation Y) := Nat.cast_pos.mpr hrows
  have hτ : 0 < P.threshold := by rw [hthreshold]; positivity
  let cost := (1 + (P.blocks : ℝ) / P.threshold) * rho * pout
  have hcost : 0 ≤ cost := by dsimp only [cost]; positivity
  have hg := C.actualMeanPivotCount_lower_from_cells Y P hQ hN hangle htotal hH
    ((P.blocks : ℝ) * (1 - E)) cost hcost (by
      intro r c
      convert hcell r c using 1 <;> dsimp only [cost] <;> ring)
  have hn := mul_le_mul_of_nonneg_right hg hstep.le
  have hd := div_le_div_of_nonneg_right hn
    (mul_nonneg (mul_nonneg hRr.le hangle.le) hLr.le)
  have he :
      ((Fintype.card (C.Dilation Y) : ℝ) *
        ((Fintype.card ↥(C.actualCellNumbers Y P) : ℝ) *
          ((P.blocks : ℝ) * (1 - E)) - cost * C.L Y)) * (P.gap + P.L0) /
          ((Fintype.card (C.Dilation Y) : ℝ) * P.angle * C.L Y) =
      ((Fintype.card ↥(C.actualCellNumbers Y P) : ℝ) * P.blocks * (P.gap + P.L0) /
        (P.angle * C.L Y)) * (1 - E) - cost * (P.gap + P.L0) / P.angle := by
    field_simp [hRr.ne', hangle.ne', hLr.ne']
    <;> ring
  rw [he] at hd
  have hm : cost * (P.gap + P.L0) ≤
      fullCoverageMaskLoss cReserve pout rho (P.gap + P.L0) := by
    dsimp only [cost]
    rw [hthreshold]
    exact full_mask_cost_le hreserve hpout hrho hHr P.blocks_fit
  exact (sub_le_sub_left (div_le_div_of_nonneg_right hm hangle.le) _).trans hd

/-- a proved lower score ratio tending to one
closes the actual positive coverage deficit.
-/
theorem cardCoverage_of_meanScore_lower (B : ℕ) (f : ℕ → ℝ)
    (hf : Tendsto f atTop (𝓝 1))
    (hbound : ∀ᶠ Y in atTop, f Y ≤ C.meanScore Y / C.capacity B Y) :
    C.CardCoverage B := by
  have hupper : Tendsto (fun Y => max (0 : ℝ) (1 - f Y)) atTop (𝓝 0) := by
    simpa only [sub_self, max_self] using
      (show Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) from tendsto_const_nhds).max
        (hf.const_sub 1)
  exact squeeze_zero' (Eventually.of_forall (fun Y => le_max_left _ _))
    (hbound.mono (fun Y hY => max_le_max_left 0 (by linarith :
      1 - C.meanScore Y / C.capacity B Y ≤ 1 - f Y))) hupper

#print axioms actualMeanPivotCount_normalized_lower
#print axioms cardCoverage_of_meanScore_lower

end LambertDigits.MultiValue.Model.Exponential.ModelData
