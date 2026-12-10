import LambertDigits.MultiValue.Model.Exponential.AtomScaleBounds
import LambertDigits.MultiValue.Model.Pisot.FullCubeSource
import LambertDigits.MultiValue.Model.Pisot.SelectedCubeAtoms
import LambertDigits.Pisot.Transfer.ExchangeSourceIndex

/-! Deterministic scales for the full signed multi-value cube atom. -/
noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open LambertDigits.MultiValue.Model.Exponential
open scoped Classical
namespace LambertDigits.MultiValue.Model.Pisot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- Explicit numerical scale data for the real-base cube target.
-/
structure ActualCubeAtomScales {q : ℕ} {Φ : Matrix (Fin q) (Fin q) ℤ}
    {β : ℝ} {v : Fin q → ℝ} {grid : ℕ} {hgrid : 0 < grid}
    (G : LambertDigits.Pisot.Transfer.CubeExchangeGeometry Φ β v grid hgrid) (Y : ℕ) (P : SelectionParameters rank)
    (kappa c₀ : ℝ) : Prop where
  base_pos : 0 < β
  wordLength_pos : 1 ≤ C.L Y
  angle_pos : 0 < P.angle
  theta_nonneg : ∀ b, 0 ≤ P.theta b
  theta_pivot : P.theta P.pivot = 1
  class_logs : ∀ b, Real.log (a P.pivot : ℝ) * P.theta b = Real.log (a b : ℝ)
  base_log : Real.log (a P.pivot : ℝ) * P.angle = Real.log β
  kappa_ge_two : 2 ≤ kappa
  c_pos : 0 < c₀
  finite_type : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
    c₀ * (q : ℝ) ^ (-kappa) ≤ |P.angle - (p : ℝ) / q|
  height_large : (16 : ℝ) ≤ P.H
  radius_large : 16 ≤ P.L0
  height_square : (P.H : ℝ) ^ 2 ≤ C.mean Y P.pivot
  pivot_bulk : ((P.L0 : ℝ) + 4) * P.H ≤ C.mean Y P.pivot / 2
  window_large : ∀ c : C.ActualCell Y P,
    multiMantissaThreshold (C.pivotValue_one_lt P) kappa_ge_two c_pos finite_type
      P.pivot theta_pivot ≤
      cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c.2
  threshold_pos : 0 < P.threshold
  probability_pos : 0 < C.theta Y
  gap_bound : P.rhoMax a * (a P.pivot : ℝ) ^ (-4 * (P.H : ℝ)) *
      (1 + P.tailFactor (a P.pivot) (C.J Y)) <
      G.gap / |(d.coeff 1 : ℝ)|
  width_bound : ∀ c : C.ActualCell Y P,
    (G.width / |(d.coeff 1 : ℝ)|) * (a P.pivot : ℝ) ^ (-2 * P.totalMean (C.mean Y)) +
      P.rhoMax a * P.tailFactor (a P.pivot) (C.J Y) ≤
      P.rhoMin a * Real.log (a P.pivot : ℝ) * cellWidth kappa
        (cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c.2)
  budget_bound : ∀ c : C.ActualCell Y P,
    Real.exp (5 * (P.L0 : ℝ)) *
      (4 * (cellWindowLength P.angle (P.effectiveMean (C.mean Y))
        (P.center P.pivot) P.H c.2 : ℝ) * cellWidth kappa
        (cellWindowLength P.angle (P.effectiveMean (C.mean Y))
          (P.center P.pivot) P.H c.2) * ((2 * P.L0 + 1) ^ (rank - 1) : ℕ)) /
        P.threshold ≤ C.theta Y

end LambertDigits.MultiValue.Model.Pisot
