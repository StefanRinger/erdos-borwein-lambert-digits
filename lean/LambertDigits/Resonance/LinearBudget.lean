import LambertDigits.MultiValue.Model.Exponential.AtomScaleBounds

/-! # Deterministic bounds for a linear factor on exponential cards -/

noncomputable section
open Real
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Resonance.Geometry.Converse

/-- Reference value for the distinguished count. -/
def D (μ : ℝ) (v : ℤ) : ℝ := μ + v

/-- Relative error on either class of marked cards. -/
def error (μ : ℝ) (L : ℕ) : ℝ :=
  (((L : ℝ) + 4) * sqrt μ + L) / μ

theorem error_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (L : ℕ) : 0 ≤ error μ L := by
  unfold error
  positivity

variable {a : Fin 2 → ℕ} {d : MultiValueData a}

/-- The pivot envelope now includes the linear factor, and the interval
width includes the error in replacing that factor by its reference value. -/
structure Budget (C : ModelData d) (B Y : ℕ) (P : SelectionParameters 2)
    (κ c₀ : ℝ) : Prop extends C.ActualAtomScales B Y P κ c₀ where
  one_le_mean : 1 ≤ C.mean Y 0
  mean_le_D : C.mean Y 0 ≤ D (C.mean Y 0) (P.center 0)
  one_le_D : 1 ≤ D (C.mean Y 0) (P.center 0)
  error_le : error (C.mean Y 0) P.L0 ≤ 1
  linear_gap : (2 * D (C.mean Y 0) (P.center 0) * P.rhoMax a) *
      (a P.pivot : ℝ) ^ (-4 * (P.H : ℝ)) * (1 + P.tailFactor (a P.pivot) (C.J Y)) <
      1 / |(d.coeff 1 : ℝ)| - (1 / (B : ℝ) ^ C.L Y) / |(d.coeff 1 : ℝ)|
  linear_width : ∀ c : C.ActualCell Y P,
    (1 / |(d.coeff 1 : ℝ)|) * (a P.pivot : ℝ) ^ (-2 * P.totalMean (C.mean Y)) +
      2 * P.rhoMax a * P.tailFactor (a P.pivot) (C.J Y) +
      2 * P.rhoMax a * error (C.mean Y 0) P.L0 ≤
      P.rhoMin a * Real.log (a P.pivot : ℝ) * cellWidth κ
        (cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c.2)

end LambertDigits.Resonance.Lattice.Linear
