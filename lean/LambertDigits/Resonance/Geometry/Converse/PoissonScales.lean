import LambertDigits.Resonance.Geometry.Converse.PoissonCells
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Literal square-root cell scale and the exp(7) swap bound

The cell height is exactly floor(sqrt(mu)). Explicit thresholds imply
the eventual estimates, so there is no asymptotic geometry assumption.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Resonance.Geometry.Converse

def poissonCellHeight (μ : ℝ) : ℕ := ⌊Real.sqrt μ⌋₊

theorem poissonCellHeight_nonneg (μ : ℝ) : (0 : ℝ) ≤ poissonCellHeight μ := by positivity

theorem poissonCellHeight_le_sqrt (μ : ℝ) :
    (poissonCellHeight μ : ℝ) ≤ Real.sqrt μ := Nat.floor_le (Real.sqrt_nonneg μ)

theorem poissonCellHeight_sq_le {μ : ℝ} (hμ : 0 ≤ μ) :
    (poissonCellHeight μ : ℝ)^2 ≤ μ := by
  have hh := poissonCellHeight_le_sqrt μ
  have hs := Real.sq_sqrt hμ
  have hnonneg := poissonCellHeight_nonneg μ
  nlinarith

theorem poissonCellHeight_mul_le {μ C : ℝ} (hC : 0 ≤ C) (hμ : C^2 ≤ μ) :
    C * (poissonCellHeight μ : ℝ) ≤ μ := by
  have hμ₀ : 0 ≤ μ := (sq_nonneg C).trans hμ
  have hs := Real.sq_sqrt hμ₀
  have hs₀ := Real.sqrt_nonneg μ
  have hCs : C ≤ Real.sqrt μ := by nlinarith
  have hprod := mul_nonneg (sub_nonneg.mpr hCs) hs₀
  have hbound := mul_le_mul_of_nonneg_left (poissonCellHeight_le_sqrt μ) hC
  nlinarith

/-- All four reassigned Poisson exponents have a positive common floor. -/
theorem poisson_swap_bulk_pos {μ : ℝ} (hμ : 36 ≤ μ) :
    0 < μ - 3 * (poissonCellHeight μ : ℝ) ∧
      μ / 2 ≤ μ - 3 * (poissonCellHeight μ : ℝ) := by
  have h := poissonCellHeight_mul_le (C := (6 : ℝ)) (by norm_num) (by norm_num; exact hμ)
  constructor <;> linarith

/-- The exact existing Poisson-swap estimate has exp(7) as a uniform bound. -/
theorem poisson_swap_exponent_le_seven {μ : ℝ} (hμ : 36 ≤ μ) :
    (3 * (poissonCellHeight μ : ℝ)) * ((poissonCellHeight μ : ℝ) + 1) /
      (μ - 3 * (poissonCellHeight μ : ℝ)) ≤ 7 := by
  have hpos := (poisson_swap_bulk_pos hμ).1
  have hsq := poissonCellHeight_sq_le (show 0 ≤ μ by linarith)
  have hlin := poissonCellHeight_mul_le (C := (6 : ℝ)) (by norm_num) (by norm_num; exact hμ)
  apply (div_le_iff₀ hpos).mpr
  nlinarith

theorem poisson_swap_exp_le_exp_seven {μ : ℝ} (hμ : 36 ≤ μ) :
    Real.exp ((3 * (poissonCellHeight μ : ℝ)) * ((poissonCellHeight μ : ℝ) + 1) /
      (μ - 3 * (poissonCellHeight μ : ℝ))) ≤ Real.exp 7 :=
  Real.exp_le_exp.mpr (poisson_swap_exponent_le_seven hμ)

theorem poisson_swap_exp_le_exp_seven_eventually :
    ∀ᶠ μ : ℝ in atTop,
      0 < μ - 3 * (poissonCellHeight μ : ℝ) ∧
      Real.exp ((3 * (poissonCellHeight μ : ℝ)) * ((poissonCellHeight μ : ℝ) + 1) /
        (μ - 3 * (poissonCellHeight μ : ℝ))) ≤ Real.exp 7 := by
  filter_upwards [eventually_ge_atTop (36 : ℝ)] with μ hμ
  exact ⟨(poisson_swap_bulk_pos hμ).1, poisson_swap_exp_le_exp_seven hμ⟩

/-- The slightly looser displayed exponent of the paper, with H+2 and
the factor 2/mu, also gives exactly exp(7), at an explicit threshold. -/
theorem paper_poisson_swap_exponent_le_seven {μ : ℝ} (hμ : 144 ≤ μ) :
    2 * (3 * (poissonCellHeight μ : ℝ)) * ((poissonCellHeight μ : ℝ) + 2) / μ ≤ 7 := by
  have hsq := poissonCellHeight_sq_le (show 0 ≤ μ by linarith)
  have hlin := poissonCellHeight_mul_le (C := (12 : ℝ)) (by norm_num) (by norm_num; exact hμ)
  apply (div_le_iff₀ (show 0 < μ by linarith)).mpr
  nlinarith

#print axioms poisson_swap_exp_le_exp_seven_eventually
#print axioms paper_poisson_swap_exponent_le_seven

end LambertDigits.Resonance.Geometry.Converse
