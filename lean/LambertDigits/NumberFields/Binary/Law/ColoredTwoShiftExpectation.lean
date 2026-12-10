import LambertDigits.Sieve.Endpoints
import LambertDigits.Collision.MarksClassesMean

/-! # Bounded tests of the complete colored source

the source retains all exponent classes. Its coupling
error is paid once, before any weighted observation or periodic mark.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses LambertDigits.Collision
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law

variable {ι : Type} [Fintype ι]

/-- Exact arithmetic expectation of the full class vector in one residue class. -/
def coloredArithMean (N : ℝ) (Q : ℕ) (T P : Finset ℕ) (color : ↥P → ι)
    (s : Fin Q) (F : (Offset T × ι → ℕ) → ℂ) : ℂ :=
  (∑ n ∈ probe N Q s, F (colorCount T P color n)) / ((probe N Q s).card : ℂ)

/-- Expectation under the actual independent Poisson law of all class counts. -/
def coloredPoissonMean (T P : Finset ℕ) (color : ↥P → ι)
    (F : (Offset T × ι → ℕ) → ℂ) : ℂ :=
  ∑' z, ((∏ ti : Offset T × ι,
    PaperParameter.poissonMass (colorMean P color ti.2) (z ti) : ℝ) : ℂ) * F z

/-- The complete colored coupling gives error `8 M / ξ⁴`, independently of
the number of colors and of the observable chosen after coupling. -/
theorem colored_model_test_error {N xi : ℝ} {Q : ℕ} {T P : Finset ℕ}
    {color : ↥P → ι} {s : Fin Q}
    (C : ColorModelCoupling N xi Q T P color s)
    (F : (Offset T × ι → ℕ) → ℂ) {M : ℝ} (hF : ∀ z, ‖F z‖ ≤ M) :
    ‖coloredArithMean N Q T P color s F - coloredPoissonMean T P color F‖ ≤
      8 * M / xi ^ 4 := by
  have hM : 0 ≤ M := (norm_nonneg (F (fun _ => 0))).trans (hF _)
  have hl : complexMean C.law (fun nz => F (colorCount T P color nz.1)) =
      coloredArithMean N Q T P color s F :=
    complex_mean_uniform C.law _ C.arith_marginal _ (fun n => hF _)
  have hr : complexMean C.law (fun nz => F nz.2) = coloredPoissonMean T P color F := by
    rw [complex_mean_snd C.law F hF]
    simp_rw [C.poisson_marginal]
    rfl
  rw [← hl, ← hr]
  calc
    _ ≤ (2 * M) * C.law.eventMass (fun nz => colorCount T P color nz.1 ≠ nz.2) := by
      apply norm_complex_mean_sub_le_event C.law _ _ _
        (fun nz => hF _) (fun nz => hF _)
      intro nz hn
      exact congrArg F (not_not.mp hn)
    _ ≤ (2 * M) * (4 / xi ^ 4) :=
      mul_le_mul_of_nonneg_left C.error (by positivity)
    _ = _ := by ring

/-- Exact empirical periodic mark averages retain the error `16 M / ξ⁴`.
There is no factor counting residue classes or exponent classes. -/
theorem colored_model_test_periodic_weight {u xi : ℝ} (hu : 1 ≤ u)
    {Q : ℕ} (hQ : 0 < Q) {T P : Finset ℕ} {color : ↥P → ι}
    (C : ∀ s : Fin Q, ColorModelCoupling u xi Q T P color s)
    (hS : ∀ s : Fin Q, (probe u Q s).Nonempty)
    (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (hperiod : Function.Periodic g Q)
    (F : (Offset T × ι → ℕ) → ℂ) {M : ℝ} (hF : ∀ z, ‖F z‖ ≤ M) :
    ‖sourcesMean u (fun n => g n * F (colorCount T P color n)) -
      sourcesMean u g * coloredPoissonMean T P color F‖ ≤ 16 * M / xi ^ 4 := by
  have hM : 0 ≤ M := (norm_nonneg (F (fun _ => 0))).trans (hF _)
  have hh := classes_weighted_sources_mean_error hu hQ g
    (fun n => F (colorCount T P color n)) (coloredPoissonMean T P color F)
    (show 0 ≤ 8 * M / xi ^ 4 by positivity) hg hperiod
  have hclass (s : Fin Q) :
      ‖(∑ n ∈ probe u Q s, F (colorCount T P color n)) -
        ((probe u Q s).card : ℂ) * coloredPoissonMean T P color F‖ ≤
          ((probe u Q s).card : ℝ) * (8 * M / xi ^ 4) := by
    have hc : ((probe u Q s).card : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr (hS s)).ne'
    have he : (∑ n ∈ probe u Q s, F (colorCount T P color n)) -
        ((probe u Q s).card : ℂ) * coloredPoissonMean T P color F =
        ((probe u Q s).card : ℂ) *
          (coloredArithMean u Q T P color s F - coloredPoissonMean T P color F) := by
      unfold coloredArithMean
      field_simp
    rw [he, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (colored_model_test_error (C s) F hF)
      (Nat.cast_nonneg _)
  have hn := hh hclass
  convert hn using 1 <;> ring

#print axioms colored_model_test_error
#print axioms colored_model_test_periodic_weight
end LambertDigits.NumberFields.Binary.Law
