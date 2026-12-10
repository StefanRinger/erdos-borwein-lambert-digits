import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The derivative form of the three-four-one inequality

The proof sums the nonnegative von Mangoldt coefficients. It does not
differentiate a mere inequality for the norm of a product.
-/

noncomputable section
open Complex
open scoped LSeries.notation

namespace LambertDigits.Primes.ShortSums

/-- The negative real logarithmic derivative of a complex function. -/
def logDerivativeNeg (f : ℂ → ℂ) (s : ℂ) : ℝ :=
  (-deriv f s / f s).re

/-- The positive three-four-one combination holds even on the closed unit disk. -/
theorem three_four_one_disk_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have hsq : z.re * z.re + z.im * z.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  simp only [pow_two, Complex.mul_re]
  nlinarith [sq_nonneg (z.re + 1)]

/-- Separating the real power from the oscillating factor. -/
theorem cpow_term_split (a : ℂ) (σ t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    a / (n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ)) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (a * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [div_eq_mul_inv, ← Complex.cpow_neg, neg_add,
    Complex.cpow_add _ _ hnc]
  rw [show -(σ : ℂ) = ((-σ : ℝ) : ℂ) by simp]
  have hr : (((n : ℝ) ^ (-σ) : ℝ) : ℂ) = (n : ℂ) ^ ((-σ : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using
      Complex.ofReal_cpow (Nat.cast_nonneg n) (-σ)
  rw [hr]
  ring

/-- The pure archimedean factor has norm one. -/
theorem norm_cpow_phase (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp

/-- Doubling the height squares the archimedean phase. -/
theorem cpow_phase_two (t : ℝ) (n : ℕ) :
    (n : ℂ) ^ (-(Complex.I * ((2 * t : ℝ) : ℂ))) =
      ((n : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ 2 := by
  rw [show -(Complex.I * ((2 * t : ℝ) : ℂ)) =
      (2 : ℂ) * (-(Complex.I * (t : ℂ))) by push_cast; ring]
  exact Complex.cpow_nat_mul (n : ℂ) 2 _

/-- Every individual von Mangoldt coefficient of the derivative combination is nonnegative. -/
theorem three_four_one_term_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term ↗ArithmeticFunction.vonMangoldt (σ : ℂ) n).re +
      4 * (LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt)
        ((σ : ℂ) + Complex.I * (t : ℂ)) n).re +
      (LSeries.term (↗(χ ^ 2) * ↗ArithmeticFunction.vonMangoldt)
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) n).re := by
  by_cases hn : n = 0
  · subst n
    simp
  let w : ℝ := ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)
  let z : ℂ := χ (n : ZMod q) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))
  have hw : 0 ≤ w := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hz : ‖z‖ ≤ 1 := by
    dsimp [z]
    rw [norm_mul, norm_cpow_phase t hn, mul_one]
    exact χ.norm_le_one _
  have h₀ : LSeries.term ↗ArithmeticFunction.vonMangoldt (σ : ℂ) n = (w : ℂ) := by
    rw [LSeries.term_of_ne_zero hn]
    have hh := cpow_term_split (ArithmeticFunction.vonMangoldt n : ℂ) σ 0 hn
    simpa [w, Complex.ofReal_mul, mul_comm] using hh
  have h₁ : LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt)
      ((σ : ℂ) + Complex.I * (t : ℂ)) n = (w : ℂ) * z := by
    rw [LSeries.term_of_ne_zero hn]
    change (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) /
      (n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ)) = _
    rw [cpow_term_split _ σ t hn]
    dsimp [w, z]
    push_cast
    ring
  have h₂ : LSeries.term (↗(χ ^ 2) * ↗ArithmeticFunction.vonMangoldt)
      ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) n = (w : ℂ) * z ^ 2 := by
    rw [LSeries.term_of_ne_zero hn]
    change ((χ ^ 2) (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) /
      (n : ℂ) ^ ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) = _
    rw [cpow_term_split _ σ (2 * t) hn, cpow_phase_two]
    simp only [χ.pow_apply' two_ne_zero]
    dsimp [w, z]
    push_cast
    ring
  rw [h₀, h₁, h₂]
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith [mul_nonneg hw (three_four_one_disk_nonneg hz)]

/-- Summing the nonnegative coefficients in the half-plane of absolute convergence. -/
theorem three_four_one_l_series {q : ℕ} (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (L ↗ArithmeticFunction.vonMangoldt (σ : ℂ)).re +
      4 * (L (↗χ * ↗ArithmeticFunction.vonMangoldt)
        ((σ : ℂ) + Complex.I * (t : ℂ))).re +
      (L (↗(χ ^ 2) * ↗ArithmeticFunction.vonMangoldt)
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))).re := by
  have hσ₀ : 1 < (σ : ℂ).re := by simpa using hσ
  have hσ₁ : 1 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by simpa using hσ
  have hσ₂ : 1 < ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)).re := by simpa using hσ
  have h₀ := ArithmeticFunction.LSeriesSummable_vonMangoldt hσ₀
  have h₁ := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hσ₁
  have h₂ := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ 2) hσ₂
  have H := (((Complex.hasSum_re h₀.hasSum).mul_left (3 : ℝ)).add
    ((Complex.hasSum_re h₁.hasSum).mul_left (4 : ℝ))).add
      (Complex.hasSum_re h₂.hasSum)
  calc
    0 ≤ ∑' n : ℕ,
        (3 * (LSeries.term ↗ArithmeticFunction.vonMangoldt (σ : ℂ) n).re +
        4 * (LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt)
          ((σ : ℂ) + Complex.I * (t : ℂ)) n).re +
        (LSeries.term (↗(χ ^ 2) * ↗ArithmeticFunction.vonMangoldt)
          ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) n).re) :=
      tsum_nonneg (three_four_one_term_nonneg χ σ t)
    _ = _ := H.tsum_eq

/-- Three-four-one for negative logarithmic derivatives, without a zero-free region. -/
theorem three_four_one_log_derivative {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * logDerivativeNeg riemannZeta (σ : ℂ) +
      4 * logDerivativeNeg χ.LFunction ((σ : ℂ) + Complex.I * (t : ℂ)) +
      logDerivativeNeg (χ ^ 2).LFunction
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) := by
  have hσ₀ : 1 < (σ : ℂ).re := by simpa using hσ
  have hσ₁ : 1 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by simpa using hσ
  have hσ₂ : 1 < ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)).re := by simpa using hσ
  unfold logDerivativeNeg
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ₀,
    χ.deriv_LFunction_eq_deriv_LSeries hσ₁, χ.LFunction_eq_LSeries hσ₁,
    ← χ.LSeries_twist_vonMangoldt_eq hσ₁,
    (χ ^ 2).deriv_LFunction_eq_deriv_LSeries hσ₂,
    (χ ^ 2).LFunction_eq_LSeries hσ₂,
    ← (χ ^ 2).LSeries_twist_vonMangoldt_eq hσ₂]
  exact three_four_one_l_series χ hσ t

#print axioms three_four_one_disk_nonneg
#print axioms three_four_one_term_nonneg
#print axioms three_four_one_log_derivative

end LambertDigits.Primes.ShortSums
