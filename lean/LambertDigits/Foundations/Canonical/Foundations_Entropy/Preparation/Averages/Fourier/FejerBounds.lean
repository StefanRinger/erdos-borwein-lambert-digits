import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.Fejer
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Pointwise bounds for the discrete Fejér moment

The centered real representative of a grid point lies in `[-1/2, 1/2]`.
A finite geometric-sum identity and Jordan's sine inequality give the tail bound
`K_F(k/M) ≤ M²/(4Fk²)` needed for the discrete version of Lemma.
-/

open Finset Complex Real

namespace LambertDigits.Averages

variable {M : ℕ} [NeZero M]

/-- Centered real representative of a grid point for the Fejér noise.
-/
noncomputable def fejerReal (k : ZMod M) : ℝ := (k.valMinAbs : ℝ) / M

omit [NeZero M] in
/-- The magnitude of the centered grid point is its integer magnitude divided by `M`.
-/
theorem abs_fejerReal (k : ZMod M) :
    |fejerReal k| = (k.valMinAbs.natAbs : ℝ) / M := by
  have hM : |(M : ℝ)| = (M : ℝ) := abs_of_nonneg (Nat.cast_nonneg M)
  simp only [fejerReal, abs_div, Nat.cast_natAbs, Int.cast_abs, hM]

/-- Centered grid points lie in the half-unit interval.
-/
theorem abs_fejerReal_le_half (k : ZMod M) : |fejerReal k| ≤ 1 / 2 := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hnat : 2 * k.valMinAbs.natAbs ≤ M := by
    have h := k.natAbs_valMinAbs_le
    omega
  have hreal : 2 * (k.valMinAbs.natAbs : ℝ) ≤ M := by exact_mod_cast hnat
  rw [abs_fejerReal, div_le_iff₀ hM]
  linarith

/-- The grid character equals the real exponential at the centered representative.
-/
theorem gridChar_eq_exp_fejerReal (k : ZMod M) :
    ZMod.stdAddChar k = Complex.exp (Complex.I * (2 * π * fejerReal k : ℝ)) := by
  rw [← ZMod.coe_valMinAbs k, ZMod.stdAddChar_coe]
  congr 1
  simp only [fejerReal, ZMod.coe_valMinAbs]
  push_cast
  ring

/-- Jordan's inequality controls the denominator of the geometric sum.
-/
theorem four_mul_abs_fejerReal_le_norm_gridChar_sub_one (k : ZMod M) :
    4 * |fejerReal k| ≤ ‖ZMod.stdAddChar k - 1‖ := by
  rw [gridChar_eq_exp_fejerReal, Complex.norm_exp_I_mul_ofReal_sub_one]
  have harg : |π * fejerReal k| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    calc π * |fejerReal k| ≤ π * (1 / 2) :=
          mul_le_mul_of_nonneg_left (abs_fejerReal_le_half k) Real.pi_pos.le
      _ = π / 2 := by ring
  have hs := Real.mul_abs_le_abs_sin harg
  have hleft : 2 / π * |π * fejerReal k| = 2 * |fejerReal k| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    field_simp
  rw [hleft] at hs
  rw [show 2 * π * fejerReal k / 2 = π * fejerReal k by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Multiplying a geometric sum by its denominator gives the numerator exactly.
-/
theorem dirichletGrid_mul_sub_one (F : ℕ) (k : ZMod M) :
    dirichletGrid F k * (ZMod.stdAddChar k - 1) = ZMod.stdAddChar k ^ F - 1 := by
  have hpow (j : ℕ) : ZMod.stdAddChar ((j : ZMod M) * k) = ZMod.stdAddChar k ^ j := by
    simpa only [nsmul_eq_mul] using (ZMod.stdAddChar (N := M)).map_nsmul_eq_pow j k
  rw [dirichletGrid, Fin.sum_univ_eq_sum_range
    (fun j => ZMod.stdAddChar ((j : ZMod M) * k)) F]
  simp_rw [hpow]
  exact geom_sum_mul _ _

/-- The numerator of the geometric sum has norm at most two.
-/
theorem norm_dirichletGrid_mul_norm_sub_one_le (F : ℕ) (k : ZMod M) :
    ‖dirichletGrid F k‖ * ‖ZMod.stdAddChar k - 1‖ ≤ 2 := by
  calc ‖dirichletGrid F k‖ * ‖ZMod.stdAddChar k - 1‖
      = ‖dirichletGrid F k * (ZMod.stdAddChar k - 1)‖ := (norm_mul _ _).symm
    _ = ‖ZMod.stdAddChar k ^ F - 1‖ := by rw [dirichletGrid_mul_sub_one]
    _ ≤ ‖ZMod.stdAddChar k ^ F‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by simp only [norm_pow, norm_gridChar, one_pow, norm_one]; norm_num

/-- The weighted quadratic form is bounded without dividing by the grid coordinate. This includes the origin.
-/
theorem normSq_dirichletGrid_mul_sq_fejerReal_le (F : ℕ) (k : ZMod M) :
    Complex.normSq (dirichletGrid F k) * fejerReal k ^ 2 ≤ 1 / 4 := by
  have hmul : ‖dirichletGrid F k‖ * (4 * |fejerReal k|) ≤ 2 :=
    (mul_le_mul_of_nonneg_left (four_mul_abs_fejerReal_le_norm_gridChar_sub_one k)
      (norm_nonneg _)).trans (norm_dirichletGrid_mul_norm_sub_one_le F k)
  have hnonneg : 0 ≤ ‖dirichletGrid F k‖ * (4 * |fejerReal k|) := by positivity
  have hsq : (‖dirichletGrid F k‖ * (4 * |fejerReal k|)) ^ 2 ≤ 4 := by
    nlinarith
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [sq_abs (fejerReal k)]

/-- The discrete Fejér tail bound, before division by the coordinate.
-/
theorem fejerWeight_mul_sq_centered_le {F : ℕ} (hF : 0 < F) (k : ZMod M) :
    fejerWeight F k * (k.valMinAbs : ℝ) ^ 2 ≤ (M : ℝ) / (4 * F) := by
  have hFr : (0 : ℝ) < F := by exact_mod_cast hF
  have hMr : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hcenter : (k.valMinAbs : ℝ) = M * fejerReal k := by
    unfold fejerReal
    field_simp
  rw [fejerWeight, hcenter]
  calc Complex.normSq (dirichletGrid F k) / ((F : ℝ) * M) * ((M : ℝ) * fejerReal k) ^ 2
      = ((M : ℝ) / F) * (Complex.normSq (dirichletGrid F k) * fejerReal k ^ 2) := by
          field_simp
    _ ≤ ((M : ℝ) / F) * (1 / 4) := mul_le_mul_of_nonneg_left
      (normSq_dirichletGrid_mul_sq_fejerReal_le F k) (div_nonneg hMr.le hFr.le)
    _ = (M : ℝ) / (4 * F) := by ring

/-- The first-moment tail is bounded by a reciprocal of the integer distance.
-/
theorem fejerWeight_mul_abs_le {F : ℕ} (hF : 0 < F) (k : ZMod M)
    (hk : 0 < k.valMinAbs.natAbs) :
    fejerWeight F k * |fejerReal k| ≤ 1 / (4 * (F : ℝ) * k.valMinAbs.natAbs) := by
  have hFr : (0 : ℝ) < F := by exact_mod_cast hF
  have hMr : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hkr : (0 : ℝ) < k.valMinAbs.natAbs := by exact_mod_cast hk
  have hb := fejerWeight_mul_sq_centered_le hF k
  have hsq : (k.valMinAbs : ℝ) ^ 2 = (k.valMinAbs.natAbs : ℝ) ^ 2 := by
    simp only [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [hsq, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * F)] at hb
  rw [abs_fejerReal, ← mul_div_assoc, div_le_div_iff₀ hMr (by positivity)]
  nlinarith

end LambertDigits.Averages
