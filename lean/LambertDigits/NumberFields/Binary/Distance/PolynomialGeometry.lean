import LambertDigits.NumberFields.Binary.Distance.FiniteGeometry
import LambertDigits.Collision.TestFunctions
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Order.Compact

/-! # Finite exponent polynomials before asymptotic approximation

In case II, the sine factor is extracted
from the actual finite class masses. No additive density error is
inserted after the factor has become small.
-/

noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Binary.Distance

variable {m : ℕ}

/-- The literal exponent polynomial of a finite nonnegative mass vector. -/
def exponentPolynomial (w : Fin (m + 1) → ℝ) (z : ℂ) : ℂ :=
  ∑ j, (w j : ℂ) * z ^ j.val

/-- The zero-class mass remaining after the higher exponent sine tail. -/
def sineBalance (w : Fin (m + 1) → ℝ) : ℝ :=
  w 0 - ∑ j : Fin m, (j.val : ℝ) * w j.succ

/-- Each power has at most its exponent times the original imaginary part. -/
theorem abs_im_pow_le (z : ℂ) (hz : ‖z‖ ≤ 1) (n : ℕ) :
    |(z ^ n).im| ≤ (n : ℝ) * |z.im| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz
    have hpow : |(z ^ n).re| ≤ 1 := by
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hz
    rw [pow_succ, Complex.mul_im]
    calc
      |(z ^ n).re * z.im + (z ^ n).im * z.re| ≤
          |(z ^ n).re| * |z.im| + |(z ^ n).im| * |z.re| := by
            simpa only [abs_mul] using abs_add_le ((z ^ n).re * z.im) ((z ^ n).im * z.re)
      _ ≤ |z.im| + (n : ℝ) * |z.im| := by
        have h1 := mul_le_mul_of_nonneg_right hpow (abs_nonneg z.im)
        have h2 := mul_le_mul ih hre (abs_nonneg z.re) (by positivity : 0 ≤ (n : ℝ) * |z.im|)
        nlinarith
      _ = ((n + 1 : ℕ) : ℝ) * |z.im| := by push_cast; ring

/-- Rotation by the inverse unit phase separates the zero-class sine. -/
theorem star_mul_exponentPolynomial (w : Fin (m + 1) → ℝ) (z : ℂ)
    (hz : ‖z‖ = 1) :
    star z * exponentPolynomial w z =
      (w 0 : ℂ) * star z + ∑ j : Fin m, (w j.succ : ℂ) * z ^ j.val := by
  have hu : star z * z = (1 : ℂ) := by
    change starRingEnd ℂ z * z = 1
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  rw [exponentPolynomial, Fin.sum_univ_succ, mul_add, mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  · ring
  · apply sum_congr rfl
    intro j _
    calc
      star z * ((w j.succ : ℂ) * (z ^ j.val * z)) =
          (w j.succ : ℂ) * z ^ j.val * (star z * z) := by ring
      _ = _ := by rw [hu, mul_one]

/-- The exact finite-mass lower bound used in the corrected case II. -/
theorem sineBalance_mul_abs_im_le_norm (w : Fin (m + 1) → ℝ)
    (hw : ∀ j, 0 ≤ w j) (z : ℂ) (hz : ‖z‖ = 1) :
    sineBalance w * |z.im| ≤ ‖exponentPolynomial w z‖ := by
  let tail : ℂ := ∑ j : Fin m, (w j.succ : ℂ) * z ^ j.val
  have ht : |tail.im| ≤ (∑ j : Fin m, (j.val : ℝ) * w j.succ) * |z.im| := by
    simp only [tail, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [abs_mul, abs_of_nonneg (hw j.succ)]
    have h := mul_le_mul_of_nonneg_left (abs_im_pow_le z hz.le j.val) (hw j.succ)
    nlinarith
  have hid := congrArg Complex.im (star_mul_exponentPolynomial w z hz)
  have hid' : (star z * exponentPolynomial w z).im = -w 0 * z.im + tail.im := by
    simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_im, zero_mul, add_zero, mul_neg, neg_mul] using hid
  have hzero : w 0 * |z.im| ≤ |(star z * exponentPolynomial w z).im| + |tail.im| := by
    calc
      w 0 * |z.im| = |(star z * exponentPolynomial w z).im - tail.im| := by
        rw [hid']
        simp [abs_mul, abs_of_nonneg (hw 0)]
      _ ≤ _ := abs_sub _ _
  have hnorm : |(star z * exponentPolynomial w z).im| ≤ ‖exponentPolynomial w z‖ := by
    simpa [norm_mul, norm_star, hz] using Complex.abs_im_le_norm (star z * exponentPolynomial w z)
  unfold sineBalance
  nlinarith

/-- The tail form with a filter agrees with the shifted finite sum. -/
theorem sineBalance_eq_filtered (w : Fin (m + 1) → ℝ) :
    sineBalance w = w 0 -
      ∑ j ∈ (univ : Finset (Fin (m + 1))).filter (fun j => 2 ≤ j.val),
        ((j.val : ℝ) - 1) * w j := by
  unfold sineBalance
  congr 1
  rw [sum_filter, Fin.sum_univ_succ]
  simp only [Fin.val_zero, show ¬(2 ≤ (0 : ℕ)) by omega, ite_false, zero_add]
  apply sum_congr rfl
  intro j _
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
  by_cases hj : 2 ≤ j.val + 1
  · simp only [hj, ite_true]
    ring
  · have hj0 : j.val = 0 := by omega
    simp [hj0]

/-- A positive balance permits zeros on the unit circle only at the two real phases. -/
theorem exponentPolynomial_ne_zero (w : Fin (m + 1) → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hbalance : 0 < sineBalance w)
    (htotal : (∑ j, w j) ≠ 0)
    (hparity : (∑ j, w j * (-1 : ℝ) ^ j.val) ≠ 0)
    (z : ℂ) (hz : ‖z‖ = 1) : exponentPolynomial w z ≠ 0 := by
  intro hzero
  have him : z.im = 0 := by
    have h := sineBalance_mul_abs_im_le_norm w hw z hz
    rw [hzero, norm_zero] at h
    have habs : |z.im| = 0 := by nlinarith [abs_nonneg z.im]
    exact abs_eq_zero.mp habs
  have hre : z.re = 1 ∨ z.re = -1 := by
    have hs := Complex.sq_norm z
    rw [hz] at hs
    simp [Complex.normSq_apply, him] at hs
    have hp : (z.re - 1) * (z.re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with hp | hp
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hre with hre | hre
  · have heq : z = 1 := Complex.ext (by simpa using hre) (by simpa using him)
    have heq' : exponentPolynomial w z = ((∑ j, w j : ℝ) : ℂ) := by
      simp [exponentPolynomial, heq]
    exact htotal (Complex.ofReal_eq_zero.mp (heq'.symm.trans hzero))
  · have heq : z = -1 := Complex.ext (by simpa using hre) (by simpa using him)
    have heq' : exponentPolynomial w z = ((∑ j, w j * (-1 : ℝ) ^ j.val : ℝ) : ℂ) := by
      simp [exponentPolynomial, heq]
    exact hparity (Complex.ofReal_eq_zero.mp (heq'.symm.trans hzero))

/-- The compact unit circle gives a uniform nonzero lower bound in cases I and III. -/
theorem exists_uniform_polynomial_lower (w : Fin (m + 1) → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hbalance : 0 < sineBalance w)
    (htotal : (∑ j, w j) ≠ 0)
    (hparity : (∑ j, w j * (-1 : ℝ) ^ j.val) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, ‖z‖ = 1 → c ≤ ‖exponentPolynomial w z‖ := by
  have hcont : Continuous fun z : ℂ => ‖exponentPolynomial w z‖ := by
    unfold exponentPolynomial
    fun_prop
  have hne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨z, hz, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn hne hcont.continuousOn
  have hzn : ‖z‖ = 1 := by simpa using hz
  refine ⟨‖exponentPolynomial w z‖, norm_pos_iff.mpr
    (exponentPolynomial_ne_zero w hw hbalance htotal hparity z hzn), ?_⟩
  intro t ht
  exact hmin (by simpa using ht)

/-- The polynomial uses exactly the phase convention of the paper. -/
theorem ePhase_nat_mul (θ : ℝ) (n : ℕ) :
    LambertDigits.Collision.ePhase (θ * (n : ℝ)) = LambertDigits.Collision.ePhase θ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, LambertDigits.Collision.ePhase_add, ih, pow_succ]

theorem exponentPolynomial_ePhase (w : Fin (m + 1) → ℝ) (θ : ℝ) :
    exponentPolynomial w (LambertDigits.Collision.ePhase θ) =
      ∑ j, (w j : ℂ) * LambertDigits.Collision.ePhase (θ * (j.val : ℝ)) := by
  simp only [exponentPolynomial, ePhase_nat_mul]

/-- The finite-mass bound, in the real frequency variable. -/
theorem sineBalance_mul_abs_sin_le_phaseNorm (w : Fin (m + 1) → ℝ)
    (hw : ∀ j, 0 ≤ w j) (θ : ℝ) :
    sineBalance w * |Real.sin (2 * Real.pi * θ)| ≤
      ‖∑ j, (w j : ℂ) * LambertDigits.Collision.ePhase (θ * (j.val : ℝ))‖ := by
  have h := sineBalance_mul_abs_im_le_norm w hw (LambertDigits.Collision.ePhase θ)
    (LambertDigits.Collision.norm_ePhase θ)
  rw [exponentPolynomial_ePhase] at h
  simpa only [LambertDigits.Collision.ePhase, Complex.exp_ofReal_mul_I_im] using h

end LambertDigits.NumberFields.Binary.Distance
