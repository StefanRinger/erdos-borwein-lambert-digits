import LambertDigits.Primes.ShortSums.LogTaylor

/-! # Taylor replacement of the logarithmic phase and its bilinear coefficients -/

noncomputable section
open Complex Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- Radian coefficient of the monomial `x^(j+1)y^(j+1)`.
For normalized torus characters, divide by `2π`. -/
def logTaylorCoeff (t v : ℝ) (j : ℕ) : ℝ :=
  -t * (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) / v ^ (j + 1)

theorem logTaylorCoeff_sum (k : ℕ) (t v x y : ℝ) :
    -t * logTaylor k (x * y / v) =
      ∑ j ∈ Finset.range k, logTaylorCoeff t v j * x ^ (j + 1) * y ^ (j + 1) := by
  rw [logTaylor, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [logTaylorCoeff, div_pow, mul_pow]
  ring

theorem exp_logTaylorCoeff_sum (k : ℕ) (t v x y : ℝ) :
    Complex.exp (-Complex.I * (t : ℂ) *
      ((Real.log v + logTaylor k (x * y / v) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log v : ℂ)) *
        Complex.exp (Complex.I *
          ((∑ j ∈ Finset.range k, logTaylorCoeff t v j * x ^ (j + 1) * y ^ (j + 1) : ℝ) : ℂ)) := by
  rw [← logTaylorCoeff_sum, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_logPhase_sub_logTaylor_le (k : ℕ) (t : ℝ) {v h : ℝ}
    (hv : 0 < v) (hh : 0 ≤ h) :
    ‖Complex.exp (-Complex.I * (t : ℂ) * (Real.log (v + h) : ℂ)) -
      Complex.exp (-Complex.I * (t : ℂ) *
        ((Real.log v + logTaylor k (h / v) : ℝ) : ℂ))‖ ≤
      |t| * (h / v) ^ (k + 1) := by
  have hcast (a : ℝ) : Complex.I * ((-t * a : ℝ) : ℂ) =
      -Complex.I * (t : ℂ) * (a : ℂ) := by push_cast; ring
  have h := norm_exp_I_mul_sub_exp_I_mul_le (-t * Real.log (v + h))
    (-t * (Real.log v + logTaylor k (h / v)))
  rw [hcast, hcast, ← mul_sub, abs_mul, abs_neg] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (abs_log_shift_sub_logTaylor_le k hv hh) (abs_nonneg t))

/-- The polynomial double-sum phase, already with the correct sign. -/
theorem norm_logPhase_sub_bilinear_le (k : ℕ) (t : ℝ) {v x y : ℝ}
    (hv : 0 < v) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖Complex.exp (-Complex.I * (t : ℂ) * (Real.log (v + x * y) : ℂ)) -
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log v : ℂ)) *
        Complex.exp (Complex.I *
          ((∑ j ∈ Finset.range k, logTaylorCoeff t v j * x ^ (j + 1) * y ^ (j + 1) : ℝ) : ℂ))‖ ≤
      |t| * (x * y / v) ^ (k + 1) := by
  rw [← exp_logTaylorCoeff_sum]
  exact norm_logPhase_sub_logTaylor_le k t hv (mul_nonneg hx hy)

/-- Uniform finite summation of the Taylor error. -/
theorem norm_sum_logPhase_sub_logTaylor_le {ι : Type*} (S : Finset ι)
    (k : ℕ) (t : ℝ) (v : ι → ℝ) {V h : ℝ} (hV : 0 < V) (hh : 0 ≤ h)
    (hv : ∀ i ∈ S, V ≤ v i) :
    ‖(∑ i ∈ S, Complex.exp (-Complex.I * (t : ℂ) * (Real.log (v i + h) : ℂ))) -
      (∑ i ∈ S, Complex.exp (-Complex.I * (t : ℂ) *
        ((Real.log (v i) + logTaylor k (h / v i) : ℝ) : ℂ)))‖ ≤
      (S.card : ℝ) * |t| * (h / V) ^ (k + 1) := by
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ i ∈ S, (Complex.exp (-Complex.I * (t : ℂ) * (Real.log (v i + h) : ℂ)) -
      Complex.exp (-Complex.I * (t : ℂ) *
        ((Real.log (v i) + logTaylor k (h / v i) : ℝ) : ℂ)))‖
      ≤ ∑ i ∈ S, |t| * (h / V) ^ (k + 1) := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i hi
        refine (norm_logPhase_sub_logTaylor_le k t (hV.trans_le (hv i hi)) hh).trans ?_
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
        exact pow_le_pow_left₀ (div_nonneg hh (hV.trans_le (hv i hi)).le)
          (div_le_div_of_nonneg_left hh hV (hv i hi)) _
    _ = (S.card : ℝ) * |t| * (h / V) ^ (k + 1) := by simp [mul_assoc]

#print axioms logTaylorCoeff_sum
#print axioms norm_logPhase_sub_bilinear_le
#print axioms norm_sum_logPhase_sub_logTaylor_le

end LambertDigits.Primes.ShortSums
