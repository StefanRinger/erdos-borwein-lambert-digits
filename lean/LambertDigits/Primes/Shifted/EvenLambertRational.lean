import LambertDigits.Primes.Shifted.FibonacciIdentities
import Mathlib.NumberTheory.Real.Irrational

/-! # The rational and irrational parts of the even golden Lambert kernel -/

noncomputable section
open Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Twist LambertDigits.Divisors
open scoped Classical BigOperators goldenRatio
namespace LambertDigits.Primes.Shifted
set_option backward.isDefEq.respectTransparency false

/-- The rational part of sqrt(5)/(phi^a-1) at a positive even index. -/
def evenGoldenRationalPart (a : ℕ) : ℚ :=
  ((quadraticV 1 (-1) a : ℚ)+2)/(2*(Nat.fib a : ℚ))

/-- Fibonacci subsums: at every positive even index, the
irrational part of the scaled Lambert kernel is exactly -sqrt(5)/2.
-/
theorem even_golden_lambert_decomposition {a : ℕ} (ha : 0<a) (he : Even a) :
    Real.sqrt 5/(φ^a-1)=(evenGoldenRationalPart a : ℝ)-Real.sqrt 5/2 := by
  have hp : QuadraticParameters 1 (-1) := Or.inl ⟨rfl, by norm_num⟩
  have hconj := LambertDigits.NumberFields.Quadratic.quadratic_conjugate_pow_negative (by norm_num : (1 : ℤ)≤1) a
  rw [if_pos he] at hconj
  have hu := quadraticU_binet_mul (quadraticBeta_root hp) a
  rw [quadraticBeta_gap, hconj] at hu
  have hv := quadraticV_binet (quadraticBeta_root hp) a
  rw [hconj] at hv
  simp only [LambertDigits.NumberFields.Quadratic.quadraticU_one_neg_one, Int.cast_natCast,
    LambertDigits.NumberFields.Quadratic.quadraticBeta_one_neg_one, quadraticDiscriminant,
    Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_pow, mul_neg, mul_one,
    sub_neg_eq_add, show (1+4 : ℝ)=5 by norm_num] at hu hv
  have hb : 1<φ^a := one_lt_pow₀ goldenRatio_isPisot.1 ha.ne'
  have hb0 : φ^a≠0 := by positivity
  have hF : (Nat.fib a : ℝ)≠0 := by
    have hh := Nat.fib_pos.mpr ha
    exact_mod_cast hh.ne'
  have hrel : ((quadraticV 1 (-1) a : ℝ)+2)*(φ^a-1)=
      (Nat.fib a : ℝ)*Real.sqrt 5*(φ^a+1) := by
    have hi : φ^a*(φ^a)⁻¹=1 := mul_inv_cancel₀ hb0
    nlinarith [congrArg (fun x : ℝ=>x*(φ^a+1)) hu, congrArg (fun x : ℝ=>x*(φ^a-1)) hv]
  unfold evenGoldenRationalPart
  push_cast
  field_simp [hF, (ne_of_gt (sub_pos.mpr hb))]
  nlinarith [hrel]

/-- A finite even Lambert combination has an explicit rational part
and a sqrt(5) coefficient given by the ordinary sum of its integers. -/
theorem finite_even_lambert_decomposition (c : ℕ → ℤ) (N : ℕ)
    (he : ∀ a : ℕ, 0<a → c a≠0 → Even a) :
    (∑ a ∈ Icc 1 N, (c a : ℝ)*(Real.sqrt 5/(φ^a-1))) =
      ((∑ a ∈ Icc 1 N, (c a : ℚ)*evenGoldenRationalPart a : ℚ) : ℝ)-
        ((∑ a ∈ Icc 1 N, c a : ℤ) : ℝ)*Real.sqrt 5/2 := by
  have ht (a : ℕ) (ha : a∈Icc 1 N) :
      (c a : ℝ)*(Real.sqrt 5/(φ^a-1))=
      ((c a : ℚ)*evenGoldenRationalPart a : ℚ)-(c a : ℝ)*Real.sqrt 5/2 := by
    by_cases hc : c a=0
    · simp [hc]
    · rw [even_golden_lambert_decomposition (mem_Icc.mp ha).1 (he a (mem_Icc.mp ha).1 hc)]
      push_cast
      ring
  rw [sum_congr rfl ht]
  simp only [sum_sub_distrib, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
    Int.cast_sum, ← sum_div, ← sum_mul]

/-- A nonzero integer total coefficient makes a finite even golden
Lambert combination irrational. -/
theorem finite_even_lambert_irrational (c : ℕ → ℤ) (N : ℕ)
    (he : ∀ a : ℕ, 0<a → c a≠0 → Even a)
    (hs : (∑ a ∈ Icc 1 N, c a : ℤ)≠0) :
    Irrational (∑ a ∈ Icc 1 N, (c a : ℝ)*(Real.sqrt 5/(φ^a-1))) := by
  rw [finite_even_lambert_decomposition c N he]
  have h5 : Irrational (Real.sqrt 5) := by
    simpa using (by norm_num : Nat.Prime 5).irrational_sqrt
  exact ((h5.intCast_mul hs).div_ratCast (by norm_num : (2 : ℚ)≠0)).ratCast_sub _

end LambertDigits.Primes.Shifted
#print axioms LambertDigits.Primes.Shifted.even_golden_lambert_decomposition
#print axioms LambertDigits.Primes.Shifted.finite_even_lambert_decomposition
#print axioms LambertDigits.Primes.Shifted.finite_even_lambert_irrational
