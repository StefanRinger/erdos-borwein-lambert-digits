import LambertDigits.Primes.ShortSums.TaylorDoubleSum

/-! # Connecting the radian Taylor phase to the normalized Korobov kernel -/

noncomputable section
open Complex Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

def taylorGamma (k : ℕ) (t v : ℝ) (j : Fin k) : ℝ :=
  logTaylorCoeff t v j.val / (2 * Real.pi)

theorem two_pi_mul_taylorGamma (k : ℕ) (t v : ℝ) (j : Fin k) :
    2 * Real.pi * taylorGamma k t v j = logTaylorCoeff t v j.val := by
  rw [taylorGamma]
  exact mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)

theorem abs_taylorGamma {k : ℕ} (t : ℝ) {v : ℝ} (hv : 0 < v) (j : Fin k) :
    |taylorGamma k t v j| =
      |t| / (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) * v ^ (j.val + 1)) := by
  have hj : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by positivity
  have hpi : 0 < 2 * Real.pi := by positivity
  simp only [taylorGamma, logTaylorCoeff, abs_div, abs_mul, abs_neg,
    abs_pow, abs_one, one_pow, mul_one, abs_of_pos hj, abs_of_pos hv, abs_of_pos hpi]
  ring

theorem taylorGamma_ne_zero {k : ℕ} {t v : ℝ} (ht : t ≠ 0) (hv : 0 < v) (j : Fin k) :
    taylorGamma k t v j ≠ 0 := by
  apply abs_pos.mp
  rw [abs_taylorGamma t hv j]
  exact div_pos (abs_pos.mpr ht) (by positivity)

theorem sum_Icc_one_eq_sum_fin {A : Type*} [AddCommMonoid A] (f : ℕ → A) (m : ℕ) :
    (∑ x ∈ Finset.Icc 1 m, f x) = ∑ x : Fin m, f (x.val + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Fin.sum_univ_eq_sum_range (fun n => f (n + 1))]
  simp only [Nat.add_sub_cancel, Nat.add_comm 1]

/-- Exact identity, without a hidden 2π factor or any change
to the positive representatives in the two summation variables. -/
theorem bilinear_taylor_sum_eq_korobov (k m : ℕ) (t v : ℝ) :
    bilinearTaylorSum k t v m = korobovDoubleSum k m (taylorGamma k t v) := by
  unfold bilinearTaylorSum korobovDoubleSum
  rw [sum_Icc_one_eq_sum_fin]
  apply Finset.sum_congr rfl
  intro x hx
  rw [sum_Icc_one_eq_sum_fin]
  apply Finset.sum_congr rfl
  intro y hy
  unfold bilinearTaylorPhase
  congr 2
  rw [Finset.mul_sum]
  have heq :
      (∑ j : Fin k, 2 * Real.pi *
        (taylorGamma k t v j * ((x.val + 1 : ℕ) : ℝ) ^ (j.val + 1) *
          ((y.val + 1 : ℕ) : ℝ) ^ (j.val + 1))) =
      ∑ j : Fin k, logTaylorCoeff t v j.val *
        ((x.val + 1 : ℕ) : ℝ) ^ (j.val + 1) *
          ((y.val + 1 : ℕ) : ℝ) ^ (j.val + 1) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [← mul_assoc, ← mul_assoc, two_pi_mul_taylorGamma]
  rw [heq, Fin.sum_univ_eq_sum_range (fun j => logTaylorCoeff t v j *
    ((x.val + 1 : ℕ) : ℝ) ^ (j + 1) * ((y.val + 1 : ℕ) : ℝ) ^ (j + 1))]

#print axioms abs_taylorGamma
#print axioms bilinear_taylor_sum_eq_korobov

end LambertDigits.Primes.ShortSums
