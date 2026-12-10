import LambertDigits.Pisot.Transfer.Corollary94
import Mathlib.Algebra.Group.Int.Units

/-! # The literal quadratic bases in Corollary

The two signs and the ranges of the integer parameter are the ones in
the manuscript.  Algebraic integrality, the contracting conjugate,
nonintegrality and degree two are proved, rather than supplied as inputs.
-/

noncomputable section

open Polynomial

namespace LambertDigits.Pisot.Transfer

def QuadraticParameters (k ε : ℤ) : Prop :=
  (ε = -1 ∧ 1 ≤ k) ∨ (ε = 1 ∧ 3 ≤ k)

def quadraticPolynomial (k ε : ℤ) : Polynomial ℤ :=
  X ^ 2 - C k * X + C ε

def quadraticDiscriminant (k ε : ℤ) : ℝ := (k : ℝ) ^ 2 - 4 * (ε : ℝ)

def quadraticBeta (k ε : ℤ) : ℝ :=
  ((k : ℝ) + Real.sqrt (quadraticDiscriminant k ε)) / 2

theorem quadraticPolynomial_monic (k ε : ℤ) :
    (quadraticPolynomial k ε).Monic := by
  have hdeg : (C k * X - C ε : Polynomial ℤ).degree < (2 : ℕ) := by
    apply lt_of_le_of_lt (degree_sub_le _ _)
    apply max_lt
    · exact (degree_C_mul_X_le k).trans_lt (by norm_num)
    · exact degree_C_le.trans_lt (by norm_num)
  have heq : quadraticPolynomial k ε = X ^ 2 - (C k * X - C ε) := by
    unfold quadraticPolynomial
    ring
  rw [heq]
  exact monic_X_pow_sub hdeg

theorem quadraticPolynomial_natDegree (k ε : ℤ) :
    (quadraticPolynomial k ε).natDegree = 2 := by
  unfold quadraticPolynomial
  rw [natDegree_add_C, natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · have h := natDegree_C_mul_le k (X : Polynomial ℤ)
    simp only [natDegree_X, natDegree_pow] at h ⊢
    omega

theorem quadraticParameters_sign {k ε : ℤ} (h : QuadraticParameters k ε) :
    ε = 1 ∨ ε = -1 := by
  rcases h with h | h
  · exact Or.inr h.1
  · exact Or.inl h.1

theorem quadraticParameters_one_le {k ε : ℤ} (h : QuadraticParameters k ε) :
    1 ≤ k := by
  rcases h with h | h
  · exact h.2
  · omega

theorem five_le_quadraticDiscriminant {k ε : ℤ} (h : QuadraticParameters k ε) :
    5 ≤ quadraticDiscriminant k ε := by
  rcases h with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    norm_num [quadraticDiscriminant]
    nlinarith [sq_nonneg ((k : ℝ) - 1)]
  · have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
    norm_num [quadraticDiscriminant]
    nlinarith [sq_nonneg ((k : ℝ) - 3)]

theorem one_lt_quadraticBeta {k ε : ℤ} (h : QuadraticParameters k ε) :
    1 < quadraticBeta k ε := by
  have hd := five_le_quadraticDiscriminant h
  have hs := Real.sqrt_nonneg (quadraticDiscriminant k ε)
  have hs2 := Real.sq_sqrt (show 0 ≤ quadraticDiscriminant k ε by linarith)
  have hs1 : 1 < Real.sqrt (quadraticDiscriminant k ε) := by nlinarith
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast quadraticParameters_one_le h
  dsimp only [quadraticBeta]
  linarith

theorem quadraticBeta_root {k ε : ℤ} (h : QuadraticParameters k ε) :
    quadraticBeta k ε ^ 2 - (k : ℝ) * quadraticBeta k ε + (ε : ℝ) = 0 := by
  have hd := five_le_quadraticDiscriminant h
  have hs2 := Real.sq_sqrt (show 0 ≤ quadraticDiscriminant k ε by linarith)
  dsimp only [quadraticDiscriminant] at hs2
  dsimp only [quadraticBeta, quadraticDiscriminant]
  nlinarith

theorem quadratic_root_isIntegral {k ε : ℤ} {β : ℝ}
    (hroot : β ^ 2 - (k : ℝ) * β + (ε : ℝ) = 0) : IsIntegral ℤ β := by
  refine ⟨quadraticPolynomial k ε, quadraticPolynomial_monic k ε, ?_⟩
  change Polynomial.aeval β (quadraticPolynomial k ε) = 0
  simpa [quadraticPolynomial] using hroot

theorem quadratic_conjugate_eq_div {k ε : ℤ} {β : ℝ} (hβ : 1 < β)
    (hroot : β ^ 2 - (k : ℝ) * β + (ε : ℝ) = 0) :
    (k : ℝ) - β = (ε : ℝ) / β := by
  apply (eq_div_iff (show β ≠ 0 by linarith)).mpr
  nlinarith

theorem quadratic_conjugate_abs_lt_one {k ε : ℤ} {β : ℝ} (hβ : 1 < β)
    (hε : ε = 1 ∨ ε = -1)
    (hroot : β ^ 2 - (k : ℝ) * β + (ε : ℝ) = 0) :
    |(k : ℝ) - β| < 1 := by
  have hεabs : |(ε : ℝ)| = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [quadratic_conjugate_eq_div hβ hroot, abs_div, hεabs,
    abs_of_pos (show 0 < β by linarith)]
  exact (div_lt_one (show 0 < β by linarith)).mpr hβ

theorem quadratic_root_not_integer {k ε : ℤ} {β : ℝ} (hβ : 1 < β)
    (hε : ε = 1 ∨ ε = -1)
    (hroot : β ^ 2 - (k : ℝ) * β + (ε : ℝ) = 0) :
    ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β := by
  rintro ⟨z, rfl⟩
  have hz : (1 : ℤ) < z := by exact_mod_cast hβ
  have hr : z ^ 2 - k * z + ε = 0 := by exact_mod_cast hroot
  rcases hε with rfl | rfl
  · have hm : z * (k - z) = 1 := by nlinarith
    have hh := Int.eq_one_or_neg_one_of_mul_eq_one hm
    omega
  · have hm : z * (z - k) = 1 := by nlinarith
    have hh := Int.eq_one_or_neg_one_of_mul_eq_one hm
    omega

theorem quadratic_root_isPisot {k ε : ℤ} {β : ℝ} (hβ : 1 < β)
    (hε : ε = 1 ∨ ε = -1)
    (hroot : β ^ 2 - (k : ℝ) * β + (ε : ℝ) = 0) :
    LambertDigits.Pisot.Geometry.IsPisot β := by
  have hi := quadratic_root_isIntegral hroot
  have heval : Polynomial.aeval β (quadraticPolynomial k ε) = 0 := by
    simpa [quadraticPolynomial] using hroot
  have hdvd := minpoly.isIntegrallyClosed_dvd hi heval
  refine ⟨hβ, hi, ?_⟩
  intro z hz hne
  have hzquad := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hz
  have hzroot : z ^ 2 - (k : ℂ) * z + (ε : ℂ) = 0 := by
    simpa [quadraticPolynomial] using hzquad
  have hrootC : (β : ℂ) ^ 2 - (k : ℂ) * (β : ℂ) + (ε : ℂ) = 0 := by
    exact_mod_cast hroot
  have hfactor : (z - (β : ℂ)) * (z - ((k : ℂ) - (β : ℂ))) = 0 := by
    calc
      _ = (z ^ 2 - (k : ℂ) * z + (ε : ℂ)) -
          ((β : ℂ) ^ 2 - (k : ℂ) * (β : ℂ) + (ε : ℂ)) := by ring
      _ = 0 := by rw [hzroot, hrootC]; ring
  have heq : z = ((k : ℝ) - β : ℝ) := by
    rcases mul_eq_zero.mp hfactor with hzβ | hzk
    · exact (hne (sub_eq_zero.mp hzβ)).elim
    · simpa using sub_eq_zero.mp hzk
  rw [heq, Complex.norm_real, Real.norm_eq_abs]
  exact quadratic_conjugate_abs_lt_one hβ hε hroot

theorem quadratic_root_degree {k ε : ℤ} {β : ℝ} (hβ : 1 < β)
    (hε : ε = 1 ∨ ε = -1)
    (hroot : β ^ 2 - (k : ℝ) * β + (ε : ℝ) = 0) :
    LambertDigits.Pisot.Geometry.pisotDegree β = 2 := by
  have hp := quadratic_root_isPisot hβ hε hroot
  have hlo := LambertDigits.Pisot.Geometry.two_le_pisotDegree_of_not_integer hp
    (quadratic_root_not_integer hβ hε hroot)
  have heval : Polynomial.aeval β (quadraticPolynomial k ε) = 0 := by
    simpa [quadraticPolynomial] using hroot
  have hdvd := minpoly.isIntegrallyClosed_dvd hp.2.1 heval
  have hhi := Polynomial.natDegree_le_of_dvd hdvd (quadraticPolynomial_monic k ε).ne_zero
  rw [quadraticPolynomial_natDegree] at hhi
  exact Nat.le_antisymm hhi hlo

theorem quadraticBeta_isPisot {k ε : ℤ} (h : QuadraticParameters k ε) :
    LambertDigits.Pisot.Geometry.IsPisot (quadraticBeta k ε) :=
  quadratic_root_isPisot (one_lt_quadraticBeta h)
    (quadraticParameters_sign h) (quadraticBeta_root h)

theorem quadraticBeta_not_integer {k ε : ℤ} (h : QuadraticParameters k ε) :
    ¬ LambertDigits.Pisot.Geometry.IsIntegerBase (quadraticBeta k ε) :=
  quadratic_root_not_integer (one_lt_quadraticBeta h)
    (quadraticParameters_sign h) (quadraticBeta_root h)

theorem quadraticBeta_degree {k ε : ℤ} (h : QuadraticParameters k ε) :
    LambertDigits.Pisot.Geometry.pisotDegree (quadraticBeta k ε) = 2 :=
  quadratic_root_degree (one_lt_quadraticBeta h)
    (quadraticParameters_sign h) (quadraticBeta_root h)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.quadraticBeta_isPisot
#print axioms LambertDigits.Pisot.Transfer.quadraticBeta_not_integer
#print axioms LambertDigits.Pisot.Transfer.quadraticBeta_degree
