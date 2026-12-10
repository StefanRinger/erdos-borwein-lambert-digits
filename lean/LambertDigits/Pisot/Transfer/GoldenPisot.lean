import LambertDigits.Pisot.Transfer.PisotNonresonance
import LambertDigits.Pisot.Geometry.PisotAlgebra
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The golden ratio as an actual noninteger quadratic Pisot number

The polynomial, integrality, contraction of the other root, nonintegrality and
degree are proved here.  No extra algebraic premise is needed when specializing
the Pisot endpoints to the golden ratio.
-/

noncomputable section
open Polynomial
open scoped goldenRatio

namespace LambertDigits.Pisot.Transfer

def goldenPolynomial : Polynomial ℤ := X ^ 2 - (X + 1)

theorem goldenPolynomial_monic : goldenPolynomial.Monic := by
  unfold goldenPolynomial
  apply Polynomial.monic_X_pow_sub
  have hd : (X + (1 : Polynomial ℤ)).degree = 1 := by
    simpa only [Polynomial.C_1] using Polynomial.degree_X_add_C (1 : ℤ)
  rw [hd]
  norm_num

theorem goldenPolynomial_natDegree : goldenPolynomial.natDegree = 2 := by
  unfold goldenPolynomial
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · have hd : (X + (1 : Polynomial ℤ)).natDegree = 1 := by
      simpa only [Polynomial.C_1] using Polynomial.natDegree_X_add_C (1 : ℤ)
    rw [hd]
    norm_num

theorem goldenPolynomial_aeval : Polynomial.aeval φ goldenPolynomial = 0 := by
  simp [goldenPolynomial]

theorem goldenRatio_isIntegral : IsIntegral ℤ φ :=
  ⟨goldenPolynomial, goldenPolynomial_monic, goldenPolynomial_aeval⟩

theorem goldenRatio_not_integer : ¬ LambertDigits.Pisot.Geometry.IsIntegerBase φ := by
  rintro ⟨z, hz⟩
  exact Real.goldenRatio_irrational.ne_int z hz

theorem goldenRatio_isPisot : LambertDigits.Pisot.Geometry.IsPisot φ := by
  refine ⟨Real.one_lt_goldenRatio, goldenRatio_isIntegral, ?_⟩
  intro z hz hne
  have hd : minpoly ℤ φ ∣ goldenPolynomial :=
    minpoly.isIntegrallyClosed_dvd goldenRatio_isIntegral goldenPolynomial_aeval
  have hpz : Polynomial.aeval z goldenPolynomial = 0 :=
    Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (Int.castRingHom ℂ) z hd hz
  have hzquad : z ^ 2 - (z + 1) = 0 := by
    simpa [goldenPolynomial] using hpz
  have hsum : (φ : ℂ) + (ψ : ℂ) = 1 := by
    exact_mod_cast Real.goldenRatio_add_goldenConj
  have hmul : (φ : ℂ) * (ψ : ℂ) = -1 := by
    exact_mod_cast Real.goldenRatio_mul_goldenConj
  have hfactor : (z - (φ : ℂ)) * (z - (ψ : ℂ)) = 0 := by
    calc
      _ = z ^ 2 - z * ((φ : ℂ) + (ψ : ℂ)) + (φ : ℂ) * (ψ : ℂ) := by ring
      _ = z ^ 2 - (z + 1) := by rw [hsum, hmul]; ring
      _ = 0 := hzquad
  rcases mul_eq_zero.mp hfactor with hzφ | hzψ
  · exact (hne (sub_eq_zero.mp hzφ)).elim
  · rw [sub_eq_zero.mp hzψ, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg Real.goldenConj_neg]
    linarith [Real.neg_one_lt_goldenConj]

theorem goldenRatio_pisotDegree : LambertDigits.Pisot.Geometry.pisotDegree φ = 2 := by
  have hlo := LambertDigits.Pisot.Geometry.two_le_pisotDegree_of_not_integer
    goldenRatio_isPisot goldenRatio_not_integer
  have hhi : (minpoly ℤ φ).natDegree ≤ goldenPolynomial.natDegree :=
    Polynomial.natDegree_le_natDegree
      (minpoly.min ℤ φ goldenPolynomial_monic goldenPolynomial_aeval)
  rw [goldenPolynomial_natDegree] at hhi
  exact Nat.le_antisymm hhi hlo

theorem goldenRatio_minpoly : minpoly ℤ φ = goldenPolynomial := by
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic goldenRatio_isIntegral) goldenPolynomial_monic
    (minpoly.isIntegrallyClosed_dvd goldenRatio_isIntegral goldenPolynomial_aeval)
  change goldenPolynomial.natDegree ≤ LambertDigits.Pisot.Geometry.pisotDegree φ
  rw [goldenPolynomial_natDegree, goldenRatio_pisotDegree]

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.goldenRatio_isPisot
#print axioms LambertDigits.Pisot.Transfer.goldenRatio_not_integer
#print axioms LambertDigits.Pisot.Transfer.goldenRatio_pisotDegree
#print axioms LambertDigits.Pisot.Transfer.goldenRatio_minpoly
