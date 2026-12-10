import LambertDigits.Transcendence.LinearForms.AnalyticCWJets

/-! Normalization identities of the actual CW jets. -/

noncomputable section
open scoped BigOperators
open Polynomial

namespace LambertDigits.Transcendence.LinearForms

theorem cwScaledFeldmanPolynomial_derivative_eval (P : CWParameters)
    (J r : ℕ) (t : Fin P.R × Fin P.M) (z : ℂ) :
    (((Polynomial.derivative^[r]) (cwScaledFeldmanPolynomial P J t)).eval z) =
      ((2 : ℂ) ^ (J * r))⁻¹ *
        (((Polynomial.derivative^[r])
          (dyadicFeldmanBasis (F := ℂ) P.R P.M t)).eval (z / (2 : ℂ) ^ J)) := by
  unfold cwScaledFeldmanPolynomial
  rw [iterate_derivative_comp_affine]
  simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X, add_zero]
  rw [inv_pow, ← pow_mul]
  congr 2
  rw [div_eq_mul_inv, mul_comm]

theorem cwAnalyticJet_eq_exponentialPolynomialJet (b : BakerPair) (P : CWParameters)
    (p : ℤ) (q J r k : ℕ) (c : CWCoefficients P) :
    cwAnalyticJet b P p q J r k c =
      exponentialPolynomialJet
        (fun col : CWSeedCols P => cwScaledFeldmanPolynomial P J col.1)
        (fun col : CWSeedCols P => (c col.1 col.2.1 col.2.2 : ℂ))
        (fun col : CWSeedCols P => ((col.2.1 : ℕ) : ℂ) +
          ((col.2.2 : ℕ) : ℂ) * ((p : ℂ) / (q : ℂ)))
        (Real.log (b.u : ℝ) : ℂ) r k := by
  funext z
  unfold cwAnalyticJet exponentialPolynomialJet
  simp only [Fintype.sum_prod_type, cwScaledFeldmanPolynomial_derivative_eval]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _ht
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro j _hj
  apply Finset.sum_congr rfl
  intro ell _hell
  ring

theorem cwAnalyticJet_iteratedDeriv (b : BakerPair) (P : CWParameters)
    (p : ℤ) (q J r k m : ℕ) (c : CWCoefficients P) (z : ℂ) :
    iteratedDeriv m (cwAnalyticJet b P p q J r k c) z =
      ∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) *
        (Real.log (b.u : ℝ) : ℂ) ^ (m - v) *
          cwAnalyticJet b P p q J (r + v) (k + (m - v)) c z := by
  simp only [cwAnalyticJet_eq_exponentialPolynomialJet]
  exact exponentialPolynomialJet_iteratedDeriv _ _ _ _ _ _ _ _

theorem cwComplexJet_ofReal (b : BakerPair) (P : CWParameters)
    (p : ℤ) (q J r k : ℕ) (c : CWCoefficients P) (z : ℝ) :
    cwComplexJet b P p q J r k c (z : ℂ) =
      (cwJet b P p q J r k c z : ℂ) := by
  have hp (t : Fin P.R × Fin P.M) :=
    map_eval_iterate_derivative_dyadicFeldmanBasis Complex.ofRealHom
      P.R P.M t r (z / (2 : ℝ) ^ J)
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat] at hp
  unfold cwComplexJet cwJet
  push_cast
  simp_rw [hp]

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cwScaledFeldmanPolynomial_derivative_eval
#print axioms LambertDigits.Transcendence.LinearForms.cwAnalyticJet_eq_exponentialPolynomialJet
#print axioms LambertDigits.Transcendence.LinearForms.cwAnalyticJet_iteratedDeriv
#print axioms LambertDigits.Transcendence.LinearForms.cwComplexJet_ofReal
