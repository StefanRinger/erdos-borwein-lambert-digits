import LambertDigits.Transcendence.LinearForms.AnalyticDerivatives
import LambertDigits.Transcendence.LinearForms.AuxiliaryFunctionMatrix

/-! CW jets over ℂ and their perturbed entire family. -/

noncomputable section
open scoped BigOperators
open Polynomial

namespace LambertDigits.Transcendence.LinearForms

def cwComplexJet (b : BakerPair) (P : CWParameters) (p : ℤ) (q J r k : ℕ)
    (c : CWCoefficients P) (z : ℂ) : ℂ :=
  ((2 : ℂ) ^ (J * r))⁻¹ *
    ∑ t, ∑ i, ∑ j, (c t i j : ℂ) *
      ((((Polynomial.derivative^[r])
          (dyadicFeldmanBasis (F := ℂ) P.R P.M t)).eval (z / (2 : ℂ) ^ J)) *
        (((i : ℕ) : ℂ) + ((j : ℕ) : ℂ) * ((p : ℂ) / (q : ℂ))) ^ k *
        Complex.exp ((((i : ℕ) : ℂ) * (Real.log (b.u : ℝ) : ℂ) +
          ((j : ℕ) : ℂ) * (Real.log (b.v : ℝ) : ℂ)) * z))

def cwAnalyticJet (b : BakerPair) (P : CWParameters) (p : ℤ) (q J r k : ℕ)
    (c : CWCoefficients P) (z : ℂ) : ℂ :=
  ((2 : ℂ) ^ (J * r))⁻¹ *
    ∑ t, ∑ i, ∑ j, (c t i j : ℂ) *
      ((((Polynomial.derivative^[r])
          (dyadicFeldmanBasis (F := ℂ) P.R P.M t)).eval (z / (2 : ℂ) ^ J)) *
        (((i : ℕ) : ℂ) + ((j : ℕ) : ℂ) * ((p : ℂ) / (q : ℂ))) ^ k *
        Complex.exp ((Real.log (b.u : ℝ) : ℂ) *
          (((i : ℕ) : ℂ) + ((j : ℕ) : ℂ) * ((p : ℂ) / (q : ℂ))) * z))

def cwScaledFeldmanPolynomial (P : CWParameters) (J : ℕ)
    (t : Fin P.R × Fin P.M) : ℂ[X] :=
  (dyadicFeldmanBasis (F := ℂ) P.R P.M t).comp
    (C (((2 : ℂ) ^ J)⁻¹) * X + C 0)

theorem cwComplexJet_differentiable (b : BakerPair) (P : CWParameters)
    (p : ℤ) (q J r k : ℕ) (c : CWCoefficients P) :
    Differentiable ℂ (cwComplexJet b P p q J r k c) := by
  unfold cwComplexJet
  fun_prop

theorem cwAnalyticJet_differentiable (b : BakerPair) (P : CWParameters)
    (p : ℤ) (q J r k : ℕ) (c : CWCoefficients P) :
    Differentiable ℂ (cwAnalyticJet b P p q J r k c) := by
  unfold cwAnalyticJet
  fun_prop

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cwComplexJet_differentiable
#print axioms LambertDigits.Transcendence.LinearForms.cwAnalyticJet_differentiable
