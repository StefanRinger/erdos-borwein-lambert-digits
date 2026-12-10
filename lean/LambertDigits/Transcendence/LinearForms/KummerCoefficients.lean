import LambertDigits.Transcendence.LinearForms.DyadicClosure
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Real.Basic

/-! # Change of coefficients for algebraic Feldman jets

Ring homomorphisms between fields preserve the Feldman basis, its iterated
algebraic derivatives, and their evaluations. The final theorem is the
concrete adapter from the real subfield to the real numbers at the dyadic
evaluation points of the Kummer step.
-/

noncomputable section

open Polynomial

namespace LambertDigits.Transcendence.LinearForms

variable {F G : Type*} [Field F] [Field G]

@[simp]
theorem map_feldmanDelta (f : F →+* G) (R : ℕ) :
    (feldmanDelta F R).map f = feldmanDelta G R := by
  simp [feldmanDelta]

@[simp]
theorem map_dyadicFeldmanBasis (f : F →+* G) (R M : ℕ)
    (t : Fin R × Fin M) :
    (dyadicFeldmanBasis (F := F) R M t).map f =
      dyadicFeldmanBasis (F := G) R M t := by
  simp [dyadicFeldmanBasis, Polynomial.map_comp]

theorem map_iterate_derivative_dyadicFeldmanBasis
    (f : F →+* G) (R M : ℕ) (t : Fin R × Fin M) (r : ℕ) :
    ((Polynomial.derivative^[r]) (dyadicFeldmanBasis (F := F) R M t)).map f =
      (Polynomial.derivative^[r]) (dyadicFeldmanBasis (F := G) R M t) := by
  rw [← Polynomial.iterate_derivative_map, map_dyadicFeldmanBasis]

theorem map_eval_iterate_derivative_dyadicFeldmanBasis
    (f : F →+* G) (R M : ℕ) (t : Fin R × Fin M) (r : ℕ) (z : F) :
    f (((Polynomial.derivative^[r])
      (dyadicFeldmanBasis (F := F) R M t)).eval z) =
      ((Polynomial.derivative^[r])
        (dyadicFeldmanBasis (F := G) R M t)).eval (f z) := by
  rw [← Polynomial.eval_map_apply, map_iterate_derivative_dyadicFeldmanBasis]

/-- Exact cast equality for the real Kummer coefficient adapter. -/
theorem subfield_eval_iterate_derivative_dyadicFeldmanBasis
    (K : Subfield ℝ) (R M : ℕ) (t : Fin R × Fin M) (r J s : ℕ) :
    ((((Polynomial.derivative^[r])
        (dyadicFeldmanBasis (F := K) R M t)).eval
        ((s : K) / (2 : K) ^ J) : K) : ℝ) =
      ((Polynomial.derivative^[r])
        (dyadicFeldmanBasis (F := ℝ) R M t)).eval
        ((s : ℝ) / (2 : ℝ) ^ J) := by
  have h := map_eval_iterate_derivative_dyadicFeldmanBasis
    K.subtype R M t r ((s : K) / (2 : K) ^ J)
  norm_num at h
  exact h

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.map_feldmanDelta
#print axioms LambertDigits.Transcendence.LinearForms.map_dyadicFeldmanBasis
#print axioms LambertDigits.Transcendence.LinearForms.map_iterate_derivative_dyadicFeldmanBasis
#print axioms LambertDigits.Transcendence.LinearForms.map_eval_iterate_derivative_dyadicFeldmanBasis
#print axioms LambertDigits.Transcendence.LinearForms.subfield_eval_iterate_derivative_dyadicFeldmanBasis
