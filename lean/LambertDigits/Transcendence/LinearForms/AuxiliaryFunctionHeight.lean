import LambertDigits.Transcendence.LinearForms.AuxiliaryFunctionMatrix
import LambertDigits.Transcendence.LinearForms.FeldmanBounds
import LambertDigits.Transcendence.LinearForms.FeldmanLcm

/-! # Houses and integral-basis coordinates of the concrete auxiliary-function matrix

The uniform exponential estimate needed
later is not asserted from a mere norm adapter. The integral-basis
constant appears separately in `LambertDigits.Transcendence.LinearForms.IntegralBasisBound`.
-/

noncomputable section

open scoped BigOperators Matrix NumberField

namespace LambertDigits.Transcendence.LinearForms

attribute [local instance] Matrix.seminormedAddCommGroup

/-- The matrix norm is the supremum of its integer coordinates. -/
theorem cw_seed_coordinate_norm_le_of_house (b : BakerPair)
    (Cb H : ℝ) (hCb : 0 ≤ Cb) (hH : 0 ≤ H)
    (hb : ∀ (α : 𝓞 b.K) (i : b.K →+* ℂ),
      ‖(cwIntegralBasis b).repr α i‖ ≤ Cb * NumberField.house (α : b.K))
    (P : CWParameters) (p : ℤ) (q : ℕ) (hq : 1 ≤ q)
    (hentry : ∀ row col, NumberField.house (cwSeedEntry b P p q row col) ≤ H) :
    ‖cwSeedIntegerCoordinateMatrix b P p q hq‖ ≤ Cb * H := by
  classical
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hCb hH)).mpr
  intro row
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hCb hH)).mpr
  intro col
  change ‖(cwIntegralBasis b).repr (cwSeedIntegerMatrix b P p q hq row.1 col) row.2‖ ≤ _
  exact (hb _ _).trans (mul_le_mul_of_nonneg_left (hentry row.1 col) hCb)

/-- The Cauchy bound holds under every embedding and hence for the house. -/
theorem dyadicFeldmanBasis_derivative_house_le (b : BakerPair) (R M : ℕ)
    (i : Fin R × Fin M) (r s : ℕ) :
    NumberField.house (((Polynomial.derivative^[r])
      (dyadicFeldmanBasis (F := b.K) R M i)).eval (s : b.K)) ≤
      (r.factorial : ℝ) * Real.exp ((M : ℝ) * ((s : ℝ) + 2 * (R : ℝ) + 1)) := by
  classical
  unfold NumberField.house
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro σ
  change ‖σ (((Polynomial.derivative^[r])
    (dyadicFeldmanBasis (F := b.K) R M i)).eval (s : b.K))‖ ≤ _
  rw [map_eval_iterate_derivative_dyadicFeldmanBasis, map_natCast]
  simpa only [Complex.norm_natCast] using
    dyadicFeldmanBasis_derivative_eval_norm_le R M i r (s : ℂ)

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cw_seed_coordinate_norm_le_of_house
#print axioms LambertDigits.Transcendence.LinearForms.dyadicFeldmanBasis_derivative_house_le
