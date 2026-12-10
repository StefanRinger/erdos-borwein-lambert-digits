import LambertDigits.Transcendence.LinearForms.ValueGapField
import LambertDigits.Transcendence.LinearForms.FeldmanRationalDerivative
import LambertDigits.Transcendence.LinearForms.AuxiliaryFunctionMatrix

/-! # A common integrality denominator for the actual half-lattice jets

The following
denominator comes from the already established rational Feldman derivative
denominator, the frequency denominator q^T, and the outer dyadic scaling. No house or size estimate is assumed here.
-/

noncomputable section

open scoped BigOperators

namespace LambertDigits.Transcendence.LinearForms

def cwHalfJetDenominator (P : CWParameters) (q J : ℕ) : ℕ :=
  (2 ^ (J + 1)) ^ (2 * P.R * P.M) * feldmanLcm P.R ^ P.T *
    2 ^ (J * P.T) * q ^ P.T

theorem cwHalfJetDenominator_pos (P : CWParameters) (q J : ℕ) (hq : 1 ≤ q) :
    0 < cwHalfJetDenominator P q J := by
  exact Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (pow_pos (pow_pos (by norm_num) _) _)
      (pow_pos (feldmanLcm_pos P.R) _)) (pow_pos (by norm_num) _))
    (pow_pos (by omega) _)

/-- The rational Feldman derivative becomes integral with the common denominator. -/
theorem cwHalfJet_feldman_common_denominator {F : Type*} [Field F] [CharZero F]
    (P : CWParameters) (J r s : ℕ) (hr : r ≤ P.T) (t : Fin P.R × Fin P.M) :
    ∃ z : ℤ, ((2 : F) ^ (J + 1)) ^ (2 * P.R * P.M) *
      (feldmanLcm P.R : F) ^ P.T *
      (((Polynomial.derivative^[r])
        (dyadicFeldmanBasis (F := F) P.R P.M t)).eval
          ((s : F) / (2 : F) ^ (J + 1))) = (z : F) := by
  obtain ⟨z, hz⟩ := feldmanBasis_rational_common_denominator (F := F)
    P.R (2 ^ (J + 1)) (t.1 : ℕ) ((t.2 : ℕ) + 1) P.M s r P.T
    (pow_pos (by norm_num) _) (by omega) hr
  refine ⟨z, ?_⟩
  simpa only [Nat.cast_pow, Nat.cast_ofNat, dyadicFeldmanBasis] using hz

/-- Exact cancellation of the outer dyadic derivative scaling. -/
theorem dyadic_derivative_denominator_cancel {F : Type*} [Field F] [CharZero F]
    (J r T : ℕ) (hr : r ≤ T) :
    (2 : F) ^ (J * T) * ((2 : F) ^ (J * r))⁻¹ =
      (2 : F) ^ (J * (T - r)) := by
  have he : J * T = J * (T - r) + J * r := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hr]
  rw [he, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), mul_one]

theorem cwHalfJet_summand_isIntegral (b : BakerPair) (P : CWParameters) (p : ℤ)
    (q J r k s : ℕ) (hq : 1 ≤ q) (hr : r ≤ P.T) (hk : k ≤ P.T)
    (c : CWCoefficients P) (t : Fin P.R × Fin P.M) (i j : Fin (P.L + 1)) :
    IsIntegral ℤ ((cwHalfJetDenominator P q J : cwRootField b) *
      ((2 : cwRootField b) ^ (J * r))⁻¹ * (c t i j : cwRootField b) *
      ((((Polynomial.derivative^[r])
          (dyadicFeldmanBasis (F := cwRootField b) P.R P.M t)).eval
            ((s : cwRootField b) / (2 : cwRootField b) ^ (J + 1))) *
        (((i : ℕ) : cwRootField b) + ((j : ℕ) : cwRootField b) *
          ((p : cwRootField b) / (q : cwRootField b))) ^ k *
        (cwRootU b ^ ((i : ℕ) * s) * cwRootV b ^ ((j : ℕ) * s)))) := by
  obtain ⟨z, hz⟩ := cwHalfJet_feldman_common_denominator
    (F := cwRootField b) P J r s hr t
  have hf := frequency_common_denominator_int (F := cwRootField b)
    (i : ℕ) (j : ℕ) p q k P.T hq hk
  have heq : (cwHalfJetDenominator P q J : cwRootField b) *
      ((2 : cwRootField b) ^ (J * r))⁻¹ * (c t i j : cwRootField b) *
      ((((Polynomial.derivative^[r])
          (dyadicFeldmanBasis (F := cwRootField b) P.R P.M t)).eval
            ((s : cwRootField b) / (2 : cwRootField b) ^ (J + 1))) *
        (((i : ℕ) : cwRootField b) + ((j : ℕ) : cwRootField b) *
          ((p : cwRootField b) / (q : cwRootField b))) ^ k *
        (cwRootU b ^ ((i : ℕ) * s) * cwRootV b ^ ((j : ℕ) * s))) =
      (2 : cwRootField b) ^ (J * (P.T - r)) * (c t i j : cwRootField b) *
        (z : cwRootField b) *
        (((q : ℤ) ^ (P.T - k) * ((q : ℤ) * (i : ℕ) + (j : ℕ) * p) ^ k : ℤ) :
          cwRootField b) * (cwRootU b ^ ((i : ℕ) * s) * cwRootV b ^ ((j : ℕ) * s)) := by
    rw [← hz, ← hf, ← dyadic_derivative_denominator_cancel J r P.T hr]
    simp only [cwHalfJetDenominator, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [heq]
  exact ((((isIntegral_natCast 2).pow _).mul (isIntegral_intCast _)).mul
    (isIntegral_intCast _)).mul (isIntegral_intCast _) |>.mul
      ((cwRootU_isIntegral b).pow _ |>.mul ((cwRootV_isIntegral b).pow _))

/-- The actual half-lattice jet is an algebraic integer after multiplication by D_J. -/
theorem cwHalfJetAlgebraic_denominator_isIntegral (b : BakerPair) (P : CWParameters)
    (p : ℤ) (q J r k s : ℕ) (hq : 1 ≤ q) (hr : r ≤ P.T) (hk : k ≤ P.T)
    (c : CWCoefficients P) :
    IsIntegral ℤ ((cwHalfJetDenominator P q J : cwRootField b) *
      cwHalfJetAlgebraic b P p q J r k s c) := by
  classical
  rw [cwHalfJetAlgebraic, ← mul_assoc, Finset.mul_sum]
  apply IsIntegral.sum
  intro t _
  rw [Finset.mul_sum]
  apply IsIntegral.sum
  intro i _
  rw [Finset.mul_sum]
  apply IsIntegral.sum
  intro j _
  rw [← mul_assoc]
  exact cwHalfJet_summand_isIntegral b P p q J r k s hq hr hk c t i j

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cwHalfJetDenominator_pos
#print axioms LambertDigits.Transcendence.LinearForms.cwHalfJet_feldman_common_denominator
#print axioms LambertDigits.Transcendence.LinearForms.dyadic_derivative_denominator_cancel
#print axioms LambertDigits.Transcendence.LinearForms.cwHalfJet_summand_isIntegral
#print axioms LambertDigits.Transcendence.LinearForms.cwHalfJetAlgebraic_denominator_isIntegral
