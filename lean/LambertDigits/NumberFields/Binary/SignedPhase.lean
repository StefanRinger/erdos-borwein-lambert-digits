import LambertDigits.NumberFields.Binary.SignedMarks
import LambertDigits.NumberFields.Binary.GroupResonance

/-! # Exact phase and range-sum adapters for the extra half arc -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary

/-- The finite ZMod sum is the literal initial period sum. -/
theorem sum_zmod_val_eq_sum_range {q : ℕ} [NeZero q] (f : ℕ → ℂ) :
    (∑ z : ZMod q, f z.val) = ∑ n ∈ range q, f n := by
  have hv (z : Fin q) : (ZMod.finEquiv q z).val = z.val := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ k => rfl
  have hs := Equiv.sum_comp (ZMod.finEquiv q).toEquiv (fun z : ZMod q => f z.val)
  simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, hv] at hs
  rw [Fin.sum_univ_eq_sum_range] at hs
  exact hs.symm

/-- The ordinary half-period exponential is exactly the negative sign. -/
theorem ePhase_one_half : LambertDigits.Collision.ePhase (1 / 2) = -1 := by
  unfold LambertDigits.Collision.ePhase
  rw [show (2 * Real.pi * (1 / 2) : ℝ) = Real.pi by ring, Complex.exp_pi_mul_I]

/-- The actual signed integer difference has the same half phase as the
sum of the two natural exponents. No subtraction is truncated. -/
theorem ePhase_half_nat_difference (E n : ℕ) :
    LambertDigits.Collision.ePhase ((1 / 2 : ℝ) * ((E : ℝ) - n)) = (-1 : ℂ) ^ (E + n) := by
  have he : (1 / 2 : ℝ) * ((E : ℝ) - n) =
      (1 / 2 : ℝ) * ((E + n : ℕ) : ℝ) + -(n : ℝ) := by push_cast; ring
  have hi : LambertDigits.Collision.ePhase (-(n : ℝ)) = 1 := by
    rw [LambertDigits.Collision.ePhase_eq_phaseChar]
    simpa only [Int.cast_neg, Int.cast_natCast] using LambertDigits.Digits.Laws.phaseChar_intCast (-(n : ℤ))
  rw [he, LambertDigits.Collision.ePhase_add, hi, mul_one, ePhase_nat_mul_right, ePhase_one_half]

namespace Law.PartiallyActiveData
variable {c t : ℕ} (d : Law.PartiallyActiveData c t)

/-- The proxy has exact zero mean in the range-sum convention of the
periodic Poisson kernel. -/
theorem signedPeriodicMark_range_sum_zero (q P k : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (T : ℤ → ℂ) :
    (∑ n ∈ range (signedPeriod q (signedLocalModulus P k)),
      d.signedPeriodicMark q P k χ T n) = 0 := by
  rw [← sum_zmod_val_eq_sum_range]
  exact d.signedPeriodicMark_period_sum_zero q P k χ hχ T

/-- The finite proxy approximates the literal original half-frequency test. -/
theorem signedMarkedTest_eq_half_phase (T : ℤ → ℂ) (n : ℕ) :
    d.signedMarkedTest T n = T (d.unitMark n) *
      LambertDigits.Collision.ePhase ((1 / 2 : ℝ) * ((d.exponent n : ℝ) - n)) := by
  rw [ePhase_half_nat_difference]
  rfl

end Law.PartiallyActiveData
#print axioms ePhase_half_nat_difference
#print axioms Law.PartiallyActiveData.signedPeriodicMark_range_sum_zero
end LambertDigits.NumberFields.Binary
