import LambertDigits.NumberFields.Binary.Law.ResonanceArithmetic
import LambertDigits.Collision.TestFunctions

/-!
# Multiplicative tests of the actual partially active data

The normalization accounts for E(1) and U(1), including all exceptional
zero valuations. In particular, E(n)-E(1) is a difference in ℝ;
truncated subtraction in the natural numbers would be incorrect.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law
namespace PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem unitMark_one_isUnit (R : ℕ) :
    IsUnit (d.unitMark 1 : ZMod (c ^ R)) := by
  apply (ZMod.coe_int_isUnit_iff_isCoprime _ _).mpr
  rw [isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
  simpa [Int.gcd] using (d.unitMark_one_coprime.pow_right R).gcd_eq_one

theorem character_initial_norm (R : ℕ)
    (χ : DirichletCharacter ℂ (c ^ R)) :
    ‖χ (d.unitMark 1 : ZMod (c ^ R))‖ = 1 := by
  obtain ⟨u, hu⟩ := d.unitMark_one_isUnit R
  rw [← hu]
  exact χ.unit_norm_eq_one u

theorem character_initial_ne_zero (R : ℕ)
    (χ : DirichletCharacter ℂ (c ^ R)) :
    χ (d.unitMark 1 : ZMod (c ^ R)) ≠ 0 := by
  intro h
  have hn := d.character_initial_norm R χ
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

def phasesTest {R : ℕ} (χ : DirichletCharacter ℂ (c ^ R))
    (θ : ℝ) (n : ℕ) : ℂ :=
  (χ (d.unitMark n : ZMod (c ^ R)) / χ (d.unitMark 1 : ZMod (c ^ R))) *
    LambertDigits.Collision.ePhase (θ * ((d.exponent n : ℝ) - (d.initialExponent : ℝ)))

theorem phases_test_bound {R : ℕ} (χ : DirichletCharacter ℂ (c ^ R))
    (θ : ℝ) (n : ℕ) : ‖d.phasesTest χ θ n‖ ≤ 1 := by
  simpa only [phasesTest, norm_mul, norm_div, LambertDigits.Collision.norm_ePhase,
    d.character_initial_norm R χ, div_one, mul_one] using
    χ.norm_le_one (d.unitMark n : ZMod (c ^ R))

theorem phases_test_one_bounded_multiplicative {R : ℕ}
    (χ : DirichletCharacter ℂ (c ^ R)) (θ : ℝ) :
    LambertDigits.Collision.OneBoundedMultiplicative (d.phasesTest χ θ) := by
  refine ⟨d.phases_test_bound χ θ, ?_, ?_⟩
  · simp only [phasesTest, d.exponent_one, sub_self, mul_zero,
      LambertDigits.Collision.ePhase_zero, mul_one, div_self (d.character_initial_ne_zero R χ)]
  · intro m n hmn
    have he : (d.exponent (m * n) : ℝ) - d.initialExponent =
        ((d.exponent m : ℝ) - d.initialExponent) +
          ((d.exponent n : ℝ) - d.initialExponent) := by
      have h := d.exponent_mul_add_initial hmn
      have h' : (d.exponent (m * n) : ℝ) + d.initialExponent =
          (d.exponent m : ℝ) + d.exponent n := by exact_mod_cast h
      linarith
    have hu : χ (d.unitMark (m * n) : ZMod (c ^ R)) *
          χ (d.unitMark 1 : ZMod (c ^ R)) =
        χ (d.unitMark m : ZMod (c ^ R)) * χ (d.unitMark n : ZMod (c ^ R)) := by
      have h := congrArg (fun z : ℤ => χ (z : ZMod (c ^ R)))
        (d.unitMark_mul_mul_one hmn)
      simpa only [Int.cast_mul, map_mul] using h
    have hc : χ (d.unitMark (m * n) : ZMod (c ^ R)) /
          χ (d.unitMark 1 : ZMod (c ^ R)) =
        (χ (d.unitMark m : ZMod (c ^ R)) / χ (d.unitMark 1 : ZMod (c ^ R))) *
          (χ (d.unitMark n : ZMod (c ^ R)) / χ (d.unitMark 1 : ZMod (c ^ R))) := by
      rw [div_mul_div_comm]
      apply (div_eq_div_iff (d.character_initial_ne_zero R χ)
        (mul_ne_zero (d.character_initial_ne_zero R χ)
          (d.character_initial_ne_zero R χ))).mpr
      calc
        _ = (χ (d.unitMark (m * n) : ZMod (c ^ R)) *
            χ (d.unitMark 1 : ZMod (c ^ R))) *
            χ (d.unitMark 1 : ZMod (c ^ R)) := by ring
        _ = _ := by rw [hu]
    simp only [phasesTest, he, mul_add, LambertDigits.Collision.ePhase_add, hc]
    ring

theorem continuous_phases_test {R : ℕ}
    (χ : DirichletCharacter ℂ (c ^ R)) (n : ℕ) :
    Continuous (fun θ : ℝ => d.phasesTest χ θ n) :=
  continuous_const.mul
    (LambertDigits.Collision.continuous_ePhase.comp (continuous_id.mul continuous_const))

/-- Actual prime phases use the full local exponent. -/
theorem phases_test_prime {R : ℕ} (χ : DirichletCharacter ℂ (c ^ R))
    (θ : ℝ) (p : ℕ) (hp : Nat.Prime p) (hS : p ∉ d.factors.S₀) :
    d.phasesTest χ θ p = LambertDigits.Collision.ePhase (θ * (d.e p 1 : ℝ)) := by
  rw [phasesTest, d.unitMark_prime p hp hS,
    div_self (d.character_initial_ne_zero R χ), one_mul,
    d.exponent_prime p hp hS, Nat.cast_add, add_sub_cancel_left]

/-- Rescaling divides only by the actual phase period and retains the prime weight. -/
theorem phases_test_div_prime {R : ℕ} (χ : DirichletCharacter ℂ (c ^ R))
    (θ : ℝ) (p : ℕ) (hp : Nat.Prime p) (hS : p ∉ d.factors.S₀) :
    d.phasesTest χ (θ / t) p =
      if p ∈ d.factors.P₀ then LambertDigits.Collision.ePhase (θ * d.factors.primeMultiplier p) else 1 := by
  rw [d.phases_test_prime χ (θ / t) p hp hS]
  by_cases hP : p ∈ d.factors.P₀
  · rw [if_pos hP, (d.ordinary_one_active p hP).1, Nat.cast_mul,
      ← mul_assoc, div_mul_cancel₀ θ (by exact_mod_cast Nat.ne_of_gt d.one_le_t)]
  · rw [if_neg hP, (d.ordinary_one_inactive p hp hS hP).1]
    simp

#print axioms phases_test_one_bounded_multiplicative
#print axioms phases_test_div_prime
end PartiallyActiveData
end LambertDigits.NumberFields.Binary.Law
