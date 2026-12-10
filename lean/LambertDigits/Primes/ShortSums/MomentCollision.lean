import LambertDigits.Primes.ShortSums.MomentHoelder
import LambertDigits.Primes.ShortSums.MomentCollisionFrequency

/-! # Collision energy: a sharp Hölder saving for a fixed collision -/

noncomputable section
open Finset MeasureTheory Complex
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

local instance (D : Type*) [Fintype D] : IsProbabilityMeasure (torusHaar D) :=
  torusHaar_probability D

/-- Integrated Young: equal (b−1)-moments control the mixed product. -/
theorem integral_collision_le_moment {D : Type*} [Fintype D]
    (F G : C(UnitAddTorus D, ℂ)) {b : ℕ} (hb : 2 ≤ b)
    (heq : (∫ α : UnitAddTorus D, ‖G α‖ ^ (2 * (b - 1)) ∂torusHaar D) =
      ∫ α : UnitAddTorus D, ‖F α‖ ^ (2 * (b - 1)) ∂torusHaar D) :
    (∫ α : UnitAddTorus D, ‖G α * (F α) ^ (b - 2)‖ ^ (2 : ℕ) ∂torusHaar D) ≤
      ∫ α : UnitAddTorus D, ‖F α‖ ^ (2 * (b - 1)) ∂torusHaar D := by
  have hr : (0 : ℝ) < (b - 1 : ℕ) := by exact_mod_cast (show 0 < b - 1 by omega)
  have hL : Integrable
      (fun α : UnitAddTorus D => ‖G α * (F α) ^ (b - 2)‖ ^ (2 : ℕ)) (torusHaar D) :=
    ((G.continuous.mul (F.continuous.pow _)).norm.pow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hR₁ : Integrable
      (fun α : UnitAddTorus D => (1 / ((b - 1 : ℕ) : ℝ)) * ‖G α‖ ^ (2 * (b - 1)))
      (torusHaar D) :=
    ((G.continuous.norm.pow _).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hR₂ : Integrable
      (fun α : UnitAddTorus D => (((b - 2 : ℕ) : ℝ) / ((b - 1 : ℕ) : ℝ)) *
        ‖F α‖ ^ (2 * (b - 1))) (torusHaar D) :=
    ((F.continuous.norm.pow _).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpoint (α : UnitAddTorus D) :
      ‖G α * (F α) ^ (b - 2)‖ ^ (2 : ℕ) ≤
        (1 / ((b - 1 : ℕ) : ℝ)) * ‖G α‖ ^ (2 * (b - 1)) +
          (((b - 2 : ℕ) : ℝ) / ((b - 1 : ℕ) : ℝ)) * ‖F α‖ ^ (2 * (b - 1)) := by
    simpa only [norm_mul, norm_pow, mul_pow, ← pow_mul, Nat.mul_comm (b - 2) 2] using
      collision_young (norm_nonneg (G α)) (norm_nonneg (F α)) hb
  have h := integral_mono hL (hR₁.add hR₂) hpoint
  rw [integral_add' hR₁ hR₂, integral_const_mul, integral_const_mul, heq] at h
  have hsum : (1 : ℝ) + ((b - 2 : ℕ) : ℝ) = ((b - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 + (b - 2) = b - 1 by omega)
  calc
    _ ≤ _ := h
    _ = _ := by
      rw [← add_mul, ← add_div, hsum, div_self hr.ne', one_mul]

/-- A fixed collision costs at most the immediately preceding moment. -/
theorem collision_energy_le_previous_moment {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) {b : ℕ} (hb : 2 ≤ b) :
    (collisionEnergy f b : ℝ) ≤ (frequencyEnergy f (b - 1) : ℝ) := by
  rw [← integral_collision_eq_count f b, ← moment_fourier_polynomial f (b - 1)]
  exact integral_collision_le_moment (fourierPolynomial f)
    (fourierPolynomial (fun i => (2 : ℤ) • f i)) hb
    (moment_fourier_polynomial_smul f 2 (by norm_num) (b - 1))

/-- The actual Hölder saving required for conditioning. -/
theorem collision_energy_le {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) {b : ℕ} (hb : 2 ≤ b) :
    (collisionEnergy f b : ℝ) ≤
      (frequencyEnergy f b : ℝ) ^ (((b - 1 : ℕ) : ℝ) / (b : ℝ)) := by
  apply (collision_energy_le_previous_moment f hb).trans
  simpa only [moment_fourier_polynomial] using integral_moment_step (fourierPolynomial f) hb

#print axioms integral_collision_le_moment
#print axioms collision_energy_le_previous_moment
#print axioms collision_energy_le

end LambertDigits.Primes.ShortSums
