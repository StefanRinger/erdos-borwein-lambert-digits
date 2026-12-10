import LambertDigits.Correlation.Natural.PhasesInterpolation
import LambertDigits.Correlation.Natural.Sums
import LambertDigits.Collision.TestFunctions

/-!
# Multiplicative phase shifting for the logarithmic frequency boundary

The first factor is multiplied by the existing omega test function.
The second remains arbitrary. The finite-sum adapter uses zero extension
only at arguments established to be positive.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Correlation.Natural

/-- Multiplicative phase shifting of the first factor. -/
def omegaTwist (g : ℕ → ℂ) (s : ℝ) : ℕ → ℂ :=
  fun n => g n * LambertDigits.Collision.omegaTest s n

theorem omegaTwist_oneBoundedMultiplicative {g : ℕ → ℂ}
    (hg : LambertDigits.Collision.OneBoundedMultiplicative g) (s : ℝ) :
    LambertDigits.Collision.OneBoundedMultiplicative (omegaTwist g s) := by
  have ho := LambertDigits.Collision.omegaTest_oneBoundedMultiplicative s
  refine ⟨?_, ?_, ?_⟩
  · intro n
    simpa only [omegaTwist, norm_mul, LambertDigits.Collision.norm_omegaTest, mul_one] using hg.1 n
  · change g 1 * LambertDigits.Collision.omegaTest s 1 = 1
    rw [hg.2.1, ho.2.1, mul_one]
  · intro m n hmn
    change g (m * n) * LambertDigits.Collision.omegaTest s (m * n) =
      (g m * LambertDigits.Collision.omegaTest s m) * (g n * LambertDigits.Collision.omegaTest s n)
    rw [hg.2.2 m n hmn, ho.2.2 m n hmn]
    ring

theorem full_active_omega_twist {A X : ℝ} {g : ℕ → ℂ} {ϑ : ℝ}
    (hg : LambertDigits.Correlation.Interface.FullyActive A X g ϑ) (s : ℝ) :
    LambertDigits.Correlation.Interface.FullyActive A X (omegaTwist g s) (ϑ + s) := by
  intro p hp hlo hhi
  change g p * LambertDigits.Collision.omegaTest s p = LambertDigits.Collision.ePhase (ϑ + s)
  rw [hg p hp hlo hhi, LambertDigits.Collision.omegaTest_prime s hp]
  exact (LambertDigits.Collision.ePhase_add ϑ s).symm

/-- Exact matching of the shifted factor with the remainder polynomial.
The intermediate index `j+1` is the same as in the interpolation identity. -/
theorem omegaTwist_product_eq (g₁ g₂ : ℕ → ℂ) (t : ℝ)
    (j n h : ℕ) :
    omegaTwist g₁ (((j + 1 : ℕ) : ℝ) * t) (n + h) * g₂ n =
      (g₁ (n + h) * g₂ n) *
        LambertDigits.Collision.ePhase (((j + 1 : ℕ) : ℝ) * (t * (LambertDigits.Arithmetic.Model.omega (n + h) : ℝ))) := by
  simp only [omegaTwist, LambertDigits.Collision.omegaTest, mul_assoc]
  ring

/-- Modulus one and a positive natural shift: the Correlation sum is exactly
the finite phase-twist sum, without an endpoint error.
-/
theorem prog_sum_omega_twist_eq (g₁ g₂ : ℕ → ℂ) (t : ℝ)
    (j h U V : ℕ) :
    LambertDigits.Correlation.Interface.progressionCorrelationSum (omegaTwist g₁ (((j + 1 : ℕ) : ℝ) * t)) g₂
      (h : ℤ) 0 0 1 U V =
      ∑ n ∈ Ioc U V, (g₁ (n + h) * g₂ n) *
        LambertDigits.Collision.ePhase (((j + 1 : ℕ) : ℝ) * (t * (LambertDigits.Arithmetic.Model.omega (n + h) : ℝ))) := by
  rw [prog_sum_w1_dyadic_eq]
  exact sum_congr rfl (fun n _ => omegaTwist_product_eq g₁ g₂ t j n h)

#print axioms omegaTwist_oneBoundedMultiplicative
#print axioms full_active_omega_twist
#print axioms omegaTwist_product_eq
#print axioms prog_sum_omega_twist_eq

end LambertDigits.Correlation.Natural
