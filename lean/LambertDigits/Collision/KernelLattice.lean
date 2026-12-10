import LambertDigits.Collision.KernelPoisson

/-!
# Poisson summation on a fixed residue class lattice

The lattice may have any positive real
spacing. In particular, a fixed modulus `q` gives exactly `1/q`;
no additional factor arises from rescaling.
-/

noncomputable section
open MeasureTheory FourierTransform
open scoped Topology BigOperators

namespace LambertDigits.Collision

theorem kernel_rescale {L q : ℝ} (hL : 0 < L) (hq : 0 < q) (x : ℝ) :
    kernel L (q * x) = (q : ℂ)⁻¹ * kernel (L / q) x := by
  rw [kernel_scaling hL, kernel_scaling (div_pos hL hq)]
  have harg : q * x / L = x / (L / q) := by
    field_simp [hL.ne', hq.ne']
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hc : (q : ℂ)⁻¹ * ((L / q : ℝ) : ℂ)⁻¹ = (L : ℂ)⁻¹ := by
    push_cast
    field_simp
  rw [harg, ← mul_assoc, hc]

theorem kernel_poisson_step {L q : ℝ} (hq : 0 < q) (hL : 2 * q ≤ L) (x : ℝ) :
    (∑' n : ℤ, kernel L (x + q * n)) = (q : ℂ)⁻¹ := by
  have hLp : 0 < L := by linarith
  have hscaled : 2 ≤ L / q := (le_div_iff₀ hq).mpr hL
  have he (n : ℤ) : kernel L (x + q * n) =
      (q : ℂ)⁻¹ * kernel (L / q) (x / q + n) := by
    rw [show x + q * (n : ℝ) = q * (x / q + n) by field_simp]
    exact kernel_rescale hLp hq _
  simp_rw [he]
  rw [tsum_mul_left, kernel_poisson_one hscaled, mul_one]

theorem kernel_poisson_step_sub {L q : ℝ} (hq : 0 < q) (hL : 2 * q ≤ L) (x : ℝ) :
    (∑' n : ℤ, kernel L (x - q * n)) = (q : ℂ)⁻¹ := by
  have he (n : ℤ) : kernel L (x - q * n) = kernel L (-x + q * n) := by
    rw [show x - q * (n : ℝ) = -(-x + q * n) by ring, kernel_even]
  simp_rw [he]
  exact kernel_poisson_step hq hL (-x)

/-- The residue class form with the sign from the collision defect. -/
theorem kernel_poisson_residue {L : ℝ} {q : ℕ} (hq : 0 < q)
    (hL : 2 * (q : ℝ) ≤ L) (J b : ℤ) :
    (∑' n : ℤ, kernel L ((J - (b + q * n) : ℤ) : ℝ)) = (q : ℂ)⁻¹ := by
  have he (n : ℤ) : kernel L ((J - (b + q * n) : ℤ) : ℝ) =
      kernel L (((J - b : ℤ) : ℝ) - (q : ℝ) * n) := by
    congr 1
    push_cast
    ring
  simp_rw [he]
  exact kernel_poisson_step_sub (by exact_mod_cast hq) hL _

#print axioms kernel_poisson_step
#print axioms kernel_poisson_residue

end LambertDigits.Collision
