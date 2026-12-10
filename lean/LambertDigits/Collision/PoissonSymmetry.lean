import LambertDigits.Collision.TwoShiftConnection
import LambertDigits.Collision.PoissonDifferenceRates
import LambertDigits.Collision.KernelDecay

/-!
# Product symmetry of the actual Poisson difference

Passing from ordered to unordered
positive gaps costs exactly a factor 1/2. Symmetry is established
for the concrete product law of (Z_0,Z_b).
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

/-- Exchanging the two actually independent coordinates negates J.
The reindexing applies to every test; summability is additionally
established in the later analytic applications. -/
theorem poisson_difference_mean_neg (μ : ℝ) (F : ℤ → ℂ) :
    poissonDifferenceMean μ (fun J => F (-J)) = poissonDifferenceMean μ F := by
  unfold poissonDifferenceMean
  calc
    _ = ∑' nm : ℕ × ℕ, Complex.ofReal
        (LambertDigits.Arithmetic.Model.PaperParameter.poissonMass μ nm.2 *
          LambertDigits.Arithmetic.Model.PaperParameter.poissonMass μ nm.1) * F ((nm.1 : ℤ) - nm.2) := by
      apply tsum_congr
      intro nm
      dsimp only
      rw [neg_sub, mul_comm (LambertDigits.Arithmetic.Model.PaperParameter.poissonMass μ nm.1)]
    _ = _ := (Equiv.prodComm ℕ ℕ).tsum_eq (fun nm : ℕ × ℕ =>
      Complex.ofReal (LambertDigits.Arithmetic.Model.PaperParameter.poissonMass μ nm.1 *
        LambertDigits.Arithmetic.Model.PaperParameter.poissonMass μ nm.2) * F ((nm.2 : ℤ) - nm.1))

/-- Evenness of the kernel and symmetry of the difference identify the
two signs of a fixed gap. -/
theorem poisson_kernel_plus_eq_minus (μ L b : ℝ) :
    poissonDifferenceMean μ (fun J => kernel L ((J : ℝ) + b)) =
      poissonDifferenceMean μ (fun J => kernel L ((J : ℝ) - b)) := by
  have hh := poisson_difference_mean_neg μ (fun J => kernel L ((J : ℝ) - b))
  have he : (fun J : ℤ => kernel L (((-J : ℤ) : ℝ) - b)) =
      (fun J : ℤ => kernel L ((J : ℝ) + b)) := by
    funext J
    rw [Int.cast_neg, show -(J : ℝ) - b = -((J : ℝ) + b) by ring, kernel_even]
  rw [he] at hh
  exact hh

/-- The finite positive Poisson sum supplied directly by the model adapter. -/
def poissonKernelSum (μ L : ℝ) (K : ℕ) : ℂ :=
  ∑ b ∈ Icc 1 K, poissonDifferenceMean μ (fun J => kernel L ((J : ℝ) - (b : ℝ)))

/-- The symmetrically truncated grid sum, including the zero gap. -/
def kernelSymmetricSum (L : ℝ) (K : ℕ) (J : ℤ) : ℂ :=
  kernel L J + ∑ b ∈ Icc 1 K,
    (kernel L ((J : ℝ) - (b : ℝ)) + kernel L ((J : ℝ) + (b : ℝ)))

#print axioms poisson_difference_mean_neg
#print axioms poisson_kernel_plus_eq_minus

end LambertDigits.Collision
