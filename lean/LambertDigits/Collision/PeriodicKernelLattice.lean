import LambertDigits.Collision.KernelLattice
import LambertDigits.Collision.KernelRemainder
import LambertDigits.Collision.PeriodicMarks

/-!
# Poisson summation with a fixed periodic pair weight

The modulus is fixed before the outer
limit. Decomposition into residue classes gives exactly the period
average of the weight, independently of the integer center.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The average of the values at canonical representatives `0,...,q-1`. -/
def periodicWeightMean (q : ℕ) (A : ℤ → ℂ) : ℂ :=
  (q : ℂ)⁻¹ * ∑ b : Fin q, A (b : ℕ)

/-- An absolutely convergent weighted kernel series. -/
theorem periodic_kernel_summable {L M : ℝ} (hL : 1 ≤ L)
    (A : ℤ → ℂ) (hA : ∀ b, ‖A b‖ ≤ M) (J : ℤ) :
    Summable (fun b : ℤ => A b * kernel L ((J - b : ℤ) : ℝ)) := by
  obtain ⟨C, hC, hk⟩ := kernel_lattice_norm_bound
  apply ((hk L hL J).1.mul_left M).of_norm_bounded
  intro b
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hA b) (norm_nonneg _)

/-- Each residue class contributes exactly `1/q`. Finite summation leaves
exactly the period average; no asymptotic lattice error occurs. -/
theorem periodic_kernel_tsum {q : ℕ} (hq : 0 < q) {L M : ℝ}
    (hL : 2 * (q : ℝ) ≤ L) (A : ℤ → ℂ)
    (hper : Function.Periodic A (q : ℤ)) (hA : ∀ b, ‖A b‖ ≤ M) (J : ℤ) :
    (∑' b : ℤ, A b * kernel L ((J - b : ℤ) : ℝ)) =
      periodicWeightMean q A := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL1 : 1 ≤ L := by linarith
  let f : ℤ → ℂ := fun b => A b * kernel L ((J - b : ℤ) : ℝ)
  have hf : Summable f := periodic_kernel_summable hL1 A hA J
  let e : Fin q × ℤ ≃ ℤ := (Equiv.prodComm (Fin q) ℤ).trans (Int.divModEquiv q).symm
  have he (p : Fin q × ℤ) : e p = p.2 * q + (p.1 : ℕ) := rfl
  have hp (p : Fin q × ℤ) : A (e p) = A (p.1 : ℕ) := by
    rw [he, add_comm]
    exact hper.int_mul p.2 _
  have hfe : Summable (fun p : Fin q × ℤ => f (e p)) := e.summable_iff.mpr hf
  calc
    _ = ∑' p : Fin q × ℤ, f (e p) := (e.tsum_eq f).symm
    _ = ∑' b : Fin q, ∑' n : ℤ, f (e (b, n)) := hfe.tsum_prod
    _ = ∑ b : Fin q, A (b : ℕ) * (q : ℂ)⁻¹ := by
      rw [tsum_fintype]
      apply sum_congr rfl
      intro b hb
      have hfn (n : ℤ) : f (e (b, n)) =
          A (b : ℕ) * kernel L ((J - ((b : ℕ) + q * n) : ℤ) : ℝ) := by
        dsimp only [f]
        rw [hp, he]
        congr 2
        ring
      simp_rw [hfn]
      rw [tsum_mul_left, kernel_poisson_residue hq hL]
    _ = periodicWeightMean q A := by
      rw [periodicWeightMean, ← sum_mul, mul_comm]

#print axioms periodic_kernel_tsum

end LambertDigits.Collision
