import LambertDigits.Collision.PeriodicKernelLattice
import LambertDigits.Collision.KernelTail
import LambertDigits.Collision.SymmetricSeries
import LambertDigits.Collision.PoissonKernelMean

/-!
# Truncating a periodically weighted Poisson sum

Absolute kernel bounds control every
pair weight in the unit disk. The constants are independent of the
fixed modulus; the modulus enters only through the threshold `2q≤L`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

def periodicKernelSymmetricSum (A : ℤ → ℂ) (L : ℝ) (K : ℕ) (J : ℤ) : ℂ :=
  A 0 * kernel L J + ∑ b ∈ Icc 1 K,
    (A b * kernel L ((J : ℝ) - (b : ℝ)) +
      A (-(b : ℤ)) * kernel L ((J : ℝ) + (b : ℝ)))

/-- A weight in the unit disk cannot increase the absolute kernel tail mass. -/
theorem periodicKernelSymmetricSum_truncation_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ L : ℝ, 2 * (q : ℝ) ≤ L →
      ∀ K : ℕ, 1 ≤ K → ∀ A : ℤ → ℂ, Function.Periodic A (q : ℤ) →
      (∀ b, ‖A b‖ ≤ 1) → ∀ J : ℤ, |(J : ℝ)| ≤ (K : ℝ) / 2 →
        ‖periodicKernelSymmetricSum A L K J - periodicWeightMean q A‖ ≤
          C * L / (K : ℝ) := by
  obtain ⟨C, hC, htail⟩ := kernel_absolute_tail_bound
  refine ⟨C, hC, ?_⟩
  intro q hq L hL K hK A hper hA J hJ
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  let f : ℤ → ℂ := fun b => A b * kernel L ((J - b : ℤ) : ℝ)
  let g : ℕ → ℂ := fun n =>
    f ((K + n + 1 : ℕ) : ℤ) + f (-((K + n + 1 : ℕ) : ℤ))
  have hf : Summable f := periodic_kernel_summable hL1 A hA J
  have hpoisson : (∑' b : ℤ, f b) = periodicWeightMean q A :=
    periodic_kernel_tsum hq hL A hper hA J
  have hcenter : (f 0 + ∑ b ∈ Icc 1 K, (f (b : ℤ) + f (-(b : ℤ)))) =
      periodicKernelSymmetricSum A L K J := by
    simp only [f, periodicKernelSymmetricSum, Int.cast_sub, Int.cast_zero,
      sub_zero, Int.cast_natCast, Int.cast_neg, sub_neg_eq_add]
  have hdecomp : periodicKernelSymmetricSum A L K J + ∑' n : ℕ, g n =
      periodicWeightMean q A := by
    have h := tsum_int_symmetric hf K
    rw [hcenter] at h
    exact h.symm.trans hpoisson
  obtain ⟨habs, habound⟩ := htail L hLp K hK (J : ℝ) hJ
  have hfbound (b : ℤ) : ‖f b‖ ≤ ‖kernel L ((J - b : ℤ) : ℝ)‖ := by
    change ‖A b * kernel L ((J - b : ℤ) : ℝ)‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hA b) (norm_nonneg _)).trans_eq (one_mul _)
  have hgpoint (n : ℕ) : ‖g n‖ ≤ kernelTailTerm L (J : ℝ) K n := by
    dsimp only [g]
    calc
      _ ≤ ‖f ((K + n + 1 : ℕ) : ℤ)‖ + ‖f (-((K + n + 1 : ℕ) : ℤ))‖ :=
        norm_add_le _ _
      _ ≤ ‖kernel L ((J - ((K + n + 1 : ℕ) : ℤ) : ℤ) : ℝ)‖ +
          ‖kernel L ((J - (-((K + n + 1 : ℕ) : ℤ)) : ℤ) : ℝ)‖ :=
        add_le_add (hfbound _) (hfbound _)
      _ = _ := by
        simp only [kernelTailTerm, Int.cast_sub, Int.cast_natCast,
          Int.cast_neg, sub_neg_eq_add, Int.cast_add]
  have hgnorm : Summable (fun n : ℕ => ‖g n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hgpoint habs
  have hgnormbound : ‖∑' n : ℕ, g n‖ ≤ C * L / (K : ℝ) := by
    calc
      _ ≤ ∑' n : ℕ, ‖g n‖ := norm_tsum_le_tsum_norm hgnorm
      _ ≤ ∑' n : ℕ, kernelTailTerm L (J : ℝ) K n := hgnorm.tsum_le_tsum hgpoint habs
      _ ≤ _ := habound
  have he : periodicKernelSymmetricSum A L K J - periodicWeightMean q A =
      -(∑' n : ℕ, g n) := by
    rw [← hdecomp]
    abel
  rw [he, norm_neg]
  exact hgnormbound

#print axioms periodicKernelSymmetricSum_truncation_bound

end LambertDigits.Collision
