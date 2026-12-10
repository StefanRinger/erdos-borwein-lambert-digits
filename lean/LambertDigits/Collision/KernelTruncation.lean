import LambertDigits.Collision.KernelTail
import LambertDigits.Collision.KernelRemainder
import LambertDigits.Collision.KernelLattice
import LambertDigits.Collision.SymmetricSeries
import LambertDigits.Collision.PoissonSymmetry

/-!
# From the exact Poisson sum to the finite symmetric kernel sum

The following contract is entirely
pointwise. The subsequent Poisson average needs only the second moment
for the event `|J|>K/2` and symmetry of the product.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Collision

theorem kernelSymmetricSum_truncation_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 ≤ L → ∀ K : ℕ, 1 ≤ K → ∀ J : ℤ,
      |(J : ℝ)| ≤ (K : ℝ) / 2 →
        ‖kernelSymmetricSum L K J - 1‖ ≤ C * L / (K : ℝ) := by
  obtain ⟨C, hC, htail⟩ := kernel_absolute_tail_bound
  obtain ⟨C₀, hC₀, hfull⟩ := kernel_lattice_norm_bound
  refine ⟨C, hC, ?_⟩
  intro L hL K hK J hJ
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  let f : ℤ → ℂ := fun b => kernel L ((J - b : ℤ) : ℝ)
  let g : ℕ → ℂ := fun n =>
    f ((K + n + 1 : ℕ) : ℤ) + f (-((K + n + 1 : ℕ) : ℤ))
  have hf : Summable f := (hfull L hL1 J).1.of_norm
  have hpoisson : (∑' b : ℤ, f b) = 1 := by
    have h := kernel_poisson_step_sub (q := 1) (by norm_num)
      (by simpa only [mul_one] using hL) (J : ℝ)
    simpa only [f, Int.cast_sub, one_mul, Complex.ofReal_one, inv_one] using h
  have hcenter : (f 0 + ∑ b ∈ Icc 1 K, (f (b : ℤ) + f (-(b : ℤ)))) =
      kernelSymmetricSum L K J := by
    simp only [f, kernelSymmetricSum, Int.cast_sub, Int.cast_zero, sub_zero,
      Int.cast_natCast, Int.cast_neg, sub_neg_eq_add]
  have hdecomp : kernelSymmetricSum L K J + ∑' n : ℕ, g n = 1 := by
    have h := tsum_int_symmetric hf K
    rw [hcenter] at h
    exact h.symm.trans hpoisson
  obtain ⟨habs, habound⟩ := htail L hLp K hK (J : ℝ) hJ
  have hgpoint (n : ℕ) : ‖g n‖ ≤ kernelTailTerm L (J : ℝ) K n := by
    dsimp only [g]
    calc
      _ ≤ ‖f ((K + n + 1 : ℕ) : ℤ)‖ + ‖f (-((K + n + 1 : ℕ) : ℤ))‖ := norm_add_le _ _
      _ = _ := by
        simp only [f, kernelTailTerm, Int.cast_sub, Int.cast_natCast,
          Int.cast_neg, sub_neg_eq_add]
  have hgnorm : Summable (fun n : ℕ => ‖g n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hgpoint habs
  have hgnormbound : ‖∑' n : ℕ, g n‖ ≤ C * L / (K : ℝ) := by
    calc
      _ ≤ ∑' n : ℕ, ‖g n‖ := norm_tsum_le_tsum_norm hgnorm
      _ ≤ ∑' n : ℕ, kernelTailTerm L (J : ℝ) K n := hgnorm.tsum_le_tsum hgpoint habs
      _ ≤ _ := habound
  have he : kernelSymmetricSum L K J - 1 = -(∑' n : ℕ, g n) := by
    calc
      _ = kernelSymmetricSum L K J - (kernelSymmetricSum L K J + ∑' n : ℕ, g n) := by
        rw [hdecomp]
      _ = _ := by abel
  rw [he, norm_neg]
  exact hgnormbound

#print axioms kernelSymmetricSum_truncation_bound

end LambertDigits.Collision
