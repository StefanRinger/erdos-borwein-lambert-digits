import LambertDigits.Collision.KernelRemainder

/-!
# Adapter for the positive natural gaps in the collision sum

All finite sets of natural gaps are permitted, in particular
`Finset.Icc 1 (H X)`. The Poisson center remains an integer.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Collision

theorem sum_natGaps {A : Type*} [AddCommMonoid A] (S : Finset ℕ) (F : ℤ → A) :
    (∑ b ∈ S.image (fun n : ℕ => (n : ℤ)), F b) = ∑ b ∈ S, F (b : ℤ) := by
  rw [sum_image]
  intro a ha b hb hab
  change (a : ℤ) = (b : ℤ) at hab
  exact_mod_cast hab

theorem gridProfile_nat_finset_sum_le {L : ℝ} (hL : 1 ≤ L)
    (S : Finset ℕ) (J : ℤ) :
    (∑ b ∈ S, gridProfile L ((J - (b : ℤ) : ℤ) : ℝ)) ≤ 3 * L := by
  have h := gridProfile_finset_sum_le hL (S.image (fun n : ℕ => (n : ℤ))) J
  rwa [sum_natGaps] at h

theorem kernel_nat_finset_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ S : Finset ℕ, ∀ J : ℤ,
      (∑ b ∈ S, ‖kernel L ((J - (b : ℤ) : ℤ) : ℝ)‖) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := kernel_finset_norm_bound
  refine ⟨C, hC, ?_⟩
  intro L hL S J
  have h := hbound L hL (S.image (fun n : ℕ => (n : ℤ))) J
  rwa [sum_natGaps] at h

theorem kernel_nat_lattice_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ J : ℤ,
      Summable (fun b : ℕ => ‖kernel L ((J - (b : ℤ) : ℤ) : ℝ)‖) ∧
      (∑' b : ℕ, ‖kernel L ((J - (b : ℤ) : ℤ) : ℝ)‖) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := kernel_nat_finset_norm_bound
  refine ⟨C, hC, ?_⟩
  intro L hL J
  exact ⟨summable_of_sum_le (fun b => norm_nonneg _) (fun S => hbound L hL S J),
    Real.tsum_le_of_sum_le (fun b => norm_nonneg _) (fun S => hbound L hL S J)⟩

theorem kernel_nat_finset_remainder_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ w : ℝ, 0 ≤ w → w ≤ L →
      ∀ S : Finset ℕ, ∀ J : ℤ, ∀ δ : ℕ → ℝ,
        (∀ b ∈ S, |δ b| ≤ w) →
        (∑ b ∈ S, ‖kernel L (((J - (b : ℤ) : ℤ) : ℝ) + δ b) -
          kernel L ((J - (b : ℤ) : ℤ) : ℝ)‖) ≤ C * w / L := by
  obtain ⟨C, hC, hbound⟩ := kernel_finset_remainder_bound
  refine ⟨C, hC, ?_⟩
  intro L hL w hw hwL S J δ hδ
  let δZ : ℤ → ℝ := fun b => δ b.toNat
  have hδZ : ∀ b ∈ S.image (fun n : ℕ => (n : ℤ)), |δZ b| ≤ w := by
    intro b hb
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hb
    simpa only [δZ, Int.toNat_natCast] using hδ n hn
  have h := hbound L hL w hw hwL (S.image (fun n : ℕ => (n : ℤ))) J δZ hδZ
  rw [sum_natGaps] at h
  simpa only [δZ, Int.toNat_natCast] using h

#print axioms kernel_nat_finset_norm_bound
#print axioms kernel_nat_finset_remainder_bound

end LambertDigits.Collision
