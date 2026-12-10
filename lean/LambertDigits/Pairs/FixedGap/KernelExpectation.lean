import LambertDigits.Pairs.FixedGap.SkellamExpectations
import LambertDigits.Pairs.FixedGap.KernelMoments
import LambertDigits.Collision.KernelPoisson

/-!
# The genuine low-frequency kernel expectation

The actual Skellam masses are used throughout. The centered estimate
allows complex or signed tests and controls them by an absolute second
moment. Its specialization uses the existing exact kernel lattice sum.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

/-- Paper: app:proof-single-gap (Appendix C.2), the local Skellam
quadratic estimate against an arbitrary absolutely summable normalized test. -/
theorem skellamCenteredTestBound {μ : ℝ} (hμ : 0 < μ)
    (F : ℤ → ℂ) (hF : Summable (fun j => ‖F j‖))
    (hM : Summable (fun j : ℤ => (j : ℝ) ^ 2 * ‖F j‖))
    (hsum : (∑' j : ℤ, F j) = 1) :
    ‖skellamExpectation μ F - (skellamMass μ 0 : ℂ)‖ ≤
      (gaussianEvenMoment (4 / Real.pi ^ 2) 1 / (4 * Real.pi) /
        (μ * Real.sqrt μ)) * ∑' j : ℤ, (j : ℝ) ^ 2 * ‖F j‖ := by
  let A : ℝ := gaussianEvenMoment (4 / Real.pi ^ 2) 1 / (4 * Real.pi) /
    (μ * Real.sqrt μ)
  have hp := skellamExpectationSummable hμ.le F hF
  have hc := (Summable.of_norm hF).mul_left (skellamMass μ 0 : ℂ)
  have hid : skellamExpectation μ F - (skellamMass μ 0 : ℂ) =
      ∑' j : ℤ, ((skellamMass μ j : ℂ) - (skellamMass μ 0 : ℂ)) * F j := by
    simp_rw [sub_mul]
    rw [Summable.tsum_sub hp hc, tsum_mul_left, hsum, mul_one]
    rfl
  rw [hid]
  apply tsum_of_norm_bounded (hM.hasSum.mul_left A)
  intro j
  rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_sub_comm, abs_of_nonneg (skellamDifferenceNonnegative hμ.le j)]
  calc
    (skellamMass μ 0 - skellamMass μ j) * ‖F j‖ ≤
        (((j : ℝ) ^ 2 / (4 * Real.pi)) *
          (gaussianEvenMoment (4 / Real.pi ^ 2) 1 / (μ * Real.sqrt μ))) * ‖F j‖ :=
      mul_le_mul_of_nonneg_right (skellamDifferenceUpperBound hμ j) (norm_nonneg _)
    _ = A * ((j : ℝ) ^ 2 * ‖F j‖) := by dsimp only [A]; ring

/-- Paper: app:proof-single-gap (Appendix C.2), the actual kernel
expectation equals its central mass up to an absolute O(L² μ⁻³ᐟ²) error. -/
theorem skellamKernelMainTerm :
    ∃ C : ℝ, 0 < C ∧ ∀ μ L : ℝ, 0 < μ → 2 ≤ L →
      ‖skellamExpectation μ (fun j => kernel L (j : ℝ)) -
        (skellamMass μ 0 : ℂ)‖ ≤ C * L ^ 2 / (μ * Real.sqrt μ) := by
  obtain ⟨M, hM, hmoment⟩ := kernelQuadraticMomentBound
  let A : ℝ := gaussianEvenMoment (4 / Real.pi ^ 2) 1 / (4 * Real.pi)
  have hA : 0 ≤ A := div_nonneg
    (gaussianEvenMomentNonnegative (4 / Real.pi ^ 2) 1) (by positivity)
  refine ⟨1 + A * M, by positivity, ?_⟩
  intro μ L hμ hL
  have hLp : 0 < L := by linarith
  have hm := hmoment L (by linarith)
  have hsum : (∑' j : ℤ, kernel L (j : ℝ)) = 1 := by
    simpa only [zero_add] using kernel_poisson_one hL 0
  have hb := skellamCenteredTestBound hμ (fun j => kernel L (j : ℝ))
    (kernelIntegerNormSummable hLp) hm.1 hsum
  calc
    ‖skellamExpectation μ (fun j => kernel L (j : ℝ)) -
        (skellamMass μ 0 : ℂ)‖ ≤
        (A / (μ * Real.sqrt μ)) *
          ∑' j : ℤ, (j : ℝ) ^ 2 * ‖kernel L (j : ℝ)‖ := hb
    _ ≤ (A / (μ * Real.sqrt μ)) * (M * L ^ 2) :=
      mul_le_mul_of_nonneg_left hm.2 (by positivity)
    _ = (A * M) * L ^ 2 / (μ * Real.sqrt μ) := by ring
    _ ≤ (1 + A * M) * L ^ 2 / (μ * Real.sqrt μ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L)) (by positivity)

/-- Paper: app:proof-single-gap (Appendix C.2), the same main term
for the original full two-coordinate Poisson expectation. -/
theorem poissonKernelMainTerm :
    ∃ C : ℝ, 0 < C ∧ ∀ μ L : ℝ, 0 < μ → 2 ≤ L →
      ‖poissonDifferenceExpectation μ (fun j => kernel L (j : ℝ)) -
        (skellamMass μ 0 : ℂ)‖ ≤ C * L ^ 2 / (μ * Real.sqrt μ) := by
  obtain ⟨C, hC, hmain⟩ := skellamKernelMainTerm
  obtain ⟨M, hM, hkernel⟩ := kernel_uniform_bound
  refine ⟨C, hC, ?_⟩
  intro μ L hμ hL
  rw [poissonDifferenceExpectation_eq_skellamExpectation hμ.le _
    (fun j => hkernel L (by linarith) j)]
  exact hmain μ L hμ hL

/-- Paper: app:proof-single-gap (Appendix C.2), the lattice envelope
has expectation at most p₀(1+2L) under the genuine difference distribution. -/
theorem skellamGridEnvelope {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L) :
    (∑' j : ℤ, skellamMass μ j * gridProfile L j) ≤
      skellamMass μ 0 * (1 + 2 * L) := by
  exact (skellamEnvelopeBound hμ (fun j : ℤ => gridProfile L j)
    (fun j => gridProfile_nonneg L j) (gridProfile_int_summable hL)).2.trans
      (mul_le_mul_of_nonneg_left (gridProfile_int_tsum_le hL)
        (skellamMassNonnegative hμ 0))

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.skellamCenteredTestBound
#print axioms LambertDigits.Pairs.FixedGap.poissonKernelMainTerm
#print axioms LambertDigits.Pairs.FixedGap.skellamGridEnvelope
