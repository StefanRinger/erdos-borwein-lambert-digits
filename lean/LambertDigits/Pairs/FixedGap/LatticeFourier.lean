import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourier inversion of a summable integer lattice distribution

This elementary inversion lemma exchanges the genuine absolutely bounded
mass series with the finite-interval integral. The integer zero-frequency
test is proved exactly; no local limit theorem is assumed.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap

/-- Paper: app:proof-single-gap (Appendix C.2), exact orthogonality
of integer frequencies on the Fourier interval. -/
theorem integerCosineIntegral (k : ℤ) :
    (∫ x in Set.Icc (-Real.pi) Real.pi, Real.cos ((k : ℝ) * x)) =
      if k = 0 then 2 * Real.pi else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  by_cases hk : k = 0
  · simp [hk]
    ring
  · rw [if_neg hk]
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    rw [intervalIntegral.integral_comp_mul_left Real.cos hk', integral_cos]
    simp only [Real.sin_int_mul_pi, mul_neg, Real.sin_neg, neg_zero, sub_zero, smul_zero]

/-- Paper: app:proof-single-gap (Appendix C.2), Fourier inversion
for any actual nonnegative summable lattice distribution. -/
theorem latticeCosineInversion {ι : Type*} [Countable ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (k : ι → ℤ) (F : ℝ → ℝ)
    (hF : ∀ x : ℝ, HasSum (fun i => p i * Real.cos ((k i : ℝ) * x)) (F x)) :
    (∫ x in Set.Icc (-Real.pi) Real.pi, F x) =
      (2 * Real.pi) * ∑' i, if k i = 0 then p i else 0 := by
  let T : ι → ℝ → ℝ := fun i x => p i * Real.cos ((k i : ℝ) * x)
  have hmeas (i : ι) : AEStronglyMeasurable (T i)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
    have hc : Continuous (T i) := by dsimp [T]; fun_prop
    exact hc.aestronglyMeasurable
  have hbound (i : ι) : ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ‖T i x‖ ≤ p i := by
    filter_upwards [] with x
    dsimp [T]
    rw [abs_mul, abs_of_nonneg (hp i)]
    exact mul_le_of_le_one_right (hp i) (Real.abs_cos_le_one _)
  have hbint : Integrable (fun _ : ℝ => ∑' i, p i)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
    simp_rw [hs.tsum_eq]
    exact continuous_const.integrableOn_Icc
  have hi := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Icc (-Real.pi) Real.pi))
    (fun i (_ : ℝ) => p i) hmeas hbound
    (Filter.Eventually.of_forall (fun _ => hs.summable)) hbint
    (Filter.Eventually.of_forall hF)
  have hid (i : ι) :
      (∫ x in Set.Icc (-Real.pi) Real.pi, T i x) =
        (2 * Real.pi) * (if k i = 0 then p i else 0) := by
    dsimp [T]
    rw [integral_const_mul, integerCosineIntegral]
    split_ifs <;> ring
  have hs' : Summable (fun i => if k i = 0 then p i else 0) := by
    apply Summable.of_nonneg_of_le _ _ hs.summable
    · intro i
      split_ifs
      · exact hp i
      · exact le_rfl
    · intro i
      split_ifs
      · exact le_rfl
      · exact hp i
  simp_rw [hid] at hi
  exact hi.unique (hs'.hasSum.mul_left (2 * Real.pi))

end LambertDigits.Pairs.FixedGap
