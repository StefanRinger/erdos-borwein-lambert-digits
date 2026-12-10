import LambertDigits.Probability.InitialCollision
import LambertDigits.Probability.InitialRoot
import LambertDigits.Probability.Compensator

/-!
# Compensator error for a measurable initial mixture

The stopping costs are integrated over the original initial space.
Only then is the square root of the averaged quadratic budget used.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical
open MeasureTheory Finset
namespace LambertDigits.Probability
namespace MeasurableReadField
variable {Ω : Type*} [MeasurableSpace Ω] {J k : ℕ}
  (F : MeasurableReadField Ω J k) (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Exactly the same finite error, now with an actual initial integral. -/
def compensatorErrorMean (lam : Ω → Fin J → ℝ) : ℝ :=
  ∫ s, (F.field s).compensatorError (fun _ => lam s) ∂μ

/-- An explicit finite remainder; the upper S₂ bound remains separately substitutable. -/
def remainderAMean (I c : ℕ) (A S2Bound : ℝ) (lam : Ω → Fin J → ℝ) : ℝ :=
  F.p2Mean μ - 2 * F.flambdaMean μ lam + F.qlambdaMean μ lam + S2Bound +
    2 * ((c : ℝ) * F.kMean μ + 2 * Real.sqrt ((c : ℝ) * A * I * F.kMean μ))

theorem compensator_error_measurable (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a)) :
    Measurable (fun s => (F.field s).compensatorError (fun _ => lam s)) := by
  simp only [ReadField.compensatorError, Fintype.sum_unique, F.unit_π, one_mul]
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro a _
  apply F.expectation_measurable
  intro x
  change Measurable (fun s => min 1 |(F.field s).Lambda () x a - lam s a|)
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using
    measurable_const.min (((F.lambda_measurable x a).sub (hlam a)).norm)

theorem compensator_error_fiber_nonneg (lam : Ω → Fin J → ℝ) (s : Ω) :
    0 ≤ (F.field s).compensatorError (fun _ => lam s) := by
  simp only [ReadField.compensatorError, Fintype.sum_unique, F.unit_π, one_mul]
  apply div_nonneg _ (Nat.cast_nonneg J)
  exact Finset.sum_nonneg (fun a _ => expectation_nonneg ((F.field s).P_nonneg ())
    (fun x => le_min zero_le_one (abs_nonneg _)))

theorem compensator_error_fiber_le_one (hJ : 0 < J)
    (lam : Ω → Fin J → ℝ) (s : Ω) :
    (F.field s).compensatorError (fun _ => lam s) ≤ 1 := by
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  simp only [ReadField.compensatorError, Fintype.sum_unique, F.unit_π, one_mul]
  apply (div_le_one hJr).mpr
  calc
    _ ≤ ∑ _a : Fin J, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      calc
        _ ≤ expectation ((F.field s).P ()) (fun _ => (1 : ℝ)) :=
          expectation_mono ((F.field s).P_nonneg ()) (fun x => min_le_left _ _)
        _ = 1 := expectation_constant ((F.field s).law ()) 1
    _ = _ := by simp

theorem compensator_error_integrable (hJ : 0 < J) (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a)) :
    Integrable (fun s => (F.field s).compensatorError (fun _ => lam s)) μ :=
  integrable_of_abs_bound μ (F.compensator_error_measurable lam hlam) 1
    (fun s => by rw [abs_of_nonneg (F.compensator_error_fiber_nonneg lam s)]
                 exact F.compensator_error_fiber_le_one hJ lam s)

theorem compensator_error_mean_nonneg (lam : Ω → Fin J → ℝ) :
    0 ≤ F.compensatorErrorMean μ lam :=
  integral_nonneg (F.compensator_error_fiber_nonneg lam)

/-- The integrated F4 adapter keeps the random stopping costs inside the expectation. -/
theorem compensator_lower_stop_error_mean (hJ : 0 < J) {L R : ℝ}
    (lam : Ω → Fin J → ℝ) (hlam : ∀ a, Measurable (fun s => lam s a))
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L)
    (hR : (∫ s, (F.field s).stopError (L + 2) L (fun _ => lam s) ∂μ) ≤ R) :
    F.compensatorErrorMean μ lam ≤ R / (J : ℝ) + Real.sqrt (R / (J : ℝ)) := by
  let t : Ω → ℝ := fun s => (F.field s).stopError (L + 2) L (fun _ => lam s) / (J : ℝ)
  have ht : Integrable t μ :=
    (F.stop_error_integrable μ (L + 2) L lam hlam hlam0 hlamL (by linarith)).div_const _
  have ht0 (s : Ω) : 0 ≤ t s := div_nonneg
    ((F.field s).stop_error_nonneg (L + 2) L (fun _ => lam s)) (Nat.cast_nonneg J)
  have hs := integrable_sqrt_nonneg μ ht ht0
  have hmean : (∫ s, t s ∂μ) ≤ R / (J : ℝ) := by
    dsimp only [t]
    simp only [div_eq_mul_inv, integral_mul_const]
    exact div_le_div_of_nonneg_right hR (Nat.cast_nonneg J)
  calc
    _ ≤ ∫ s, t s + Real.sqrt (t s) ∂μ :=
      integral_mono (F.compensator_error_integrable μ hJ lam hlam) (ht.add hs)
        (fun s => (F.field s).compensator_lower_stop_error_one (fun _ => lam s) hJ le_rfl)
    _ = (∫ s, t s ∂μ) + ∫ s, Real.sqrt (t s) ∂μ := integral_add ht hs
    _ ≤ (∫ s, t s ∂μ) + Real.sqrt (∫ s, t s ∂μ) :=
      add_le_add le_rfl (integral_sqrt_le_sqrt_integral μ ht ht0)
    _ ≤ _ := add_le_add hmean (Real.sqrt_le_sqrt hmean)

/-- The canonical explicit remainder also applies over a general measurable initial space. -/
theorem compensator_mean_finite {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ) (hJ : 0 < J)
    {L S2Bound : ℝ} (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a))
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L)
    (hS2 : F.s2Mean μ ≤ S2Bound) :
    F.compensatorErrorMean μ lam ≤
      F.remainderAMean μ I c (L + 2) S2Bound lam / (J : ℝ) +
      Real.sqrt (F.remainderAMean μ I c (L + 2) S2Bound lam / (J : ℝ)) := by
  apply F.compensator_lower_stop_error_mean μ hJ lam hlam hlam0 hlamL
  have h := F.proposition38_measurable μ G hK hJ lam hlam hlam0 hlamL
    (by linarith : L + 1 < L + 2)
  unfold remainderAMean
  linarith

#print axioms compensator_lower_stop_error_mean
#print axioms compensator_mean_finite
end MeasurableReadField
end LambertDigits.Probability
