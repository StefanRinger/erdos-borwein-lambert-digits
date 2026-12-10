import LambertDigits.Pairs.FixedGap.CharacterProgressions
import LambertDigits.Collision.Truncation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Uniform high-frequency weights and normalized resonance averages -/
noncomputable section
open Filter Finset MeasureTheory
open scoped Classical BigOperators Topology
namespace LambertDigits.Pairs.FixedGap

/-- Paper: lem:sg-progressions (Lemma C.2), the t resonances have exactly the AS distance after translation. -/
theorem resonanceAwayFromIntegers {t : ℕ} (ht : 0 < t) (j : ℕ)
    {u x : ℝ} (hu : 0 < LambertDigits.Correlation.Interface.lam u) (hx : |x| ≤ 1 / 2)
    (hw : LambertDigits.Collision.highWeight u x ≠ 0) :
    LambertDigits.Correlation.Interface.DistanceAtLeast (LambertDigits.Correlation.Interface.lam u ^ (-(1 / 4 : ℝ)))
      ((t : ℝ) * (((j : ℝ) + x) / t)) := by
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : (t : ℝ) * (((j : ℝ) + x) / t) = (j : ℝ) + x := by field_simp
  rw [he]
  have hd := LambertDigits.Collision.high_weight_support hu hx hw
  intro k
  have he' : (j : ℝ) + x - (k : ℝ) = x - ((k - (j : ℤ) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [he']
  simpa only [LambertDigits.Collision.lambda, LambertDigits.Correlation.Interface.lam, neg_div] using hd (k - (j : ℤ))

/-- Paper: lem:sg-progressions (Lemma C.2), the cutoff weight costs no factor. -/
theorem weightedPhaseProgressionBound {c t W : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (b : ℕ) (m s : ℤ)
    (u : ℝ) {M : ℝ} (hM : 0 ≤ M) (hu : 0 < LambertDigits.Correlation.Interface.lam u)
    (hbound : ∀ θ : ℝ, LambertDigits.Correlation.Interface.DistanceAtLeast
      (LambertDigits.Correlation.Interface.lam u ^ (-(1 / 4 : ℝ))) ((t : ℝ) * θ) →
        (W : ℝ) / u * ‖phaseProgressionSum d b m s W u θ‖ ≤ M)
    (j : ℕ) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (W : ℝ) / u * ‖((1 - LambertDigits.Collision.eta (LambertDigits.Collision.L₀ u * x) : ℝ) : ℂ) *
      phaseProgressionSum d b m s W u (((j : ℝ) + x) / t)‖ ≤ M := by
  change (W : ℝ) / u * ‖(LambertDigits.Collision.highWeight u x : ℂ) * _‖ ≤ M
  by_cases hw : LambertDigits.Collision.highWeight u x = 0
  · simpa only [hw, Complex.ofReal_zero, zero_mul, norm_zero, mul_zero] using hM
  have hw0 := LambertDigits.Collision.high_weight_nonneg u x
  have hw1 := LambertDigits.Collision.high_weight_le_one u x
  have hh := hbound (((j : ℝ) + x) / t)
    (resonanceAwayFromIntegers (show 0 < t by have := d.one_le_t; omega) j hu hx hw)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
  calc
    (W : ℝ) / u * (LambertDigits.Collision.highWeight u x *
        ‖phaseProgressionSum d b m s W u (((j : ℝ) + x) / t)‖) =
      LambertDigits.Collision.highWeight u x * ((W : ℝ) / u *
        ‖phaseProgressionSum d b m s W u (((j : ℝ) + x) / t)‖) := by ring
    _ ≤ LambertDigits.Collision.highWeight u x * M := mul_le_mul_of_nonneg_left hh hw0
    _ ≤ M := mul_le_of_le_one_left hM hw1

/-- Paper: lem:sg-progressions (Lemma C.2), a length-one integral and the average over t arcs preserve the bound. -/
theorem normalizedResonanceIntegralBound {t : ℕ} (ht : 0 < t)
    (F : ℕ → ℝ → ℂ) {r M : ℝ} (hr : 0 ≤ r)
    (hbound : ∀ j ∈ range t, ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      r * ‖F j x‖ ≤ M) :
    r * ‖(1 / (t : ℂ)) * ∑ j ∈ range t,
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F j x)‖ ≤ M := by
  have hab : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hI (j : ℕ) (hj : j ∈ range t) :
      r * ‖∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F j x‖ ≤ M := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (C := M)
      (f := fun x => (r : ℂ) * F j x) (by
        intro x hx
        rw [Set.uIoc_of_le hab] at hx
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
        exact hbound j hj x ⟨hx.1.le, hx.2⟩)
    rw [intervalIntegral.integral_const_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at hh
    norm_num at hh
    simpa only [neg_div] using hh
  calc
    r * ‖(1 / (t : ℂ)) * ∑ j ∈ range t,
        (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F j x)‖ =
      (1 / (t : ℝ)) * (r * ‖∑ j ∈ range t,
        (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F j x)‖) := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      ring
    _ ≤ (1 / (t : ℝ)) * (r * ∑ j ∈ range t,
        ‖∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F j x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hr)
        (by positivity)
    _ = (1 / (t : ℝ)) * ∑ j ∈ range t,
        r * ‖∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F j x‖ := by rw [mul_sum]
    _ ≤ (1 / (t : ℝ)) * ∑ _j ∈ range t, M :=
      mul_le_mul_of_nonneg_left (sum_le_sum hI) (by positivity)
    _ = M := by simp [htR]

end LambertDigits.Pairs.FixedGap
#print axioms LambertDigits.Pairs.FixedGap.resonanceAwayFromIntegers
#print axioms LambertDigits.Pairs.FixedGap.weightedPhaseProgressionBound
#print axioms LambertDigits.Pairs.FixedGap.normalizedResonanceIntegralBound
