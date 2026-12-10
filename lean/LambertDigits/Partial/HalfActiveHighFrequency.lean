import LambertDigits.Partial.HalfProgressionBounds
import LambertDigits.Partial.ActiveHighFrequency
import LambertDigits.Partial.CorrelationDecay

/-! The fixed-progression polynomial
half-density estimate supplies the common actual high-frequency input.
The raw correlation error is multiplied by the fixed period Q when
converting to the library's Q/u normalization. It is never treated as
uniform in a period depending on X.
-/

noncomputable section
open Finset Filter LambertDigits.Correlation.Interface LambertDigits.Collision
open scoped BigOperators Classical Topology

namespace LambertDigits.Partial

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the literal half-density
mismatch condition supplies the common high-frequency input. One absolute
constant precedes all data and the fixed mismatch cutoff; the original
active prime set and every fixed periodic source test are retained.
-/
theorem halfUniformHighFrequencyInput
    (hD : DistanceCriterion) (hHalf : HalfPrimeDistance (1 / 2)) :
    ∃ C_AS : ℝ, 0 < C_AS ∧
      ∀ {c t : ℕ}, ∀ d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t,
        d.factors.κ₀ = (1 / 2 : ℝ) →
        ∀ A' : ℝ, 1 ≤ A' →
        (∀ᶠ X : ℝ in atTop,
          C_AS * Real.log (lam X) ≤ halfMismatch d.factors.P₀ A' X) →
        UniformHighFrequencyInput d.activeProxyHighSum := by
  obtain ⟨C_AS, hC, error, hdecay, hsource⟩ :=
    halfPolynomialProgressionCorrelationOfHalfDistance hD hHalf
  refine ⟨C_AS, hC, ?_⟩
  intro c t d hhalf A' hA' hDelta
  obtain ⟨B, hB, hM⟩ := mertensDensityOfActiveMertens
    d.factors.P₀_prime d.factors.active_mertens
  have hMhalf : MertensDensity d.factors.P₀ (1 / 2) B := by
    simpa only [hhalf] using hM
  intro Q hQ f hper hf ε hε
  obtain ⟨X₀, _hX₀, hcorr⟩ := hsource 1 le_rfl A' hA' B hB Q hQ
  have hperC : Function.Periodic (fun n => (f n : ℂ)) Q := by
    intro n
    exact congrArg (fun x : ℝ => (x : ℂ)) (hper n)
  have hfC : ∀ n, ‖(f n : ℂ)‖ ≤ 1 := by
    intro n
    rcases hf n with h | h <;> simp [h]
  have hlim : Tendsto (fun X => (2 * (Q : ℝ)) *
      (lambda X ^ (2 : ℕ) * |error X|)) atTop (𝓝 0) := by
    simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda, mul_zero] using
      (absoluteErrorWeightedTendsto hdecay).const_mul (2 * (Q : ℝ))
  filter_upwards [eventually_ge_atTop X₀, hDelta,
    lambda_tendsto.eventually_gt_atTop 0, eventually_H_le_two_sq,
    hlim.eventually (ge_mem_nhds hε)] with X hX hDeltaX hl hH hsmall
  intro u hu huX
  have hB0 : 0 ≤ (Q : ℝ) * |error X| :=
    mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hHradius : (H X : ℝ) ≤ LambertDigits.Correlation.Construction.halfShiftRadius X := by
    change (H X : ℝ) ≤ (⌈2 * lam X ^ (2 : ℕ)⌉₊ : ℝ)
    exact hH.trans (by simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda] using
      (Nat.le_ceil (2 * lam X ^ (2 : ℕ))))
  have hprogression (θ : ℝ)
      (hθ : distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ)
      (b : ℕ) (hb : 1 ≤ b) (hbH : b ≤ H X) (ξ : ℤ) :
      ‖normalizedCorrelation (d.activeOmegaTest (-θ)) (d.activeOmegaTest θ)
        Q ξ 0 (b : ℤ) u‖ ≤ (Q : ℝ) * |error X| := by
    have hθneg : distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) (-θ) := by
      intro k
      have he : -θ - (k : ℝ) = -(θ - ((-k : ℤ) : ℝ)) := by push_cast; ring
      rw [he, abs_neg]
      exact hθ (-k)
    have hp : PartialPrimeValues d.factors.P₀ 1 X
        (d.activeOmegaTest (-θ)) (-θ) := by
      intro p hp _ _
      rw [d.active_omega_test_prime (-θ) hp]
      by_cases h : p ∈ d.factors.P₀
      · simp only [h, if_pos, LambertDigits.Correlation.Natural.ePhase_eq_ePhase]
      · simp [h, LambertDigits.Correlation.Interface.ePhase]
    have hzero : |((0 : ℤ) : ℝ)| ≤ LambertDigits.Correlation.Construction.halfShiftRadius X := by
      simpa only [Int.cast_zero, abs_zero] using LambertDigits.Correlation.Construction.halfShiftRadius_nonneg X
    have hbgap : |((b : ℤ) : ℝ)| ≤ LambertDigits.Correlation.Construction.halfShiftRadius X := by
      simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
        using (Nat.cast_le.mpr hbH : (b : ℝ) ≤ H X).trans hHradius
    have hneq : (0 : ℤ) ≠ (b : ℤ) := by exact_mod_cast (by omega : (0 : ℕ) ≠ b)
    have hraw := (hcorr X hX d.factors.P₀ hMhalf hDeltaX
      (d.activeOmegaTest (-θ)) (d.activeOmegaTest θ) (-θ)
      (positiveBoundedOfOneBounded (d.active_omega_test_one_bounded_multiplicative (-θ)))
      (positiveBoundedOfOneBounded (d.active_omega_test_one_bounded_multiplicative θ))
      hp (highFrequencyHalfThreshold hl.le hθneg) ξ 0 (b : ℤ) hneq
      hzero hbgap u hu huX).2
    rw [LambertDigits.Correlation.Natural.norm_normalized_correlation_eq_prog_sum _ _ Q ξ 0 (b : ℤ)
      ((Real.sqrt_nonneg X).trans hu)]
    calc
      _ = (Q : ℝ) *
          (‖progressionCorrelationSum (d.activeOmegaTest (-θ)) (d.activeOmegaTest θ)
            0 (b : ℤ) ξ Q ⌊u⌋₊ ⌊2 * u⌋₊‖ / u) := by ring
      _ ≤ (Q : ℝ) * |error X| :=
        mul_le_mul_of_nonneg_left (hraw.trans (le_abs_self _)) (Nat.cast_nonneg _)
  have hperiodic (θ : ℝ)
      (hθ : distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ)
      (b : ℕ) (hb : 1 ≤ b) (hbH : b ≤ H X) :
      ‖normalizedCorrelation (fun n => (f n : ℂ) * d.activeOmegaTest (-θ) n)
        (fun n => (f n : ℂ) * d.activeOmegaTest θ n) 1 0 0 (b : ℤ) u‖ ≤
        (Q : ℝ) * |error X| := by
    apply periodicCorrelationNormLe hQ (fun n => (f n : ℂ))
      (d.activeOmegaTest (-θ)) (d.activeOmegaTest θ) hperC hfC b u
      ((Q : ℝ) * |error X|) hB0
    intro s
    exact hprogression θ hθ b hb hbH s
  have hb := highSumPointwiseLe
    (fun θ n => (f n : ℂ) * d.activeOmegaTest (-θ) n)
    (fun θ n => (f n : ℂ) * d.activeOmegaTest θ n)
    1 0 (Icc 1 (H X / t)) (fun q => t * q) hl hB0 (by
      intro θ hθ q hq
      have hq' := mem_Icc.mp hq
      exact hperiodic θ hθ (t * q) (Nat.mul_pos d.one_le_t hq'.1)
        ((Nat.mul_le_mul_left t hq'.2).trans (Nat.mul_div_le _ _)))
  have hcard : (Icc 1 (H X / t)).card ≤ H X := by
    simpa using Nat.div_le_self (H X) t
  calc
    ‖d.activeProxyHighSum f X u‖ ≤
        ((Icc 1 (H X / t)).card : ℝ) * ((Q : ℝ) * |error X|) := hb
    _ ≤ (H X : ℝ) * ((Q : ℝ) * |error X|) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hB0
    _ ≤ (2 * lambda X ^ (2 : ℕ)) * ((Q : ℝ) * |error X|) :=
      mul_le_mul_of_nonneg_right hH hB0
    _ = (2 * (Q : ℝ)) * (lambda X ^ (2 : ℕ) * |error X|) := by ring
    _ ≤ ε := hsmall

end LambertDigits.Partial

#print axioms LambertDigits.Partial.halfUniformHighFrequencyInput
