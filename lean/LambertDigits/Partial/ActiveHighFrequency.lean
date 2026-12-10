import LambertDigits.Partial.ActivePeriodicCorrelation
import LambertDigits.Partial.ActiveFourierSplit

/-! # High-frequency bounds for actual active periodic classes

The general pointwise integral estimate is copied from
LambertDigits.Resonance.Natural.HighFrequency.finiteHighSum_pointwise_le. Only the already
present `highSum` definition replaces its definitionally identical helper.
-/

noncomputable section
open Filter Finset MeasureTheory LambertDigits.Collision
open LambertDigits.Binary.ProxyHighFrequency
open scoped BigOperators Classical Topology

namespace LambertDigits.Partial

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the finite high-frequency
integral costs precisely the number of source gaps.
-/
theorem highSumPointwiseLe
    (g₁ g₂ : ℝ → ℕ → ℂ) (W : ℕ) (ξ : ℤ)
    (S : Finset ℕ) (gap : ℕ → ℕ)
    {X u B : ℝ} (hl : 0 < lambda X) (hB : 0 ≤ B)
    (hCorr : ∀ θ : ℝ,
      distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
      ∀ q ∈ S,
        ‖normalizedCorrelation (g₁ θ) (g₂ θ) W ξ 0 (gap q : ℤ) u‖ ≤ B) :
    ‖highSum g₁ g₂ W ξ X u S gap‖ ≤ (S.card : ℝ) * B := by
  have hb (q : ℕ) (hq : q ∈ S) :
      ‖∫ θ, highFactor X q θ *
        normalizedCorrelation (g₁ θ) (g₂ θ) W ξ 0 (gap q : ℤ) u
          ∂frequencyMass‖ ≤ B := by
    have he := norm_integral_le_of_norm_le_const (μ := frequencyMass)
      (f := fun θ => highFactor X q θ *
        normalizedCorrelation (g₁ θ) (g₂ θ) W ξ 0 (gap q : ℤ) u) (C := B)
    rw [frequency_mass_real_univ, mul_one] at he
    apply he
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ := (volume : Measure ℝ))
      (s := Set.Icc (-1 / 2 : ℝ) (1 / 2))] with θ hθ
    rw [norm_mul, norm_high_factor]
    by_cases hz : highWeight X θ = 0
    · simpa only [hz, zero_mul] using hB
    · have hd := high_weight_support hl
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩) hz
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (high_weight_le_one X θ)).trans (hCorr θ hd q hq)
  unfold highSum
  exact (norm_sum_le _ _).trans (by simpa using sum_le_sum hb)

variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), summation of all
O(lambda²) gaps for the actual periodic active class on every inner scale.
-/
theorem activeHighSumUniform
    (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ))
    {Q : ℕ} (hQ : 0 < Q) (f : ℕ → ℝ) (hper : Function.Periodic f Q)
    (hf : ∀ n, f n = 0 ∨ f n = 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
      ‖d.activeProxyHighSum f X u‖ ≤ ε := by
  have hperC : Function.Periodic (fun n => (f n : ℂ)) Q := by
    intro n
    exact congrArg (fun x : ℝ => (x : ℂ)) (hper n)
  have hfC : ∀ n, ‖(f n : ℂ)‖ ≤ 1 := by
    intro n
    rcases hf n with h | h <;> simp [h]
  obtain ⟨a, C, ha, hC, hsource⟩ := activePeriodicCorrelation d hAS hhalf
  have hlim : Tendsto
      (fun X => (H X : ℝ) * (C * Real.exp (-a * Real.sqrt (lambda X))))
      atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc, mul_left_comm, mul_comm] using
      (H_mul_exp_sqrt_tendsto ha).const_mul C
  filter_upwards [hsource Q hQ (fun n => (f n : ℂ)) hperC hfC,
    lambda_tendsto.eventually_gt_atTop 0,
    hlim.eventually (ge_mem_nhds hε)] with X hX hl hsmall
  intro u hu huX
  have hB : 0 ≤ C * Real.exp (-a * Real.sqrt (lambda X)) :=
    mul_nonneg hC.le (Real.exp_pos _).le
  have hb := highSumPointwiseLe
    (fun θ n => (f n : ℂ) * d.activeOmegaTest (-θ) n)
    (fun θ n => (f n : ℂ) * d.activeOmegaTest θ n)
    1 0 (Icc 1 (H X / t)) (fun q => t * q) hl hB (by
      intro θ hθ q hq
      have hq' := mem_Icc.mp hq
      exact hX θ hθ (t * q) (Nat.mul_pos d.one_le_t hq'.1)
        ((Nat.mul_le_mul_left t hq'.2).trans (Nat.mul_div_le _ _)) u hu huX)
  have hcard : (Icc 1 (H X / t)).card ≤ H X := by
    simpa using Nat.div_le_self (H X) t
  exact hb.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hB).trans hsmall)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the nonhalf AS theorem
discharges the common actual high-frequency interface.
-/
theorem partialUniformHighFrequencyInput
    (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ)) :
    UniformHighFrequencyInput d.activeProxyHighSum := by
  intro Q hQ f hper hf ε hε
  exact activeHighSumUniform d hAS hhalf hQ f hper hf ε hε

end LambertDigits.Partial
