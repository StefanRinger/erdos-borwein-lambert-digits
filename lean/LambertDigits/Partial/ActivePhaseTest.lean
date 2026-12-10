import LambertDigits.Partial.PhaseCorrelations
import LambertDigits.NumberFields.Galois.LowFrequencyActiveArith
import LambertDigits.Correlation.Natural.Definitions
import LambertDigits.Collision.TestFunctions
import LambertDigits.Collision.FrequencyRates

/-! General active high-frequency tests.
No logarithmic conclusion is asserted here. -/

noncomputable section
open Filter
open scoped Topology Classical

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Collision

variable {c t : ℕ} (d : PartiallyActiveData c t)

def activeOmegaTest (θ : ℝ) (n : ℕ) : ℂ :=
  ePhase (θ * (d.activeOmega n : ℝ))

@[simp] theorem active_omega_test_norm (θ : ℝ) (n : ℕ) :
    ‖d.activeOmegaTest θ n‖ = 1 := norm_ePhase _

theorem active_omega_test_one_bounded_multiplicative (θ : ℝ) :
    OneBoundedMultiplicative (d.activeOmegaTest θ) :=
  additive_exponential_oneBoundedMultiplicative d.activeOmega d.activeOmega_one
    (fun _ _ h => d.activeOmega_add_coprime h) θ

theorem active_omega_test_prime (θ : ℝ) {p : ℕ} (hp : p.Prime) :
    d.activeOmegaTest θ p =
      if p ∈ d.factors.P₀ then ePhase θ else 1 := by
  rw [activeOmegaTest, d.activeOmega_prime hp]
  split_ifs <;> simp

theorem continuous_active_omega_test (n : ℕ) :
    Continuous (fun θ : ℝ => d.activeOmegaTest θ n) :=
  continuous_ePhase.comp (continuous_id.mul continuous_const)

end LambertDigits.NumberFields.Galois.PartiallyActiveData

namespace LambertDigits.Partial
open LambertDigits.Collision

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the high-frequency exclusion
implies the literal half-threshold used in Theorem AS.
-/
theorem highFrequencyHalfThreshold {X θ : ℝ} (hl : 0 ≤ lambda X)
    (hθ : distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ) :
    LambertDigits.Correlation.Interface.DistanceAtLeast ((1 / 2 : ℝ) *
      LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ := by
  intro k
  have hnonneg : 0 ≤ (lambda X) ^ (-1 / 4 : ℝ) := Real.rpow_nonneg hl _
  have hk := hθ k
  change (1 / 2 : ℝ) * (lambda X) ^ (-(1 / 4 : ℝ)) ≤ |θ - (k : ℝ)|
  rw [← neg_div]
  linarith

variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), actual active-prime
correlations on each fixed progression, uniformly in its residue,
frequency, arbitrary second multiplicative factor, short gap and inner scale.
-/
theorem activeProgressionCorrelation
    (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ)) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ W : ℕ, 1 ≤ W → ∀ᶠ X : ℝ in atTop,
        ∀ (θ : ℝ) (g : ℕ → ℂ),
          LambertDigits.Correlation.Interface.PositiveBoundedMultiplicative g →
          distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
          ∀ b : ℤ, b ≠ 0 → |(b : ℝ)| ≤ H X →
          ∀ ξ : ℤ, ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
            ‖normalizedCorrelation (d.activeOmegaTest θ) g W ξ 0 b u‖ ≤
              C * Real.exp (-a * Real.sqrt (lambda X)) := by
  obtain ⟨B, hB, hM⟩ := mertensDensityOfActiveMertens
    d.factors.P₀_prime d.factors.active_mertens
  obtain ⟨C, hC, hsource⟩ := hAS
  obtain ⟨a, ha, hsource⟩ := hsource d.factors.κ₀ d.factors.κ₀_pos
    (LambertDigits.Correlation.Construction.mertensDensity_le_one hM) hhalf
  obtain ⟨X₀, _hX₀, hsource⟩ := hsource 1 le_rfl B hB
  refine ⟨a, C, ha, hC, ?_⟩
  intro W hW
  have hrange : Tendsto (fun X => Real.exp (a * Real.sqrt (lambda X))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_const_mul_atTop_of_pos ha).mpr
        (Real.tendsto_sqrt_atTop.comp lambda_tendsto))
  filter_upwards [eventually_ge_atTop X₀, eventually_H_le_importRange ha,
    hrange.eventually_ge_atTop (W : ℝ), lambda_tendsto.eventually_ge_atTop 0]
    with X hX hH hWr hl
  intro θ g hg hθ b hb hbH ξ u hu huX
  have hp : LambertDigits.Correlation.Interface.PartialPrimeValues d.factors.P₀ 1 X
      (d.activeOmegaTest θ) θ := by
    intro p hp _ _
    rw [d.active_omega_test_prime θ hp]
    by_cases h : p ∈ d.factors.P₀
    · simp only [h, if_pos, LambertDigits.Correlation.Natural.ePhase_eq_ePhase]
    · simp [h, LambertDigits.Correlation.Interface.ePhase]
  have hzero : |((0 : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (LambertDigits.Correlation.Interface.lam X)) := by
    simpa using (Real.exp_pos (a * Real.sqrt (LambertDigits.Correlation.Interface.lam X))).le
  have hbound := (hsource X hX d.factors.P₀ hM
    (d.activeOmegaTest θ) g θ
    (positiveBoundedOfOneBounded (d.active_omega_test_one_bounded_multiplicative θ))
    hg hp (highFrequencyHalfThreshold hl hθ) ξ 0 b W hW
    (by simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda] using hWr) (Ne.symm hb) hzero
    (by simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda] using hbH.trans hH) u hu huX).2
  rw [LambertDigits.Correlation.Natural.norm_normalized_correlation_eq_prog_sum _ _ W ξ 0 b
    ((Real.sqrt_nonneg X).trans hu)]
  simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda, neg_mul] using hbound

end LambertDigits.Partial
