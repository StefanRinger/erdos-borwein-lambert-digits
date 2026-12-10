import LambertDigits.Correlation.Interface.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The fully active AS estimate at a fixed gap

The constants precede the fixed gap and every progression modulus. This
uses the original fully active interface with X = u and A = 1 directly.
The larger period of the low-frequency model is not passed to AS.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Correlation.Interface

/-- Paper: app:proof-single-gap (Appendix C.2), the scale parameter tends to infinity. -/
theorem lambdaTendstoAtTop : Tendsto lam atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

/-- Paper: lem:sg-progressions (Lemma C.2), the polynomial progression
range eventually fits the original exponential range of fully active AS. -/
theorem polynomialModulusEventuallyBounded {a : ℝ} (ha : 0 < a) :
    ∀ᶠ u : ℝ in atTop, lam u ^ (25 : ℕ) ≤ Real.exp (a * Real.sqrt (lam u)) := by
  have hlim : Tendsto
      (fun u => lam u ^ (25 : ℕ) * Real.exp (-a * Real.sqrt (lam u)))
      atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 50 a ha).comp
      (Real.tendsto_sqrt_atTop.comp lambdaTendstoAtTop)
    apply ht.congr'
    filter_upwards [lambdaTendstoAtTop.eventually_ge_atTop 0] with u hu
    simp only [Function.comp_apply, Real.rpow_ofNat]
    change Real.sqrt (lam u) ^ (50 : ℕ) * Real.exp (-a * Real.sqrt (lam u)) =
      lam u ^ (25 : ℕ) * Real.exp (-a * Real.sqrt (lam u))
    rw [show Real.sqrt (lam u) ^ (50 : ℕ) = lam u ^ (25 : ℕ) by
      calc
        Real.sqrt (lam u) ^ (50 : ℕ) =
            (Real.sqrt (lam u) ^ (2 : ℕ)) ^ (25 : ℕ) := by rw [← pow_mul]
        _ = lam u ^ (25 : ℕ) := by rw [Real.sq_sqrt hu]]
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with u hu
  rw [neg_mul, Real.exp_neg] at hu
  have h := (mul_inv_lt_iff₀ (Real.exp_pos (a * Real.sqrt (lam u)))).mp hu
  simpa only [one_mul] using h.le

/-- Paper: lem:sg-progressions (Lemma C.2), every fixed positive gap
eventually lies in the same absolute exponential AS range. -/
theorem fixedGapEventuallyBounded {a : ℝ} (ha : 0 < a) (b : ℕ) :
    ∀ᶠ u : ℝ in atTop, (b : ℝ) ≤ Real.exp (a * Real.sqrt (lam u)) := by
  have h := Real.tendsto_exp_atTop.comp
    ((Real.tendsto_sqrt_atTop.comp lambdaTendstoAtTop).const_mul_atTop ha)
  exact h.eventually_ge_atTop (b : ℝ)

/-- Paper: lem:sg-progressions (Lemma C.2), the high-frequency input.
Absolute a,C work for all fixed b; the eventual threshold may depend on b.
The estimate is uniform in W ≤ λ²⁵, every integer residue s, both bounded
multiplicative factors, and the allowed frequency. -/
theorem fullyActiveProgressionEstimate (hAS : FullyActiveCorrelationBound) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ b : ℕ, 1 ≤ b → ∀ᶠ u : ℝ in atTop,
        ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
          UnitBoundedMultiplicative g₁ → UnitBoundedMultiplicative g₂ →
          FullyActive 1 u g₁ θ →
          DistanceAtLeast (lam u ^ (-(1 / 4 : ℝ))) θ →
          ∀ (W : ℕ) (s : ℤ), 1 ≤ W → (W : ℝ) ≤ lam u ^ (25 : ℕ) →
            (W : ℝ) / u * ‖progressionCorrelationSum g₁ g₂ (b : ℤ) 0 s W ⌊u⌋₊ ⌊2 * u⌋₊‖ ≤
              C * Real.exp (-(a * Real.sqrt (lam u))) := by
  obtain ⟨a, C, ha, hC, hbound⟩ := hAS
  obtain ⟨U, hU⟩ := hbound 1 (by norm_num)
  refine ⟨a, C, ha, hC, ?_⟩
  intro b hb
  filter_upwards [eventually_ge_atTop U, eventually_ge_atTop (1 : ℝ),
    lambdaTendstoAtTop.eventually_ge_atTop 0,
    polynomialModulusEventuallyBounded ha, fixedGapEventuallyBounded ha b]
      with u hu hu1 hlam hmod hgap
  intro g₁ g₂ θ hg₁ hg₂ hprime haway W s hW hWbound
  have hhalf : DistanceAtLeast ((1 / 2 : ℝ) * lam u ^ (-(1 / 4 : ℝ))) θ := by
    intro j
    have hj := haway j
    have hnon := Real.rpow_nonneg hlam (-(1 / 4 : ℝ))
    linarith
  have hne : (b : ℤ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hb' : |((b : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (lam u)) := by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
      using hgap
  have hzero : |((0 : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (lam u)) := by
    simpa only [Int.cast_zero, abs_zero] using (Real.exp_pos (a * Real.sqrt (lam u))).le
  have hsqrt : Real.sqrt u ≤ u := by
    have hsq := Real.sq_sqrt (by linarith : 0 ≤ u)
    have hnon := Real.sqrt_nonneg u
    nlinarith
  exact (hU u hu g₁ g₂ θ hg₁ hg₂ hprime hhalf s (b : ℤ) 0 W hW
    (hWbound.trans hmod) hne hb' hzero u hsqrt le_rfl).2

end LambertDigits.Pairs.FixedGap
