import LambertDigits.Partial.CorrelationDecay

/-! # Uniform partially active correlations at every ordinary scale

Both factors remain arbitrary positive-domain bounded multiplicative functions;
only the first has an active prime prescription. Every threshold precedes the
functions, frequencies, shifts, and inner scale. The source contracts are
closed separately in `LambertDigits.Distribution`.
-/

noncomputable section
open Filter LambertDigits.Correlation.Interface
open scoped Classical Topology
namespace LambertDigits.Partial

/-- Paper: prop:partial-import (Proposition C.1), the common inner-scale
error consumed in thm:res-partial (Theorem 3.19(ii)), including both the prefix
and dyadic interval and the entire rounded short-gap range.
-/
theorem partialInnerCorrelationDecay (hAS : TheoremASPartialUniform)
    (κ : ℝ) (hκ : 0 < κ) (hκone : κ ≤ 1) (hhalf : κ ≠ (1/2 : ℝ)) :
    ∃ error : ℝ → ℝ, (∀ X : ℝ, 0 ≤ error X) ∧
      Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
        ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ κ B →
            InnerCorrelationBound error P₀ A X := by
  obtain ⟨C, hC, hsource⟩ := hAS
  obtain ⟨a, ha, hsource⟩ := hsource κ hκ hκone hhalf
  let error : ℝ → ℝ := fun X => C * Real.exp (-(a * Real.sqrt (lam X)))
  refine ⟨error, (fun X => mul_nonneg hC.le (Real.exp_pos _).le),
    exponentialErrorWeightedTendsto ha C, ?_⟩
  intro A hA B hB
  obtain ⟨Xp, hXp, hp⟩ := hsource A hA B hB
  obtain ⟨Xr, hr⟩ := eventually_atTop.mp (shortGapRadiusEventuallyLeExponential ha)
  refine ⟨max Xp Xr, hXp.trans (le_max_left _ _), ?_⟩
  intro X hXX P₀ hM g₁ g₂ θ hg₁ hg₂ hprime haway r h₁ h₂ hneq hh₁ hh₂ u hu huX
  have hrange := hr X ((le_max_right _ _).trans hXX)
  have hone : (1 : ℝ) ≤ Real.exp (a * Real.sqrt (lam X)) :=
    Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _))
  have hh := hp X ((le_max_left _ _).trans hXX) P₀ hM g₁ g₂ θ hg₁ hg₂
    hprime haway r h₁ h₂ 1 le_rfl (by simpa using hone) hneq
    (hh₁.trans hrange) (hh₂.trans hrange) u hu huX
  simpa only [Nat.cast_one, div_eq_mul_inv, one_mul, mul_one, mul_comm, error] using hh

/-- Paper: prop:partial-import (Proposition C.1), the same uniform little-o
error for the literal `2X` prime-prescription prefix. -/
theorem partialPrefixCorrelationDecay (hAS : PartialPrefixCorrelationSource)
    (κ : ℝ) (hκ : 0 < κ) (hκone : κ ≤ 1) (hhalf : κ ≠ (1/2 : ℝ)) :
    ∃ error : ℝ → ℝ, (∀ X : ℝ, 0 ≤ error X) ∧
      Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
        ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ κ B →
            PrefixCorrelationBound error P₀ A X := by
  obtain ⟨C, hC, hsource⟩ := hAS
  obtain ⟨a, ha, hsource⟩ := hsource κ hκ hκone hhalf
  let error : ℝ → ℝ := fun X => C * Real.exp (-(a * Real.sqrt (lam X)))
  refine ⟨error, (fun X => mul_nonneg hC.le (Real.exp_pos _).le),
    exponentialErrorWeightedTendsto ha C, ?_⟩
  intro A hA B hB
  obtain ⟨Xp, hXp, hp⟩ := hsource A hA B hB
  obtain ⟨Xr, hr⟩ := eventually_atTop.mp (shortGapRadiusEventuallyLeExponential ha)
  refine ⟨max Xp Xr, hXp.trans (le_max_left _ _), ?_⟩
  intro X hXX P₀ hM g₁ g₂ θ hg₁ hg₂ hprime haway r h₁ h₂ hneq hh₁ hh₂
  have hrange := hr X ((le_max_right _ _).trans hXX)
  have hone : (1 : ℝ) ≤ Real.exp (a * Real.sqrt (lam X)) :=
    Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _))
  have hh := hp X ((le_max_left _ _).trans hXX) P₀ hM g₁ g₂ θ hg₁ hg₂
    hprime haway r h₁ h₂ 1 le_rfl (by simpa using hone) hneq
    (hh₁.trans hrange) (hh₂.trans hrange)
  simpa only [Nat.cast_one, div_eq_mul_inv, one_mul, mul_one, mul_comm, error] using hh

/-- Paper: prop:half-import (Proposition E.16(i)), the exact half-density
source yields a nonnegative common `o(lambda^(-2))` error on every inner scale.
The fixed mismatch cutoff `A'` remains independent of the prime cutoff `A`. -/
theorem halfInnerCorrelationDecay (hHalf : HalfPolynomialCorrelationSource) :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∃ error : ℝ → ℝ,
      (∀ X : ℝ, 0 ≤ error X) ∧
      Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∀ A : ℝ, 1 ≤ A → ∀ A' : ℝ, 1 ≤ A' → ∀ B : ℝ, 1 ≤ B →
        ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ (1/2) B →
            C_AS * Real.log (lam X) ≤ halfMismatch P₀ A' X →
            InnerCorrelationBound error P₀ A X := by
  obtain ⟨C, hC, error, hdecay, hsource⟩ := hHalf
  refine ⟨C, hC, (fun X => |error X|), (fun X => abs_nonneg _),
    absoluteErrorWeightedTendsto hdecay, ?_⟩
  intro A hA A' hA' B hB
  obtain ⟨X₀, hX₀, hX⟩ := hsource A hA A' hA' B hB
  refine ⟨X₀, hX₀, ?_⟩
  intro X hXX P₀ hM hdist g₁ g₂ θ hg₁ hg₂ hprime haway r h₁ h₂ hneq hh₁ hh₂ u hu huX
  have hh := hX X hXX P₀ hM hdist g₁ g₂ θ hg₁ hg₂ hprime haway
    r h₁ h₂ hneq hh₁ hh₂ u hu huX
  exact ⟨hh.1.trans (le_abs_self _), hh.2.trans (le_abs_self _)⟩

/-- Paper: prop:half-import (Proposition E.16(i)), the literal prefix
version of the common half-density error, with arbitrary second factor. -/
theorem halfPrefixCorrelationDecay (hHalf : HalfPolynomialPrefixSource) :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∃ error : ℝ → ℝ,
      (∀ X : ℝ, 0 ≤ error X) ∧
      Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∀ A : ℝ, 1 ≤ A → ∀ A' : ℝ, 1 ≤ A' → ∀ B : ℝ, 1 ≤ B →
        ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ (1/2) B →
            C_AS * Real.log (lam X) ≤ halfMismatch P₀ A' X →
            PrefixCorrelationBound error P₀ A X := by
  obtain ⟨C, hC, error, hdecay, hsource⟩ := hHalf
  refine ⟨C, hC, (fun X => |error X|), (fun X => abs_nonneg _),
    absoluteErrorWeightedTendsto hdecay, ?_⟩
  intro A hA A' hA' B hB
  obtain ⟨X₀, hX₀, hX⟩ := hsource A hA A' hA' B hB
  refine ⟨X₀, hX₀, ?_⟩
  intro X hXX P₀ hM hdist g₁ g₂ θ hg₁ hg₂ hprime haway r h₁ h₂ hneq hh₁ hh₂
  exact (hX X hXX P₀ hM hdist g₁ g₂ θ hg₁ hg₂ hprime haway
    r h₁ h₂ hneq hh₁ hh₂).trans (le_abs_self _)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the common weighted limit
implies the literal uniform epsilon-over-lambda-squared bound.
-/
theorem eventuallyErrorLeInverseSquare {error : ℝ → ℝ}
    (hdecay : Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, error X ≤ ε / lam X ^ (2 : ℕ) := by
  filter_upwards [hdecay.eventually (gt_mem_nhds hε),
    lambdaTendsto.eventually_gt_atTop 0] with X hsmall hlam
  apply (le_div_iff₀ (sq_pos_of_pos hlam)).mpr
  nlinarith

end LambertDigits.Partial
