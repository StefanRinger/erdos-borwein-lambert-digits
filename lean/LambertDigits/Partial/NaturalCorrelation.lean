import LambertDigits.Partial.CorrelationInput
import LambertDigits.Resonance.Natural.Assumptions
import LambertDigits.Correlation.Natural.Sums

/-! # The literal natural-prefix correlation input for partial activity -/

noncomputable section
open Filter LambertDigits.Correlation.Interface
open scoped Classical Topology BigOperators
namespace LambertDigits.Partial

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the actual ordinary-prefix
sum is bounded by the common asymmetric correlation error.
-/
theorem naturalPrefixBoundOfPrefixCorrelation
    {error : ℝ → ℝ} {P₀ : Set ℕ} {A X : ℝ}
    (hbound : PrefixCorrelationBound error P₀ A X)
    (g₁ g₂ : ℕ → ℂ) (θ : ℝ)
    (hg₁ : PositiveBoundedMultiplicative g₁)
    (hg₂ : PositiveBoundedMultiplicative g₂)
    (hprime : PrimeValuesOnPrefix P₀ A X g₁ θ)
    (haway : DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) θ)
    (h : ℕ) (hh : 1 ≤ h) (hrange : h ≤ ⌈2 * lam X ^ (2 : ℕ)⌉₊) :
    (1 / X) * ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, g₁ (n + h) * g₂ n‖ ≤ error X := by
  have hne : (h : ℤ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have hhrange : |((h : ℤ) : ℝ)| ≤ shortGapRadius X := by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ h), shortGapRadius]
      using (Nat.cast_le.mpr hrange : (h : ℝ) ≤ (⌈2 * lam X ^ (2 : ℕ)⌉₊ : ℝ))
  have hzero : |((0 : ℤ) : ℝ)| ≤ shortGapRadius X := by
    simpa only [Int.cast_zero, abs_zero, shortGapRadius] using
      (Nat.cast_nonneg (⌈2 * lam X ^ (2 : ℕ)⌉₊) : (0 : ℝ) ≤ _)
  have hb := hbound g₁ g₂ θ hg₁ hg₂ hprime haway 0 (h : ℤ) 0 hne hhrange hzero
  rw [LambertDigits.Correlation.Natural.prog_sum_w1_prefix_eq] at hb
  simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hb

/-- Paper: hyp:log-correlation (Hypothesis H_nat) as consumed by
thm:res-partial (Theorem 3.19(ii)), from a single uniform ordinary-prefix error.
-/
theorem naturalCorrelationInputOfUniformError
    {P₀ : Set ℕ} {A : ℝ} (error : ℝ → ℝ)
    (hdecay : Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0))
    (hbound : ∀ᶠ X : ℝ in atTop, PrefixCorrelationBound error P₀ A X) :
    LambertDigits.Resonance.Natural.CorrelationInputNat P₀ A := by
  intro _hA ε hε
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (hbound.and (eventuallyErrorLeInverseSquare hdecay ε hε))
  refine ⟨max (Real.exp (Real.exp 1)) X₀, le_max_left _ _, ?_⟩
  intro X hXX g₁ g₂ θ hpair haway h hh hrange
  have hs := hX₀ X ((le_max_right _ _).trans hXX)
  exact (naturalPrefixBoundOfPrefixCorrelation hs.1 g₁ g₂ θ hpair.1 hpair.2.1
    (fun p hp hlo hhi => (hpair.2.2 p hp hlo hhi).1) haway h hh hrange).trans hs.2

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the actual H_nat input for
`κ≠1/2`; it follows from the stronger asymmetric AS prefix source.
-/
theorem partialNaturalCorrelationInput (hAS : PartialPrefixCorrelationSource)
    {P₀ : Set ℕ} {κ B : ℝ} (hκ : 0 < κ) (hκone : κ ≤ 1)
    (hhalf : κ ≠ (1/2 : ℝ)) (hB : 1 ≤ B) (hM : MertensDensity P₀ κ B) :
    ∀ A : ℝ, LambertDigits.Resonance.Natural.CorrelationInputNat P₀ A := by
  intro A hA
  obtain ⟨error, _herr, hdecay, hsource⟩ := partialPrefixCorrelationDecay hAS κ hκ hκone hhalf
  obtain ⟨X₀, _hX₀, hX⟩ := hsource A hA B hB
  apply naturalCorrelationInputOfUniformError error hdecay ?_ hA
  filter_upwards [eventually_ge_atTop X₀] with X hXX
  exact hX X hXX P₀ hM

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the natural H_nat input at
half density under the exact eventual Delta condition with one fixed cutoff.
The resulting constant is independent of every prime-prescription cutoff.
-/
theorem halfNaturalCorrelationInput (hHalf : HalfPolynomialPrefixSource) :
    ∃ C_AS : ℝ, 0 < C_AS ∧
      ∀ (P₀ : Set ℕ) (A' B : ℝ), 1 ≤ A' → 1 ≤ B →
        MertensDensity P₀ (1/2) B →
        (∀ᶠ X : ℝ in atTop, C_AS * Real.log (lam X) ≤ halfMismatch P₀ A' X) →
        ∀ A : ℝ, LambertDigits.Resonance.Natural.CorrelationInputNat P₀ A := by
  obtain ⟨C, hC, error, _herr, hdecay, hsource⟩ := halfPrefixCorrelationDecay hHalf
  refine ⟨C, hC, ?_⟩
  intro P₀ A' B hA' hB hM hdist A hA
  obtain ⟨X₀, _hX₀, hX⟩ := hsource A hA A' hA' B hB
  apply naturalCorrelationInputOfUniformError error hdecay ?_ hA
  filter_upwards [eventually_ge_atTop X₀, hdist] with X hXX hd
  exact hX X hXX P₀ hM hd

end LambertDigits.Partial
