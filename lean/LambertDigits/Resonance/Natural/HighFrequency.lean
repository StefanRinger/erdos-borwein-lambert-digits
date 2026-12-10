import LambertDigits.Resonance.Natural.FiniteClassCorrelation
import LambertDigits.Collision.HighFrequency

/-! # Uniform high frequencies at every inner scale

The only analytic input is the unchanged `LambertDigits.Correlation.Interface.FullyActiveCorrelationBound`.
-/

noncomputable section

open Filter Finset MeasureTheory LambertDigits.Collision
open LambertDigits.Binary.FiniteEncoding
open scoped BigOperators Classical Topology

namespace LambertDigits.Resonance.Natural

/-- Paper: prop:res-collision-upper (Proposition 3.4), the finite high-frequency
sum with separate Fourier targets and source gaps. -/
def finiteHighSum (g₁ g₂ : ℝ → ℕ → ℂ) (W : ℕ) (ξ : ℤ)
    (X u : ℝ) (S : Finset ℕ) (gap : ℕ → ℕ) : ℂ :=
  ∑ q ∈ S, ∫ θ, highFactor X q θ *
    normalizedCorrelation (g₁ θ) (g₂ θ) W ξ 0 (gap q : ℤ) u ∂frequencyMass

/-- Paper: prop:res-collision-upper (Proposition 3.4), high-frequency
    estimate at a fixed inner scale, as used in Theorem.
-/
theorem finiteHighSum_pointwise_le
    (g₁ g₂ : ℝ → ℕ → ℂ) (W : ℕ) (ξ : ℤ)
    (S : Finset ℕ) (gap : ℕ → ℕ)
    {X u B : ℝ} (hl : 0 < lambda X) (hB : 0 ≤ B)
    (hCorr : ∀ θ : ℝ,
      distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
      ∀ q ∈ S,
        ‖normalizedCorrelation (g₁ θ) (g₂ θ) W ξ 0 (gap q : ℤ) u‖ ≤ B) :
    ‖finiteHighSum g₁ g₂ W ξ X u S gap‖ ≤ (S.card : ℝ) * B := by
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
  unfold finiteHighSum
  exact (norm_sum_le _ _).trans (by simpa using sum_le_sum hb)

/-- Paper: thm:res-general (Theorem 3.11) and
    cor:res-general-natural-conditional (Corollary 3.12),
    uniform high-frequency step on every inner scale.
-/
theorem finiteClasses_highSum_uniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {sites S₀ : Finset ℕ} {k c R : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a₁ a₂ : (ZMod (c ^ R))ˣ) (W : ℕ) (hW : 0 < W)
    (S : ℝ → Finset ℕ) (gap : ℝ → ℕ → ℕ)
    (hcard : ∀ᶠ X : ℝ in atTop, (S X).card ≤ H X)
    (hgap : ∀ᶠ X : ℝ in atTop,
      ∀ q ∈ S X, 1 ≤ gap X q ∧ gap X q ≤ H X)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ ξ : ℤ, ∀ u : ℝ,
      Real.sqrt X ≤ u → u ≤ X →
      ‖finiteHighSum (fun θ => codeMarkTest tags a₁ (-θ))
        (codeMarkTest tags a₂) W ξ X u (S X) (gap X)‖ ≤ ε := by
  obtain ⟨a, C, ha, hC, hcode⟩ := finiteClassCorrelation_shortRange hAS
  have hrange : Tendsto (fun X => Real.exp (a * Real.sqrt (lambda X))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_const_mul_atTop_of_pos ha).mpr
        (Real.tendsto_sqrt_atTop.comp lambda_tendsto))
  have hlim : Tendsto
      (fun X => (H X : ℝ) * (C * Real.exp (-a * Real.sqrt (lambda X))))
      atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc, mul_left_comm, mul_comm] using
      (H_mul_exp_sqrt_tendsto ha).const_mul C
  filter_upwards [hcode sites, hcard, hgap,
    hrange.eventually_ge_atTop (W : ℝ),
    lambda_tendsto.eventually_gt_atTop 0,
    hlim.eventually (ge_mem_nhds hε)] with X hX hcardX hgapX hWr hl hsmall
  intro ξ u hu huX
  have hB : 0 ≤ C * Real.exp (-a * Real.sqrt (lambda X)) :=
    mul_nonneg hC.le (Real.exp_pos _).le
  have hb := finiteHighSum_pointwise_le
    (fun θ => codeMarkTest tags a₁ (-θ)) (codeMarkTest tags a₂)
    W ξ (S X) (gap X) hl hB (fun θ hθ q hq =>
      hX S₀ k c R inferInstance tags a₁ a₂ θ hθ W ξ hW hWr
        (gap X q) (hgapX q hq).1 (hgapX q hq).2 u hu huX)
  exact hb.trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hcardX) hB).trans hsmall)

#check @LambertDigits.Resonance.Natural.finiteHighSum_pointwise_le
#print axioms LambertDigits.Resonance.Natural.finiteHighSum_pointwise_le

#check @LambertDigits.Resonance.Natural.finiteClasses_highSum_uniform
#print axioms LambertDigits.Resonance.Natural.finiteClasses_highSum_uniform

end LambertDigits.Resonance.Natural
