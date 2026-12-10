import LambertDigits.Resonance.Natural.ArtificialCorrelation
import LambertDigits.Binary.EncodingCharacter

/-! # Pointwise correlations of finite classes

The only analytic input is the unchanged `LambertDigits.Correlation.Interface.FullyActiveCorrelationBound`.
-/

noncomputable section

open Filter Finset MeasureTheory LambertDigits.Collision
open LambertDigits.Binary.FiniteEncoding
open scoped BigOperators Classical Topology

namespace LambertDigits.Resonance.Natural

/-- Paper: thm:res-general (Theorem 3.11), finite-class expansion step.
-/
theorem codeMarkCorrelation_pointwise_le
    {sites S₀ : Finset ℕ} {k c R : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a₁ a₂ : (ZMod (c ^ R))ˣ) (θ : ℝ) (W : ℕ) (ξ h₁ h₂ : ℤ)
    (u B : ℝ)
    (hChar : ∀ χ ψ : DirichletCharacter ℂ (c ^ R),
      ‖normalizedCorrelation (artificialCodeTest tags χ 1 (-θ))
        (artificialCodeTest tags ψ 1 θ) W ξ h₁ h₂ u‖ ≤ B) :
    ‖normalizedCorrelation (codeMarkTest tags a₁ (-θ))
      (codeMarkTest tags a₂ θ) W ξ h₁ h₂ u‖ ≤ B := by
  let coeff (p : DirichletCharacter ℂ (c ^ R) × DirichletCharacter ℂ (c ^ R)) :=
    normalizedCharacterCoefficient tags a₁ p.1 *
      normalizedCharacterCoefficient tags a₂ p.2
  let f (p : DirichletCharacter ℂ (c ^ R) × DirichletCharacter ℂ (c ^ R)) :=
    normalizedCorrelation (artificialCodeTest tags p.1 1 (-θ))
      (artificialCodeTest tags p.2 1 θ) W ξ h₁ h₂ u
  have heq : normalizedCorrelation (codeMarkTest tags a₁ (-θ))
      (codeMarkTest tags a₂ θ) W ξ h₁ h₂ u = ∑ p, coeff p * f p := by
    rw [code_mark_correlation_expansion]
    simp only [Fintype.sum_prod_type, coeff, f]
  have hsum : ∑ p, ‖coeff p‖ = 1 := by
    simpa only [Fintype.sum_prod_type, coeff] using
      normalizedCharacterCoefficient_pair_norm_sum tags a₁ a₂
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p, ‖coeff p‖ * B := sum_le_sum fun p _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hChar p.1 p.2) (norm_nonneg _)
    _ = B := by rw [← sum_mul, hsum, one_mul]

/-- Paper: thm:res-general (Theorem 3.11), short source-gap step.
-/
theorem finiteClassCorrelation_shortRange (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ sites : Finset ℕ, ∀ᶠ X : ℝ in atTop,
        ∀ (S₀ : Finset ℕ) (k c R : ℕ) (_hc : NeZero c)
          (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
          (a₁ a₂ : (ZMod (c ^ R))ˣ) (θ : ℝ),
          distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
        ∀ (W : ℕ) (ξ : ℤ), 1 ≤ W →
          (W : ℝ) ≤ Real.exp (a * Real.sqrt (lambda X)) →
        ∀ h : ℕ, 1 ≤ h → h ≤ H X →
        ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
          ‖normalizedCorrelation (codeMarkTest tags a₁ (-θ))
            (codeMarkTest tags a₂ θ) W ξ 0 (h : ℤ) u‖ ≤
            C * Real.exp (-a * Real.sqrt (lambda X)) := by
  obtain ⟨a, C, ha, hC, hcode⟩ := artificialCodeCorrelation_pointwise hAS
  refine ⟨a, C, ha, hC, ?_⟩
  intro sites
  filter_upwards [hcode sites, eventually_H_le_importRange ha] with X hX hH
  intro S₀ k c R hc tags a₁ a₂ θ hθ W ξ hW hWr h hh hhH u hu huX
  letI := hc
  apply codeMarkCorrelation_pointwise_le tags a₁ a₂ θ W ξ 0 (h : ℤ) u
  intro χ ψ
  have hzero : |((0 : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) := by
    simpa using (Real.exp_pos (a * Real.sqrt (lambda X))).le
  have hbound : |((h : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) := by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
      using (Nat.cast_le.mpr hhH : (h : ℝ) ≤ (H X : ℝ)).trans hH
  have hne : (0 : ℤ) ≠ (h : ℤ) := by
    exact_mod_cast (by omega : (0 : ℕ) ≠ h)
  exact hX S₀ k c R tags (Nat.pos_of_ne_zero (NeZero.ne c)) χ ψ 1 θ
    (by simpa using hθ) W ξ 0 (h : ℤ) hW hWr hne hzero hbound u hu huX

#check @LambertDigits.Resonance.Natural.codeMarkCorrelation_pointwise_le
#print axioms LambertDigits.Resonance.Natural.codeMarkCorrelation_pointwise_le

#check @LambertDigits.Resonance.Natural.finiteClassCorrelation_shortRange
#print axioms LambertDigits.Resonance.Natural.finiteClassCorrelation_shortRange

end LambertDigits.Resonance.Natural
