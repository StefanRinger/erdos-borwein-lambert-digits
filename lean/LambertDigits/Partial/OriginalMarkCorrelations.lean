import LambertDigits.Partial.PhaseCorrelations
import LambertDigits.Collision.MarkTest
import LambertDigits.Correlation.Natural.Definitions

/-!
# Correlations for the original partially active marks

Every indicator below uses the original integer `unitMark`, and the phase
uses the original exponent. Character coefficients restore both initial
factors. The two prescribed unit classes and the two frequencies are
independent. The finite expansion has total absolute coefficient mass one.
-/

noncomputable section
open Finset Filter LambertDigits.Correlation.Interface LambertDigits.Collision
open scoped BigOperators Classical Topology

namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the literal original
unit-mark indicator multiplied by the original exponent phase.
-/
def originalMarkTest {R : ℕ} (a : (ZMod (c ^ R))ˣ) (θ : ℝ) (n : ℕ) : ℂ :=
  (if (d.unitMark n : ZMod (c ^ R)) = (a : ZMod (c ^ R)) then 1 else 0) *
    LambertDigits.Collision.ePhase (θ * (d.exponent n : ℝ))

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the true marked test is
bounded even when an exceptional original mark vanishes.
-/
theorem originalMarkTestBound {R : ℕ} (a : (ZMod (c ^ R))ˣ)
    (θ : ℝ) (n : ℕ) : ‖originalMarkTest d a θ n‖ ≤ 1 := by
  simp only [originalMarkTest]
  split_ifs <;> simp [norm_ePhase]

/-- Paper: thm:res-partial (Theorem 3.19(ii)), continuity in the true
frequency without a restriction on the original exponent offset.
-/
theorem originalMarkTestContinuous {R : ℕ} (a : (ZMod (c ^ R))ˣ) (n : ℕ) :
    Continuous (fun θ : ℝ => originalMarkTest d a θ n) :=
  continuous_const.mul (continuous_ePhase.comp (continuous_id.mul continuous_const))

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the exact normalized
character coefficient, retaining both E(1) and U(1).
-/
def originalMarkCoefficient {R : ℕ} (a : (ZMod (c ^ R))ˣ)
    (θ : ℝ) (χ : DirichletCharacter ℂ (c ^ R)) : ℂ :=
  characterCoefficient a χ * phaseInitialFactor d χ θ

/-- Paper: thm:res-partial (Theorem 3.19(ii)), exact character expansion
of the genuine original mark and exponent.
-/
theorem originalMarkExpansion {R : ℕ} (a : (ZMod (c ^ R))ˣ) (θ : ℝ) :
    originalMarkTest d a θ = fun n => ∑ χ : DirichletCharacter ℂ (c ^ R),
      originalMarkCoefficient d a θ χ * d.phasesTest χ θ n := by
  letI : NeZero c := ⟨by have := d.two_le_c; omega⟩
  funext n
  unfold originalMarkTest
  rw [character_expansion a (d.unitMark n : ZMod (c ^ R)), Finset.sum_mul]
  apply sum_congr rfl
  intro χ _
  calc
    _ = characterCoefficient a χ * rawPhaseTest d χ θ n := by
      simp only [rawPhaseTest, mul_assoc]
    _ = _ := by
      rw [rawPhaseTestEq]
      simp only [originalMarkCoefficient, mul_assoc]

/-- Paper: thm:res-partial (Theorem 3.19(ii)), restoring the initial
factors leaves the total absolute character mass exactly one.
-/
theorem originalMarkCoefficientNormSum {R : ℕ} (a : (ZMod (c ^ R))ˣ) (θ : ℝ) :
    (∑ χ : DirichletCharacter ℂ (c ^ R), ‖originalMarkCoefficient d a θ χ‖) = 1 := by
  letI : NeZero c := ⟨by have := d.two_le_c; omega⟩
  simp only [originalMarkCoefficient, norm_mul, phaseInitialFactorNorm, mul_one]
  exact characterCoefficient_norm_sum a

/-- Paper: thm:res-partial (Theorem 3.19(ii)), independent original
unit classes still have total absolute bilinear coefficient mass one.
-/
theorem originalMarkCoefficientPairNormSum {R : ℕ}
    (a₁ a₂ : (ZMod (c ^ R))ˣ) (θ₁ θ₂ : ℝ) :
    (∑ χ : DirichletCharacter ℂ (c ^ R), ∑ ψ : DirichletCharacter ℂ (c ^ R),
      ‖originalMarkCoefficient d a₁ θ₁ χ * originalMarkCoefficient d a₂ θ₂ ψ‖) = 1 := by
  simp only [norm_mul, ← Finset.mul_sum, originalMarkCoefficientNormSum, mul_one]

/-- Paper: thm:res-partial (Theorem 3.19(ii)), bilinear expansion of
the literal normalized correlation for two independently prescribed classes.
-/
theorem originalMarkCorrelationExpansion {R : ℕ}
    (a₁ a₂ : (ZMod (c ^ R))ˣ) (θ₁ θ₂ : ℝ) (W : ℕ)
    (ξ h₁ h₂ : ℤ) (u : ℝ) :
    normalizedCorrelation (originalMarkTest d a₁ θ₁) (originalMarkTest d a₂ θ₂)
      W ξ h₁ h₂ u =
      ∑ χ : DirichletCharacter ℂ (c ^ R), ∑ ψ : DirichletCharacter ℂ (c ^ R),
        (originalMarkCoefficient d a₁ θ₁ χ * originalMarkCoefficient d a₂ θ₂ ψ) *
        normalizedCorrelation (d.phasesTest χ θ₁) (d.phasesTest ψ θ₂) W ξ h₁ h₂ u := by
  rw [originalMarkExpansion, originalMarkExpansion, normalized_correlation_sum_left]
  simp_rw [normalized_correlation_sum_right, Finset.mul_sum, mul_assoc]

/-- Paper: thm:res-partial (Theorem 3.19(ii)), uniform character bounds
pass to the true original classes with no factor depending on the modulus.
-/
theorem originalMarkCorrelationPointwiseLe {R : ℕ}
    (a₁ a₂ : (ZMod (c ^ R))ˣ) (θ₁ θ₂ : ℝ) (W : ℕ)
    (ξ h₁ h₂ : ℤ) (u B : ℝ)
    (hChar : ∀ χ ψ : DirichletCharacter ℂ (c ^ R),
      ‖normalizedCorrelation (d.phasesTest χ θ₁) (d.phasesTest ψ θ₂) W ξ h₁ h₂ u‖ ≤ B) :
    ‖normalizedCorrelation (originalMarkTest d a₁ θ₁) (originalMarkTest d a₂ θ₂)
      W ξ h₁ h₂ u‖ ≤ B := by
  let coeff (p : DirichletCharacter ℂ (c ^ R) × DirichletCharacter ℂ (c ^ R)) :=
    originalMarkCoefficient d a₁ θ₁ p.1 * originalMarkCoefficient d a₂ θ₂ p.2
  let f (p : DirichletCharacter ℂ (c ^ R) × DirichletCharacter ℂ (c ^ R)) :=
    normalizedCorrelation (d.phasesTest p.1 θ₁) (d.phasesTest p.2 θ₂) W ξ h₁ h₂ u
  have heq : normalizedCorrelation (originalMarkTest d a₁ θ₁) (originalMarkTest d a₂ θ₂)
      W ξ h₁ h₂ u = ∑ p, coeff p * f p := by
    rw [originalMarkCorrelationExpansion]
    simp only [Fintype.sum_prod_type, coeff, f]
  have hsum : ∑ p, ‖coeff p‖ = 1 := by
    simpa only [Fintype.sum_prod_type, coeff] using
      originalMarkCoefficientPairNormSum d a₁ a₂ θ₁ θ₂
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p, ‖coeff p‖ * B := sum_le_sum fun p _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hChar p.1 p.2) (norm_nonneg _)
    _ = B := by rw [← sum_mul, hsum, one_mul]

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the literal dyadic AS
normalization passes to the original two classes without changing its error.
-/
theorem originalMarkCorrelationOfDyadicPhaseBound {R : ℕ}
    (a₁ a₂ : (ZMod (c ^ R))ˣ) (θ₁ θ₂ : ℝ) (ξ h₁ h₂ : ℤ)
    (u B : ℝ) (hu : 0 ≤ u)
    (hChar : ∀ χ ψ : DirichletCharacter ℂ (c ^ R),
      ‖progressionCorrelationSum (d.phasesTest χ θ₁) (d.phasesTest ψ θ₂)
        h₁ h₂ ξ 1 ⌊u⌋₊ ⌊2 * u⌋₊‖ / u ≤ B) :
    ‖normalizedCorrelation (originalMarkTest d a₁ θ₁) (originalMarkTest d a₂ θ₂)
      1 ξ h₁ h₂ u‖ ≤ B := by
  apply originalMarkCorrelationPointwiseLe d a₁ a₂ θ₁ θ₂ 1 ξ h₁ h₂ u B
  intro χ ψ
  rw [LambertDigits.Correlation.Natural.norm_normalized_correlation_eq_prog_sum _ _ 1 ξ h₁ h₂ hu]
  simpa only [Nat.cast_one, div_eq_mul_inv, one_mul, mul_one, mul_comm] using hChar χ ψ

/-- Paper: thm:res-partial (Theorem 3.19(ii)), one uniform
`o(lambda^(-2))` error for two arbitrary true unit-mark classes at nonhalf
density. The modulus, both classes and both frequencies follow the threshold.
-/
theorem partialOriginalMarkCorrelationDecay (hAS : TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ)) :
    ∃ error : ℝ → ℝ, (∀ X : ℝ, 0 ≤ error X) ∧
      Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
        ∀ X : ℝ, X₀ ≤ X → ∀ R : ℕ, ∀ a₁ a₂ : (ZMod (c ^ R))ˣ,
          ∀ θ₁ θ₂ : ℝ,
          DistanceAtLeast ((1 / 2 : ℝ) * lam X ^ (-(1 / 4 : ℝ))) (θ₁ * t) →
          ∀ (ξ h₁ h₂ : ℤ), h₁ ≠ h₂ →
            |(h₁ : ℝ)| ≤ shortGapRadius X → |(h₂ : ℝ)| ≤ shortGapRadius X →
            ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
              ‖normalizedCorrelation (originalMarkTest d a₁ θ₁)
                (originalMarkTest d a₂ θ₂) 1 ξ h₁ h₂ u‖ ≤ error X := by
  obtain ⟨error, herror, hdecay, X₀, hX₀, hphase⟩ :=
    partialPhaseCorrelationDecay d hAS hhalf
  refine ⟨error, herror, hdecay, X₀, hX₀, ?_⟩
  intro X hXX R a₁ a₂ θ₁ θ₂ haway ξ h₁ h₂ hneq hh₁ hh₂ u hu huX
  apply originalMarkCorrelationOfDyadicPhaseBound d a₁ a₂ θ₁ θ₂ ξ h₁ h₂
    u (error X) ((Real.sqrt_nonneg X).trans hu)
  intro χ ψ
  exact (hphase X hXX R χ θ₁ (d.phasesTest ψ θ₂)
    (phasePositiveBounded d ψ θ₂) haway ξ h₁ h₂ hneq hh₁ hh₂ u hu huX).2

/-- Paper: prop:half-import (Proposition E.16(i)) and thm:res-partial
(Theorem 3.19(ii)), the same genuine marked correlation at half density,
with one absolute mismatch constant before all original data and moduli.
-/
theorem halfOriginalMarkCorrelationDecay (hHalf : HalfPolynomialCorrelationSource) :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∃ error : ℝ → ℝ,
      (∀ X : ℝ, 0 ≤ error X) ∧
      Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∀ {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t),
        d.factors.κ₀ = (1 / 2 : ℝ) → ∀ A' : ℝ, 1 ≤ A' →
        ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
            C_AS * Real.log (lam X) ≤ halfMismatch d.factors.P₀ A' X →
            ∀ R : ℕ, ∀ a₁ a₂ : (ZMod (c ^ R))ˣ, ∀ θ₁ θ₂ : ℝ,
              DistanceAtLeast ((1 / 2 : ℝ) * lam X ^ (-(1 / 4 : ℝ))) (θ₁ * t) →
              ∀ (ξ h₁ h₂ : ℤ), h₁ ≠ h₂ →
                |(h₁ : ℝ)| ≤ shortGapRadius X → |(h₂ : ℝ)| ≤ shortGapRadius X →
                ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
                  ‖normalizedCorrelation (originalMarkTest d a₁ θ₁)
                    (originalMarkTest d a₂ θ₂) 1 ξ h₁ h₂ u‖ ≤ error X := by
  obtain ⟨C_AS, hC, error, herror, hdecay, hphase⟩ := halfPhaseCorrelationDecay hHalf
  refine ⟨C_AS, hC, error, herror, hdecay, ?_⟩
  intro c t d hhalf A' hA'
  obtain ⟨X₀, hX₀, hX⟩ := hphase d hhalf A' hA'
  refine ⟨X₀, hX₀, ?_⟩
  intro X hXX hdist R a₁ a₂ θ₁ θ₂ haway ξ h₁ h₂ hneq hh₁ hh₂ u hu huX
  apply originalMarkCorrelationOfDyadicPhaseBound d a₁ a₂ θ₁ θ₂ ξ h₁ h₂
    u (error X) ((Real.sqrt_nonneg X).trans hu)
  intro χ ψ
  exact (hX X hXX hdist R χ θ₁ (d.phasesTest ψ θ₂)
    (phasePositiveBounded d ψ θ₂) haway ξ h₁ h₂ hneq hh₁ hh₂ u hu huX).2

end LambertDigits.Partial
