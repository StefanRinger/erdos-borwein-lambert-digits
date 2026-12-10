import LambertDigits.NumberFields.Binary.Law.PhaseRestoration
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

namespace LambertDigits.NumberFields.Binary.Law
variable {c t : ℕ} (d : LambertDigits.NumberFields.Binary.Law.PartiallyActiveData c t)

/-- the literal original
unit-mark indicator multiplied by the original exponent phase.
-/
def originalMarkTest {R : ℕ} (a : (ZMod (c ^ R))ˣ) (θ : ℝ) (n : ℕ) : ℂ :=
  (if (d.unitMark n : ZMod (c ^ R)) = (a : ZMod (c ^ R)) then 1 else 0) *
    LambertDigits.Collision.ePhase (θ * (d.exponent n : ℝ))

/-- the true marked test is
bounded even when an exceptional original mark vanishes.
-/
theorem originalMarkTestBound {R : ℕ} (a : (ZMod (c ^ R))ˣ)
    (θ : ℝ) (n : ℕ) : ‖originalMarkTest d a θ n‖ ≤ 1 := by
  simp only [originalMarkTest]
  split_ifs <;> simp [norm_ePhase]

/-- continuity in the true
frequency without a restriction on the original exponent offset.
-/
theorem originalMarkTestContinuous {R : ℕ} (a : (ZMod (c ^ R))ˣ) (n : ℕ) :
    Continuous (fun θ : ℝ => originalMarkTest d a θ n) :=
  continuous_const.mul (continuous_ePhase.comp (continuous_id.mul continuous_const))

/-- the exact normalized
character coefficient, retaining both E(1) and U(1).
-/
def originalMarkCoefficient {R : ℕ} (a : (ZMod (c ^ R))ˣ)
    (θ : ℝ) (χ : DirichletCharacter ℂ (c ^ R)) : ℂ :=
  characterCoefficient a χ * phaseInitialFactor d χ θ

/-- exact character expansion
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

/-- restoring the initial
factors leaves the total absolute character mass exactly one.
-/
theorem originalMarkCoefficientNormSum {R : ℕ} (a : (ZMod (c ^ R))ˣ) (θ : ℝ) :
    (∑ χ : DirichletCharacter ℂ (c ^ R), ‖originalMarkCoefficient d a θ χ‖) = 1 := by
  letI : NeZero c := ⟨by have := d.two_le_c; omega⟩
  simp only [originalMarkCoefficient, norm_mul, phaseInitialFactorNorm, mul_one]
  exact characterCoefficient_norm_sum a

/-- independent original
unit classes still have total absolute bilinear coefficient mass one.
-/
theorem originalMarkCoefficientPairNormSum {R : ℕ}
    (a₁ a₂ : (ZMod (c ^ R))ˣ) (θ₁ θ₂ : ℝ) :
    (∑ χ : DirichletCharacter ℂ (c ^ R), ∑ ψ : DirichletCharacter ℂ (c ^ R),
      ‖originalMarkCoefficient d a₁ θ₁ χ * originalMarkCoefficient d a₂ θ₂ ψ‖) = 1 := by
  simp only [norm_mul, ← Finset.mul_sum, originalMarkCoefficientNormSum, mul_one]

/-- bilinear expansion of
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

/-- uniform character bounds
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

/-- the literal dyadic AS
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

end LambertDigits.NumberFields.Binary.Law
