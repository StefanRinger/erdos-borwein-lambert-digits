import LambertDigits.Collision.CharacterExpansion
import LambertDigits.Collision.CorrelationIntegrability

/-!
# The actual marked test function and bilinearity

Paper 2448–2453. The following function contains the actual indicator
of the prescribed mark, not a substitute class. The character expansion
is a finite identity for every fixed X and every fixed frequency.
-/

noncomputable section
open Finset MeasureTheory
open scoped BigOperators Classical

namespace LambertDigits.Collision

def tauMarkTest (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (θ : ℝ) (n : ℕ) : ℂ :=
  markClassIndicator R γ n * ePhase (θ * (LambertDigits.Digits.Laws.vTau n : ℝ))

theorem norm_markClassIndicator_le (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (n : ℕ) :
    ‖markClassIndicator R γ n‖ ≤ 1 := by
  simp only [markClassIndicator]
  split_ifs <;> norm_num

theorem tauMarkTest_bound (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (θ : ℝ) (n : ℕ) :
    ‖tauMarkTest R γ θ n‖ ≤ 1 := by
  simpa only [tauMarkTest, norm_mul, norm_ePhase, mul_one] using
    norm_markClassIndicator_le R γ n

theorem continuous_tauMarkTest (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (n : ℕ) :
    Continuous (fun θ => tauMarkTest R γ θ n) :=
  continuous_const.mul (continuous_ePhase.comp (continuous_id.mul continuous_const))

theorem tauMarkTest_expansion (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (θ : ℝ) :
    tauMarkTest R γ θ = fun n => ∑ χ : DirichletCharacter ℂ (2 ^ R),
      characterCoefficient (markResidueUnit γ) χ * tauCharacterTest χ θ n := by
  funext n
  exact markClassIndicator_twisted_expansion R γ θ n

theorem integer_valued_extension_sum {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (g : ι → ℕ → ℂ) (n : ℤ) :
    integerValuedExtension (fun m => ∑ i ∈ s, c i * g i m) n =
      ∑ i ∈ s, c i * integerValuedExtension (g i) n := by
  simp only [integerValuedExtension]
  split_ifs <;> simp

theorem normalized_correlation_sum_left {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (g : ι → ℕ → ℂ) (g₂ : ℕ → ℂ)
    (W : ℕ) (b h₁ h₂ : ℤ) (u : ℝ) :
    normalizedCorrelation (fun n => ∑ i ∈ s, c i * g i n) g₂ W b h₁ h₂ u =
      ∑ i ∈ s, c i * normalizedCorrelation (g i) g₂ W b h₁ h₂ u := by
  classical
  unfold normalizedCorrelation
  simp_rw [integer_valued_extension_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro n hn
  ring

theorem normalized_correlation_sum_right {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (g₁ : ℕ → ℂ) (g : ι → ℕ → ℂ)
    (W : ℕ) (b h₁ h₂ : ℤ) (u : ℝ) :
    normalizedCorrelation g₁ (fun n => ∑ i ∈ s, c i * g i n) W b h₁ h₂ u =
      ∑ i ∈ s, c i * normalizedCorrelation g₁ (g i) W b h₁ h₂ u := by
  classical
  unfold normalizedCorrelation
  simp_rw [integer_valued_extension_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro n hn
  ring

theorem tau_mark_correlation_expansion (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (θ u : ℝ) (b : ℤ) :
    normalizedCorrelation (tauMarkTest R γ (-θ)) (tauMarkTest R γ θ) 1 0 0 b u =
      ∑ χ : DirichletCharacter ℂ (2 ^ R), ∑ ψ : DirichletCharacter ℂ (2 ^ R),
        (characterCoefficient (markResidueUnit γ) χ *
          characterCoefficient (markResidueUnit γ) ψ) *
        normalizedCorrelation (tauCharacterTest χ (-θ)) (tauCharacterTest ψ θ)
          1 0 0 b u := by
  rw [tauMarkTest_expansion, tauMarkTest_expansion]
  rw [normalized_correlation_sum_left]
  simp_rw [normalized_correlation_sum_right, Finset.mul_sum, mul_assoc]

#print axioms tau_mark_correlation_expansion

end LambertDigits.Collision
