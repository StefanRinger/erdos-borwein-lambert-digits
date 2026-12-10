import LambertDigits.NumberFields.Galois.Foundations
import LambertDigits.Sieve.Endpoints

/-! # Lemma for the actually active subset of primes

The uniform sieve lemma already quantifies over an arbitrary finite prime
set. Restriction changes neither the thresholds nor the total error.
-/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.NumberFields.Galois

/-- An arbitrary subset of primes in the same admissible window,
with common thresholds chosen before the active set, modulus, offsets,
and initial class. -/
theorem lemma26_subset :
    ∃ N₀ xi₀ : ℝ, 2 ≤ N₀ ∧ 2 ≤ xi₀ ∧
      ∀ N xi : ℝ, N₀ ≤ N → xi₀ ≤ xi → xi ≤ 2 * Real.log (Real.log N) →
        ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ N ^ (1 / 8 : ℝ) →
          ∀ (T P : Finset ℕ) (P₀ : Set ℕ), (T.card : ℝ) ≤ xi ^ 3 →
            (∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12) →
            (∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
              (p : ℝ) ≤ N ^ ((xi ^ 4)⁻¹) ∧ p.Coprime Q) →
            ∀ s : Fin Q, Nonempty (LambertDigits.Arithmetic.Model.ModelImport.CountCoupling
              N xi Q T (P.filter (fun p => p ∈ P₀)) s) := by
  obtain ⟨N₀, xi₀, hN₀, hxi₀, hM⟩ := LambertDigits.Sieve.model_lemma26_uniform
  refine ⟨N₀, xi₀, hN₀, hxi₀, ?_⟩
  intro N xi hN hxi hlog Q hQ hQN T P P₀ hT hdiam hP s
  exact hM N xi hN hxi hlog Q hQ hQN T (P.filter (fun p => p ∈ P₀))
    hT hdiam (fun p hp => hP p (Finset.mem_filter.mp hp).1) s

/-- The active Poisson mean is no larger than the full window mean. -/
theorem active_mean_le (P : Finset ℕ) (P₀ : Set ℕ) :
    LambertDigits.Arithmetic.Model.ModelImport.mean (P.filter (fun p => p ∈ P₀)) ≤
      LambertDigits.Arithmetic.Model.ModelImport.mean P := by
  unfold LambertDigits.Arithmetic.Model.ModelImport.mean
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun p hp hnot => by positivity)

#print axioms lemma26_subset
#print axioms active_mean_le

end LambertDigits.NumberFields.Galois
