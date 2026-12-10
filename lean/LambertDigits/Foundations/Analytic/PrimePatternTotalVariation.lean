import LambertDigits.Sieve.PrimeClasses
import LambertDigits.Sieve.SmallAtomsProof

/-! # The literal total-variation bound for the full prime-pattern field -/

noncomputable section
open Finset Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve
open scoped BigOperators Classical

namespace LambertDigits.Foundations.Analytic

/-- Paper: poly:countTV, the full prime-pattern law before any
Poisson replacement, with exactly the two stated error terms.
-/
theorem primePatternTotalVariationBound (N xi : ℝ) (Q : ℕ) (T P : Finset ℕ)
    (s : Fin Q) (hS : (probe N Q s).Nonempty) (hQ : 0 < Q)
    (hN : exp 6 ≤ N) (hQN : (Q : ℝ) ≤ N ^ (1 / 8 : ℝ))
    (hxi : max 65 (RelativeSieve.sieveThreshold + 1) ≤ xi)
    (hT : (T.card : ℝ) ≤ xi ^ 3)
    (hwindow : modelPrimeWeightThreshold ≤ modelWindowEnd N xi)
    (hdiam : ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12)
    (hP : ∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
      (p : ℝ) ≤ N ^ ((xi ^ 4)⁻¹) ∧ p.Coprime Q) :
    (arithmeticPrimePatternsLaw N Q T P s hS).totalvariation
      (referencePrimePatternsLaw T P (fun p => (hP p.val p.property).1.pos)) ≤
        2 * exp (-(xi ^ 3)) +
          3 * N ^ (-1 / 8 : ℝ) * (2 * log N) ^ (2 * xi ^ 3 + 1 : ℝ) := by
  have hN4 : 4 ≤ N := by linarith [Real.add_one_le_exp (6 : ℝ)]
  have hNpos : 0 < N := by linarith
  have hxi65 : 65 ≤ xi := (le_max_left _ _).trans hxi
  have hlog : 1 ≤ 2 * log N := by
    have hl := log_le_log (exp_pos 6) hN
    rw [log_exp] at hl
    linarith
  have hP' : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ modelWindowEnd N xi := by
    intro p hp
    refine ⟨(hP p hp).1, ?_⟩
    rw [model_window_end_eq_rpow hNpos]
    exact (hP p hp).2.2.1
  have htv := LambertDigits.Sieve.PrimeClasses.prime_patterns_tv_le_small_atoms N xi Q T P s hS
    (by linarith) (by linarith) hT hwindow hP'
    (fun p hp t ht u hu => (hdiam t ht u hu).trans (hP p hp).2.1)
  have hsmall := small_atom_deviation_le_paper N xi Q T P s hS hQ hN
    (two_mul_modulus_le_of_eighth hN4 hQN) hxi hT hdiam hP
  have hrest := small_atoms_remainder_le hNpos hlog hQN hT
  linarith [exp_pos (-(xi ^ 3))]

/-- Paper: poly:countTV, common real thresholds precede the
modulus, every finite offset set, every prime subset and every initial class.
-/
theorem primePatternTotalVariationUniform :
    ∃ N₀ xi₀ : ℝ, 2 ≤ N₀ ∧ 2 ≤ xi₀ ∧
      ∀ N xi : ℝ, N₀ ≤ N → xi₀ ≤ xi → xi ≤ 2 * log (log N) →
        ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ N ^ (1 / 8 : ℝ) →
          ∀ T P : Finset ℕ, (T.card : ℝ) ≤ xi ^ 3 →
            (∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12) →
            ∀ hP : ∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
              (p : ℝ) ≤ N ^ ((xi ^ 4)⁻¹) ∧ p.Coprime Q,
            ∀ s : Fin Q, ∀ hS : (probe N Q s).Nonempty,
              (arithmeticPrimePatternsLaw N Q T P s hS).totalvariation
                (referencePrimePatternsLaw T P (fun p => (hP p.val p.property).1.pos)) ≤
                  2 * exp (-(xi ^ 3)) +
                    3 * N ^ (-1 / 8 : ℝ) * (2 * log N) ^ (2 * xi ^ 3 + 1 : ℝ) := by
  obtain ⟨Nc, xc, hNc, hxc, hcore⟩ := model_core_window_threshold_uniform
  refine ⟨max (exp 6) Nc, max (max 65 (RelativeSieve.sieveThreshold + 1)) xc, ?_, ?_, ?_⟩
  · exact hNc.trans (le_max_right _ _)
  · exact (by norm_num : (2 : ℝ) ≤ 65).trans ((le_max_left _ _).trans (le_max_left _ _))
  intro N xi hN hxi hupper Q hQ hQN T P hT hdiam hP s hS
  exact primePatternTotalVariationBound N xi Q T P s hS hQ
    ((le_max_left _ _).trans hN) hQN ((le_max_left _ _).trans hxi) hT
    (hcore N xi ((le_max_right _ _).trans hN) ((le_max_right _ _).trans hxi) hupper)
    hdiam hP

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.primePatternTotalVariationBound
#print axioms LambertDigits.Foundations.Analytic.primePatternTotalVariationUniform
