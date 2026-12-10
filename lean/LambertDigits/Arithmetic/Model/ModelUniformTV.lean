import LambertDigits.Arithmetic.Model.ModelTVAdapter
import LambertDigits.Arithmetic.Model.ModelImportAdapter

/-! # Exact uniform total variation form of Lemma

The already named uniform model contract is equivalent to one
explicitly expanded arithmetic total variation inequality. A residue
class sample that might be empty is not overlooked: a common increase
of the N threshold guarantees that it is nonempty.
-/

noncomputable section
open Real

namespace LambertDigits.Arithmetic.Model

theorem two_mul_modulus_le_of_eighth {N : ℝ} {Q : ℕ}
    (hN : 4 ≤ N) (hQ : (Q : ℝ) ≤ N ^ (1 / 8 : ℝ)) :
    2 * (Q : ℝ) ≤ N := by
  have h0 : 0 ≤ N := by linarith
  have hroot : (Q : ℝ) ≤ sqrt N := by
    rw [sqrt_eq_rpow]
    exact hQ.trans (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hsq : (sqrt N) ^ 2 = N := sq_sqrt h0
  have hroot0 := sqrt_nonneg N
  have hroot2 : 2 ≤ sqrt N := by nlinarith
  nlinarith [mul_nonneg hroot0 (sub_nonneg.mpr hroot2)]

/-- The full uniform input form of Lemma, with identical arithmetic
side conditions and exactly the same error constant.
-/
theorem model_lemma26_uniform_iff_tv :
    modelLemma26Uniform ↔
      ∃ N0 xi0 : ℝ, 2 ≤ N0 ∧ 2 ≤ xi0 ∧
        ∀ N xi : ℝ, N0 ≤ N → xi0 ≤ xi → xi ≤ 2 * log (log N) →
          ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ N ^ (1 / 8 : ℝ) →
            ∀ T P : Finset ℕ, (T.card : ℝ) ≤ xi ^ 3 →
              (∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12) →
              (∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
                (p : ℝ) ≤ N ^ ((xi ^ 4)⁻¹) ∧ p.Coprime Q) →
              ∀ s : Fin Q, ModelImport.countTV N Q T P s ≤ 4 / xi ^ 4 := by
  constructor
  · rintro ⟨N0, xi0, hN0, hxi0, hM⟩
    refine ⟨max N0 4, xi0, hN0.trans (le_max_left _ _), hxi0, ?_⟩
    intro N xi hN hxi hlog Q hQ hQN T P hT hdiam hP s
    have hN4 : 4 ≤ N := (le_max_right _ _).trans hN
    have hS : (ModelImport.probe N Q s).Nonempty := by
      exact initial_class_nonempty hQ (two_mul_modulus_le_of_eighth hN4 hQN)
    exact (ModelImport.count_coupling_iff_tv N xi Q T P s hS).mp
      (hM N xi ((le_max_left _ _).trans hN) hxi hlog Q hQ hQN T P hT hdiam hP s)
  · rintro ⟨N0, xi0, hN0, hxi0, hM⟩
    refine ⟨max N0 4, xi0, hN0.trans (le_max_left _ _), hxi0, ?_⟩
    intro N xi hN hxi hlog Q hQ hQN T P hT hdiam hP s
    have hN4 : 4 ≤ N := (le_max_right _ _).trans hN
    have hS : (ModelImport.probe N Q s).Nonempty := by
      exact initial_class_nonempty hQ (two_mul_modulus_le_of_eighth hN4 hQN)
    exact (ModelImport.count_coupling_iff_tv N xi Q T P s hS).mpr
      (hM N xi ((le_max_left _ _).trans hN) hxi hlog Q hQ hQN T P hT hdiam hP s)

#print axioms two_mul_modulus_le_of_eighth
#print axioms model_lemma26_uniform_iff_tv

end LambertDigits.Arithmetic.Model
