import LambertDigits.Collision.MarksClassesMean

/-!
# The periodically marked middle defect under the two-shift model

The mark class
is fixed on each source class modulo the actual mark modulus.
All classes are combined with their actual source masses.
The model error is consequently independent of the number of residue classes.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

theorem periodicPairMarkIndicator_periodic (K R : ℕ)
    (γ : LambertDigits.Digits.Laws.OddResidue R) (b : ℕ) :
    Function.Periodic (periodicPairMarkIndicator K R γ b) (LambertDigits.Digits.Laws.markPeriod K) := by
  intro n
  unfold periodicPairMarkIndicator
  rw [show n + LambertDigits.Digits.Laws.markPeriod K + b = (n + b) + LambertDigits.Digits.Laws.markPeriod K by omega,
    LambertDigits.Digits.Laws.periodicMark_periodic K n, LambertDigits.Digits.Laws.periodicMark_periodic K (n + b)]

theorem periodicPairMarkIndicator_norm_le_one (K R : ℕ)
    (γ : LambertDigits.Digits.Laws.OddResidue R) (b n : ℕ) :
    ‖(periodicPairMarkIndicator K R γ b n : ℂ)‖ ≤ 1 := by
  unfold periodicPairMarkIndicator
  split_ifs <;> norm_num

theorem truePairMarkIndicator_norm_le_one (R : ℕ)
    (γ : LambertDigits.Digits.Laws.OddResidue R) (b n : ℕ) :
    ‖(truePairMarkIndicator R γ b n : ℂ)‖ ≤ 1 := by
  unfold truePairMarkIndicator
  split_ifs <;> norm_num

theorem periodic_pair_mark_average_eq_sources_mean (K R : ℕ)
    (γ : LambertDigits.Digits.Laws.OddResidue R) (b : ℕ) (u : ℝ) :
    (periodicPairMarkAverage K R γ b u : ℂ) =
      sourcesMean u (fun n => (periodicPairMarkIndicator K R γ b n : ℂ)) := by
  rw [sources_mean_of_real]
  rfl

theorem marks_model_test {X u : ℝ} {b : ℕ}
    (hu : 1 ≤ u) (hb : b ≠ 0)
    (C : ∀ s : Fin (marksModulus X),
      LambertDigits.Arithmetic.Model.ModelImport.CountCoupling u (lambda X) (marksModulus X)
        (twoShiftSet b) (twoShiftPrimeWindow X u) s)
    (hS : ∀ s : Fin (marksModulus X),
      (LambertDigits.Arithmetic.Model.ModelImport.probe u (marksModulus X) s).Nonempty)
    (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (F : ℝ → ℂ) {M : ℝ}
    (hF : ∀ x, ‖F x‖ ≤ M) :
    ‖sourcesMean u (fun n => (periodicPairMarkIndicator (P X) R γ b n : ℂ) *
        F (meanDefect X u n b)) -
      (periodicPairMarkAverage (P X) R γ b u : ℂ) *
        poissonDifferenceMean (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u))
          (fun j => F ((j : ℝ) - b))‖ ≤ 16 * M / lambda X ^ 4 := by
  have hgperiod : Function.Periodic
      (fun n => (periodicPairMarkIndicator (P X) R γ b n : ℂ)) (marksModulus X) :=
    (periodicPairMarkIndicator_periodic (P X) R γ b).comp Complex.ofReal
  have hh := model_test_periodic_weight hu (marks_modulus_pos X) C hS
    (fun n => (periodicPairMarkIndicator (P X) R γ b n : ℂ))
    (periodicPairMarkIndicator_norm_le_one (P X) R γ b) hgperiod
    (fun z => F ((twoDifference b z : ℝ) - b)) (fun z => hF _)
  rw [poisson_vector_mean_two hb (twoShiftPrimeWindow X u)
    (fun j : ℤ => F ((j : ℝ) - b))] at hh
  rw [periodic_pair_mark_average_eq_sources_mean]
  have he : sourcesMean u (fun n => (periodicPairMarkIndicator (P X) R γ b n : ℂ) *
      F ((twoDifference b (LambertDigits.Arithmetic.Model.ModelImport.count
        (twoShiftSet b) (twoShiftPrimeWindow X u) n) : ℝ) - b)) =
      sourcesMean u (fun n => (periodicPairMarkIndicator (P X) R γ b n : ℂ) *
        F (meanDefect X u n b)) := by
    unfold sourcesMean
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by
      have hlt : ⌊u⌋₊ < n := (Finset.mem_Ioc.mp hn).1
      omega
    dsimp only
    rw [two_difference_count (by linarith : 0 ≤ u) hn0]
    simp only [Int.cast_sub, Int.cast_natCast, meanDefect]
  rwa [he] at hh

/-- The threshold does not depend on R or on the mark class. The only
input assumption is the explicitly named uniform model coupling. -/
theorem marks_model_test_uniform (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X →
      ∀ R : ℕ, ∀ γ : LambertDigits.Digits.Laws.OddResidue R, ∀ F : ℝ → ℂ, ∀ M : ℝ,
      (∀ x, ‖F x‖ ≤ M) →
        ‖sourcesMean u (fun n => (periodicPairMarkIndicator (P X) R γ b n : ℂ) *
            F (meanDefect X u n b)) -
          (periodicPairMarkAverage (P X) R γ b u : ℂ) *
            poissonDifferenceMean (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u))
              (fun j => F ((j : ℝ) - b))‖ ≤ 16 * M / lambda X ^ 4 := by
  filter_upwards [marks_count_coupling hModell, eventually_four_marks_modulus_le_u,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 1] with X hC hQ hsqrt
  intro u hu b hb hbH R γ F M hF
  let C := fun s : Fin (marksModulus X) => (hC u hu b hb hbH s).some
  exact marks_model_test (hsqrt.trans hu.1) (by omega) C
    (marks_sample_nonempty (hQ u hu.1)) R γ F hF

#print axioms marks_model_test_uniform

end LambertDigits.Collision
