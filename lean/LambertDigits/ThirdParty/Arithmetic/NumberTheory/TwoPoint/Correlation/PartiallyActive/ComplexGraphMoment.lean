/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ComplexClosedWords

/-! # Complex graph moments retain the signed real word averages

Paper: `as:graph` (Lemma E.9). The numerical edge phase is fixed before
sampling, and therefore factors outside every product or integer law.
-/
noncomputable section
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical
namespace LambertDigits.Correlation.Construction.ComplexGraph

variable {V E S : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Paper: as:graph (Lemma E.9), numerical phases factor from endpoint-constrained words. -/
theorem shiftWordTerm_phase (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) (ζ : E → ℂ) {k : ℕ} (x y : S) (w : Fin k → E) :
    shiftWordTerm embed next (fun e x => ζ e * (weight e x : ℂ)) x y w =
      wordPhase ζ w * (LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.shiftWordTerm embed next weight x y w : ℂ) := by
  simp only [shiftWordTerm, LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.shiftWordTerm]
  split_ifs
  · exact shiftWordWeight_phase embed next weight ζ x w
  · simp

/-- Paper: as:graph (Lemma E.9), the second path carries conjugate edge phases. -/
def closedPhase (ζ : E → ℂ) {k : ℕ} (u v : Fin k → E) : ℂ :=
  wordPhase ζ u * star (wordPhase ζ v)

/-- Paper: as:graph (Lemma E.9), all closed-word phase coefficients have norm at most one. -/
theorem norm_closedPhase_le_one (ζ : E → ℂ) (hζ : ∀ e, ‖ζ e‖ ≤ 1)
    {k : ℕ} (u v : Fin k → E) : ‖closedPhase ζ u v‖ ≤ 1 := by
  rw [closedPhase, norm_mul, norm_star]
  exact (mul_le_mul (norm_wordPhase_le_one ζ hζ u) (norm_wordPhase_le_one ζ hζ v)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Paper: as:graph (Lemma E.9), exact conjugate double-path expansion. -/
theorem matrix_power_closed_words (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : E → S → ℂ) (k : ℕ) :
    (∑ i, ∑ j, (shiftMatrix embed next weight ^ k) i j *
      star ((shiftMatrix embed next weight ^ k) i j)) =
      ∑ i, ∑ j, ∑ u : Fin k → E, ∑ v : Fin k → E,
        shiftWordTerm embed next weight (embed i) (embed j) u *
          star (shiftWordTerm embed next weight (embed i) (embed j) v) := by
  simp_rw [shiftMatrix_pow_words embed hinj, star_sum, sum_mul, mul_sum]

/-- Paper: as:graph (Lemma E.9), the common endpoint contributes no extra site count. -/
theorem sum_shiftWordTerm_phase_pair (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : E → S → ℝ) (ζ : E → ℂ)
    {k : ℕ} (i : V) (u v : Fin k → E) :
    (∑ j, shiftWordTerm embed next (fun e x => ζ e * (weight e x : ℂ))
        (embed i) (embed j) u *
      star (shiftWordTerm embed next (fun e x => ζ e * (weight e x : ℂ))
        (embed i) (embed j) v)) =
      closedPhase ζ u v * (shiftClosedWeight embed next weight k i u v : ℂ) := by
  calc
    _ = closedPhase ζ u v *
        ((∑ j, LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.shiftWordTerm embed next weight (embed i) (embed j) u *
          LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.shiftWordTerm embed next weight (embed i) (embed j) v : ℝ) : ℂ) := by
      simp only [shiftWordTerm_phase, closedPhase, Complex.ofReal_sum,
        Complex.ofReal_mul, star_mul, Complex.star_def, Complex.conj_ofReal, mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.sum_shiftWordTerm_pair embed hinj]
      simp only [shiftClosedWeight]

/-- Paper: as:graph (Lemma E.9), the exact signed real-word expansion of the complex moment. -/
theorem shiftMatrix_moment_forced_words (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : E → S → ℝ) (ζ : E → ℂ) (k : ℕ) :
    matrixHilbertSchmidtSq
      (shiftMatrix embed next (fun e x => ζ e * (weight e x : ℂ)) ^ k) =
      ∑ i, ∑ u : Fin k → E, ∑ v : Fin k → E,
        (closedPhase ζ u v).re * shiftClosedWeight embed next weight k i u v := by
  rw [matrixHilbertSchmidtSq_eq, matrix_power_closed_words embed hinj]
  simp only [Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  have he := congrArg Complex.re
    (sum_shiftWordTerm_phase_pair embed hinj next weight ζ i u v)
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] using he

/-- Paper: as:graph (Lemma E.9), numerical phases remain outside every finite-law expectation. -/
theorem average_shiftMatrix_moment {Ω : Type*} [Fintype Ω]
    (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : Ω → E → S → ℝ)
    (ζ : E → ℂ) (μ : FiniteLaw Ω) (k : ℕ) :
    μ.average (fun ω => matrixHilbertSchmidtSq
      (shiftMatrix embed next (fun e x => ζ e * (weight ω e x : ℂ)) ^ k)) =
      ∑ i, ∑ u : Fin k → E, ∑ v : Fin k → E,
        (closedPhase ζ u v).re *
          μ.average (fun ω => shiftClosedWeight embed next (weight ω) k i u v) := by
  simp only [shiftMatrix_moment_forced_words embed hinj, FiniteLaw.average, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro ω _
  ring

/-- Paper: as:graph (Lemma E.9), cancellation is taken inside each real word expectation. -/
theorem average_shiftMatrix_moment_le_closed_words {Ω : Type*} [Fintype Ω]
    (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : Ω → E → S → ℝ)
    (ζ : E → ℂ) (hζ : ∀ e, ‖ζ e‖ ≤ 1) (μ : FiniteLaw Ω) (k : ℕ) :
    μ.average (fun ω => matrixHilbertSchmidtSq
      (shiftMatrix embed next (fun e x => ζ e * (weight ω e x : ℂ)) ^ k)) ≤
      ∑ i, ∑ u : Fin k → E, ∑ v : Fin k → E,
        |μ.average (fun ω => shiftClosedWeight embed next (weight ω) k i u v)| := by
  rw [average_shiftMatrix_moment embed hinj]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  have hc : |(closedPhase ζ u v).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (norm_closedPhase_le_one ζ hζ u v)
  calc
    _ ≤ |(closedPhase ζ u v).re *
      μ.average (fun ω => shiftClosedWeight embed next (weight ω) k i u v)| := le_abs_self _
    _ = |(closedPhase ζ u v).re| *
      |μ.average (fun ω => shiftClosedWeight embed next (weight ω) k i u v)| := abs_mul _ _
    _ ≤ 1 * |μ.average (fun ω => shiftClosedWeight embed next (weight ω) k i u v)| :=
      mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ = _ := one_mul _

/-- Paper: as:graph (Lemma E.9), comparison of arbitrary origin laws with fixed phases. -/
theorem shiftMatrix_moment_comparison {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : Ω → E → S → ℝ) (weight' : Ω' → E → S → ℝ)
    (ζ : E → ℂ) (hζ : ∀ e, ‖ζ e‖ ≤ 1)
    (μ : FiniteLaw Ω) (ν : FiniteLaw Ω') (k : ℕ) (ε : ℝ)
    (hcompare : ∀ i u v,
      |μ.average (fun ω => shiftClosedWeight embed next (weight ω) k i u v) -
        ν.average (fun ω => shiftClosedWeight embed next (weight' ω) k i u v)| ≤ ε) :
    |μ.average (fun ω => matrixHilbertSchmidtSq
        (shiftMatrix embed next (fun e x => ζ e * (weight ω e x : ℂ)) ^ k)) -
      ν.average (fun ω => matrixHilbertSchmidtSq
        (shiftMatrix embed next (fun e x => ζ e * (weight' ω e x : ℂ)) ^ k))| ≤
      (Fintype.card V : ℝ) * (Fintype.card E : ℝ) ^ (2 * k) * ε := by
  rw [average_shiftMatrix_moment embed hinj, average_shiftMatrix_moment embed hinj,
    ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ u : Fin k → E, ∑ v : Fin k → E,
        |(closedPhase ζ u v).re *
          μ.average (fun ω => shiftClosedWeight embed next (weight ω) k i u v) -
         (closedPhase ζ u v).re *
          ν.average (fun ω => shiftClosedWeight embed next (weight' ω) k i u v)| := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro i _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro u _
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : V, ∑ _u : Fin k → E, ∑ _v : Fin k → E, ε := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro u _
      apply sum_le_sum
      intro v _
      rw [← mul_sub, abs_mul]
      have hc : |(closedPhase ζ u v).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (norm_closedPhase_le_one ζ hζ u v)
      exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans
        (by simpa only [one_mul] using hcompare i u v)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow]
      rw [show 2 * k = k + k by omega, pow_add]
      ring

#check @shiftMatrix_moment_comparison
#print axioms shiftMatrix_moment_comparison

#check @shiftWordTerm_phase
#print axioms shiftWordTerm_phase
#check @closedPhase
#print axioms closedPhase
#check @norm_closedPhase_le_one
#print axioms norm_closedPhase_le_one
#check @matrix_power_closed_words
#print axioms matrix_power_closed_words
#check @sum_shiftWordTerm_phase_pair
#print axioms sum_shiftWordTerm_phase_pair
#check @shiftMatrix_moment_forced_words
#print axioms shiftMatrix_moment_forced_words
#check @average_shiftMatrix_moment
#print axioms average_shiftMatrix_moment
#check @average_shiftMatrix_moment_le_closed_words
#print axioms average_shiftMatrix_moment_le_closed_words
end LambertDigits.Correlation.Construction.ComplexGraph
