/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PhaseSelection

namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- A fixed numerical word phase multiplies the entire expectation. -/
theorem completion_phase_outside_sum {ι : Type*} (s : Finset ι) (c : ℂ)
    (w : ι → ℝ) (F : ι → ℂ) :
    (∑ i ∈ s, (w i : ℂ) * (c * F i)) =
      c * ∑ i ∈ s, (w i : ℂ) * F i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The modulus of the fixed phase may be discarded only after it has
been factored out. -/
theorem completion_phase_expectation_bound {ι : Type*} (s : Finset ι) (c : ℂ)
    (w : ι → ℝ) (F : ι → ℂ) (hc : ‖c‖ ≤ 1) :
    ‖∑ i ∈ s, (w i : ℂ) * (c * F i)‖ ≤
      ‖∑ i ∈ s, (w i : ℂ) * F i‖ := by
  rw [completion_phase_outside_sum, norm_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hc
    (norm_nonneg (∑ i ∈ s, (w i : ℂ) * F i))

/-- The orientation of a numerical word selects ξ or conj(ξ)
without using the starting point or the residue configuration. -/
noncomputable def completionWordPhase {ι : Type*} (s : Finset ι)
    (forward : ι → Bool) (ξ : ι → ℂ) : ℂ :=
  ∏ i ∈ s, if forward i then ξ i else star (ξ i)

theorem completionWordPhase_norm_le {ι : Type*} (s : Finset ι)
    (forward : ι → Bool) (ξ : ι → ℂ) (hξ : ∀ i ∈ s, ‖ξ i‖ ≤ 1) :
    ‖completionWordPhase s forward ξ‖ ≤ 1 := by
  unfold completionWordPhase
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i hi
  split_ifs
  · exact hξ i hi
  · simpa only [norm_star] using hξ i hi

/-- A bound for all numerical subsets already yields numerical edge phases,
with universal loss four. This reduction avoids a separate trace bound
depending on the phases. -/
theorem completion_weighted_sum_from_subfamilies {ι : Type*} (s : Finset ι)
    (z c : ι → ℂ) (C : ℝ)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ 1)
    (hsub : ∀ t ⊆ s, ‖∑ i ∈ t, z i‖ ≤ C) :
    ‖∑ i ∈ s, c i * z i‖ ≤ 4 * C := by
  obtain ⟨t, hts, ht⟩ := exists_subfamily_complex_mass s z
  have hmass : (∑ i ∈ s, ‖z i‖) ≤ 4 * C := by
    have hb := hsub t hts
    linarith
  apply (norm_sum_le _ _).trans
  apply le_trans _ hmass
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc i hi) (norm_nonneg (z i))

/-- The two Hermitian forms algebraically isolate the directed edge.
Here `v` denotes the entry on the adjoint edge. -/
theorem completion_directed_recovery (u v : ℂ) :
    ((u + v) - Complex.I * (Complex.I * u - Complex.I * v)) / 2 = u := by
  calc
    _ = ((u + v) - (Complex.I * Complex.I) * u +
          (Complex.I * Complex.I) * v) / 2 := by ring
    _ = u := by simp only [Complex.I_mul_I]; ring

noncomputable def completionHermitian0 {ι : Type*} (U : ι → ι → ℂ) (i j : ι) : ℂ :=
  U i j + star (U j i)

noncomputable def completionHermitian1 {ι : Type*} (U : ι → ι → ℂ) (i j : ι) : ℂ :=
  Complex.I * U i j - Complex.I * star (U j i)

theorem completionHermitian0_symmetry {ι : Type*} (U : ι → ι → ℂ) (i j : ι) :
    completionHermitian0 U j i = star (completionHermitian0 U i j) := by
  simp [completionHermitian0, add_comm]

theorem completionHermitian1_symmetry {ι : Type*} (U : ι → ι → ℂ) (i j : ι) :
    completionHermitian1 U j i = star (completionHermitian1 U i j) := by
  apply Complex.ext <;> simp [completionHermitian1, Complex.mul_re, Complex.mul_im] <;> ring

theorem completion_matrix_directed_recovery {ι : Type*} (U : ι → ι → ℂ) (i j : ι) :
    (completionHermitian0 U i j - Complex.I * completionHermitian1 U i j) / 2 = U i j :=
  completion_directed_recovery (U i j) (star (U j i))

/-- Finite sesquilinear form, conjugating exactly the left test vector. -/
noncomputable def completionSesquilinear {ι : Type*} [Fintype ι]
    (U : ι → ι → ℂ) (v z : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, star (v i) * U i j * z j

/-- Directed isolation holds for two independent test vectors;
no real quadratic form is assumed. -/
theorem completion_sesquilinear_recovery {ι : Type*} [Fintype ι]
    (U : ι → ι → ℂ) (v z : ι → ℂ) :
    (completionSesquilinear (completionHermitian0 U) v z -
      Complex.I * completionSesquilinear (completionHermitian1 U) v z) / 2 =
      completionSesquilinear U v z := by
  have hentry (i j : ι) :
      star (v i) * completionHermitian0 U i j * z j -
        Complex.I * (star (v i) * completionHermitian1 U i j * z j) =
          2 * (star (v i) * U i j * z j) := by
    have he := completion_matrix_directed_recovery U i j
    have he' : completionHermitian0 U i j - Complex.I * completionHermitian1 U i j = 2 * U i j := by
      linear_combination 2 * he
    calc
      _ = star (v i) * (completionHermitian0 U i j -
          Complex.I * completionHermitian1 U i j) * z j := by ring
      _ = _ := by rw [he']; ring
  unfold completionSesquilinear
  simp_rw [mul_sum, ← sum_sub_distrib, hentry]
  have hsum :
      (∑ i, ∑ j, (2 : ℂ) * (star (v i) * U i j * z j)) =
        2 * (∑ i, ∑ j, star (v i) * U i j * z j) := by
    simp only [Finset.mul_sum]
  rw [hsum]
  ring

/-- The modulus of the directed form is controlled by
the two Hermitian tests. -/
theorem completion_sesquilinear_norm_bound {ι : Type*} [Fintype ι]
    (U : ι → ι → ℂ) (v z : ι → ℂ) :
    ‖completionSesquilinear U v z‖ ≤
      (‖completionSesquilinear (completionHermitian0 U) v z‖ +
        ‖completionSesquilinear (completionHermitian1 U) v z‖) / 2 := by
  rw [← completion_sesquilinear_recovery U v z, norm_div]
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [htwo]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa only [norm_mul, Complex.norm_I, one_mul] using
    norm_sub_le (completionSesquilinear (completionHermitian0 U) v z)
      (Complex.I * completionSesquilinear (completionHermitian1 U) v z)

/-- Conjugating the first function in the left test vector produces exactly
f*g, without an unwanted conjugation in the correlation. The two positive
square roots are represented here by nonzero real numbers r,s. -/
theorem completion_two_test_vectors_cancel (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0)
    (f g c : ℂ) :
    star ((r : ℂ) * star f) * ((r : ℂ)⁻¹ * c * (s : ℂ)⁻¹) * ((s : ℂ) * g) =
      f * c * g := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
  field_simp [hr', hs']
  <;> ring

/-- A single real symmetrization test can annihilate a nonzero complex
directed edge. This explains why two forms are used. -/
theorem completion_single_symmetric_test_loses_phase :
    ∃ z : ℂ, z ≠ 0 ∧ z + star z = 0 := by
  exact ⟨Complex.I, Complex.I_ne_zero, by simp [Complex.star_def]⟩

/-- A degree cutoff depending on the same residue coordinate destroys zero
expectation even for a single centered Bernoulli factor. -/
theorem completion_centered_cut_changes_mean :
    (((1 : ℝ) - 1 / 2) + (0 - 1 / 2)) / 2 = 0 ∧
      ((1 : ℝ) * (1 - 1 / 2) + 0 * (0 - 1 / 2)) / 2 = 1 / 4 := by
  norm_num

end LambertDigits.Correlation.Construction
