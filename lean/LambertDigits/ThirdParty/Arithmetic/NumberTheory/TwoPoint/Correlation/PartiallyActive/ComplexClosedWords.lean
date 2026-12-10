/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ShiftTraceComparison
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ResidueMatrixMoment
import Mathlib.Analysis.Complex.Basic

/-! # Exact complex shift-path expansion with fixed numerical edge phases

Paper: `as:graph` (Lemma E.9). Centered real word expectations are retained
until after averaging. Edge phases depend only on numerical step labels.
-/
noncomputable section
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical
namespace LambertDigits.Correlation.Construction.ComplexGraph

/-- Paper: as:graph (Lemma E.9), complex finite-word decomposition. -/
theorem sum_fin_cons {E : Type*} [Fintype E] {k : ℕ}
    (f : (Fin (k + 1) → E) → ℂ) :
    ∑ v, f v = ∑ a, ∑ v : Fin k → E, f (Fin.cons a v) := by
  have he := (Fin.consEquiv (fun _ : Fin (k + 1) => E)).sum_comp f
  change (∑ p : E × (Fin k → E), f (Fin.cons p.1 p.2)) = ∑ v, f v at he
  simpa only [Fintype.sum_prod_type] using he.symm

variable {V E S : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Paper: as:graph (Lemma E.9), complex-valued finite shift-path adapter. -/
noncomputable def shiftMatrix (embed : V → S) (next : E → S → S)
    (weight : E → S → ℂ) : Matrix V V ℂ := by
  classical
  exact fun i j => ∑ e, if next e (embed i) = embed j then weight e (embed i) else 0

/-- Paper: as:graph (Lemma E.9), complex-valued finite shift-path adapter. -/
noncomputable def retainedShiftWeight (embed : V → S) (next : E → S → S)
    (weight : E → S → ℂ) (e : E) (x : S) : ℂ := by
  classical
  exact if next e x ∈ Set.range embed then weight e x else 0

omit [DecidableEq V] [Fintype E] in
/-- Paper: as:graph (Lemma E.9), complex-valued finite shift-path adapter. -/
lemma retainedShiftWeight_nonzero (embed : V → S) (next : E → S → S)
    (weight : E → S → ℂ) (e : E) (x : S)
    (hw : retainedShiftWeight embed next weight e x ≠ 0) :
    next e x ∈ Set.range embed ∧ weight e x ≠ 0 := by
  classical
  unfold retainedShiftWeight at hw
  split_ifs at hw with he
  · exact ⟨he, hw⟩
  · contradiction

/-- Paper: as:graph (Lemma E.9), complex-valued finite shift-path adapter. -/
noncomputable def shiftWordWeight (embed : V → S) (next : E → S → S)
    (weight : E → S → ℂ) : {k : ℕ} → S → (Fin k → E) → ℂ
  | 0, _, _ => 1
  | _k + 1, x, w => retainedShiftWeight embed next weight (w 0) x *
      shiftWordWeight embed next weight (next (w 0) x) (Fin.tail w)

/-- Paper: as:graph (Lemma E.9), complex-valued finite shift-path adapter. -/
noncomputable def shiftWordTerm (embed : V → S) (next : E → S → S)
    (weight : E → S → ℂ) {k : ℕ} (x y : S) (w : Fin k → E) : ℂ := by
  classical
  exact if shiftWordEnd next x w = y then shiftWordWeight embed next weight x w else 0

omit [DecidableEq V] [Fintype E] in
/-- Paper: as:graph (Lemma E.9), complex-valued finite shift-path adapter. -/
lemma sum_at_injective_site (embed : V → S) (hinj : Function.Injective embed)
    (z : S) (f : S → ℂ) :
    (∑ j, if z = embed j then f (embed j) else 0) =
      if z ∈ Set.range embed then f z else 0 := by
  classical
  by_cases hz : z ∈ Set.range embed
  · obtain ⟨j, rfl⟩ := hz
    have he (i : V) : embed j = embed i ↔ j = i := hinj.eq_iff
    simp [he]
  · have he (j : V) : z ≠ embed j := fun h => hz ⟨j, h.symm⟩
    simp [he, hz]

omit [DecidableEq V] in
/-- Paper: as:graph (Lemma E.9), complex-valued finite shift-path adapter. -/
lemma shiftMatrix_action (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : E → S → ℂ) (i : V) (f : S → ℂ) :
    (∑ j, shiftMatrix embed next weight i j * f (embed j)) =
      ∑ e, retainedShiftWeight embed next weight e (embed i) * f (next e (embed i)) := by
  classical
  simp only [shiftMatrix, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have he (j : V) :
      (if next e (embed i) = embed j then weight e (embed i) else 0) * f (embed j) =
        if next e (embed i) = embed j then weight e (embed i) * f (embed j) else 0 := by
    split_ifs <;> simp
  simp_rw [he]
  rw [sum_at_injective_site embed hinj (next e (embed i))
    (fun z => weight e (embed i) * f z)]
  unfold retainedShiftWeight
  split_ifs <;> simp

omit [DecidableEq V] [Fintype E] in
/-- Paper: as:graph (Lemma E.9), complex-valued finite shift-path adapter. -/
lemma shiftWordTerm_cons (embed : V → S) (next : E → S → S)
    (weight : E → S → ℂ) {k : ℕ} (x y : S) (e : E) (w : Fin k → E) :
    shiftWordTerm embed next weight x y (Fin.cons e w) =
      retainedShiftWeight embed next weight e x *
        shiftWordTerm embed next weight (next e x) y w := by
  classical
  simp only [shiftWordTerm, shiftWordEnd, shiftWordWeight, Fin.cons_zero, Fin.tail_cons]
  split_ifs <;> simp

/-- Paper: as:graph (Lemma E.9), complex-valued finite shift-path adapter. -/
theorem shiftMatrix_pow_words (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : E → S → ℂ) (k : ℕ) (i j : V) :
    (shiftMatrix embed next weight ^ k) i j =
      ∑ w : Fin k → E, shiftWordTerm embed next weight (embed i) (embed j) w := by
  classical
  induction k generalizing i with
  | zero =>
      simp only [pow_zero, Matrix.one_apply, shiftWordTerm, shiftWordEnd, shiftWordWeight,
        hinj.eq_iff, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        pow_zero, one_smul]
  | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      simp_rw [ih]
      rw [shiftMatrix_action embed hinj next weight i
        (fun x => ∑ w : Fin k → E, shiftWordTerm embed next weight x (embed j) w)]
      rw [sum_fin_cons]
      simp_rw [mul_sum, shiftWordTerm_cons]

/-- Paper: as:graph (Lemma E.9), the literal complex Hilbert--Schmidt square. -/
def matrixHilbertSchmidtSq (A : Matrix V V ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℕ)

/-- Paper: as:graph (Lemma E.9), conjugate-product expansion of the Hilbert--Schmidt square. -/
theorem matrixHilbertSchmidtSq_eq (A : Matrix V V ℂ) :
    matrixHilbertSchmidtSq A = (∑ i, ∑ j, A i j * star (A i j)).re := by
  simp only [matrixHilbertSchmidtSq, Complex.re_sum, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
    Complex.normSq_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- Paper: as:graph (Lemma E.9), a fixed numerical phase product along a word. -/
def wordPhase (ζ : E → ℂ) {k : ℕ} (w : Fin k → E) : ℂ := ∏ i, ζ (w i)

/-- Paper: as:graph (Lemma E.9), numerical phases factor from a retained step. -/
theorem retainedShiftWeight_phase (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) (ζ : E → ℂ) (e : E) (x : S) :
    retainedShiftWeight embed next (fun e x => ζ e * (weight e x : ℂ)) e x =
      ζ e * (LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.retainedShiftWeight embed next weight e x : ℂ) := by
  simp only [retainedShiftWeight, LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.retainedShiftWeight]
  split_ifs <;> simp

/-- Paper: as:graph (Lemma E.9), all phases are outside the signed real word. -/
theorem shiftWordWeight_phase (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) (ζ : E → ℂ) {k : ℕ} (x : S) (w : Fin k → E) :
    shiftWordWeight embed next (fun e x => ζ e * (weight e x : ℂ)) x w =
      wordPhase ζ w * (LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.shiftWordWeight embed next weight x w : ℂ) := by
  induction k generalizing x with
  | zero => simp [shiftWordWeight, LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.shiftWordWeight, wordPhase]
  | succ k ih =>
      rw [shiftWordWeight, retainedShiftWeight_phase, ih]
      simp only [wordPhase, Fin.prod_univ_succ, Fin.tail_def,
        LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.shiftWordWeight, Complex.ofReal_mul]
      ring

/-- Paper: as:graph (Lemma E.9), each numerical word phase has norm at most one. -/
theorem norm_wordPhase_le_one (ζ : E → ℂ) (hζ : ∀ e, ‖ζ e‖ ≤ 1)
    {k : ℕ} (w : Fin k → E) : ‖wordPhase ζ w‖ ≤ 1 := by
  simp only [wordPhase, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hζ (w i))

#check @sum_fin_cons
#print axioms sum_fin_cons
#check @shiftMatrix
#print axioms shiftMatrix
#check @retainedShiftWeight
#print axioms retainedShiftWeight
#check @retainedShiftWeight_nonzero
#print axioms retainedShiftWeight_nonzero
#check @shiftWordWeight
#print axioms shiftWordWeight
#check @shiftWordTerm
#print axioms shiftWordTerm
#check @sum_at_injective_site
#print axioms sum_at_injective_site
#check @shiftMatrix_action
#print axioms shiftMatrix_action
#check @shiftWordTerm_cons
#print axioms shiftWordTerm_cons
#check @shiftMatrix_pow_words
#print axioms shiftMatrix_pow_words
#check @matrixHilbertSchmidtSq
#print axioms matrixHilbertSchmidtSq
#check @matrixHilbertSchmidtSq_eq
#print axioms matrixHilbertSchmidtSq_eq
#check @wordPhase
#print axioms wordPhase
#check @retainedShiftWeight_phase
#print axioms retainedShiftWeight_phase
#check @shiftWordWeight_phase
#print axioms shiftWordWeight_phase
#check @norm_wordPhase_le_one
#print axioms norm_wordPhase_le_one
end LambertDigits.Correlation.Construction.ComplexGraph
