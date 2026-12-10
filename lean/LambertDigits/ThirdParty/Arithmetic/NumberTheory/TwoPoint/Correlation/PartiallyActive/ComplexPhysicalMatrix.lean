/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ComplexUniformTrace

/-! # The literal upper-triangular plus adjoint form of the complex matrix -/
noncomputable section
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical
namespace LambertDigits.Correlation.Construction.ComplexGraph

variable {D V : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]

/-- Paper: as:graph (Lemma E.9), a numerical phase and its conjugate on the two orientations. -/
def edgePhase (Q : Finset ℕ) (ξ : D → ℕ → ℂ) (e : D × (Q × Bool)) : ℂ :=
  if e.2.2 then ξ e.1 e.2.1 else star (ξ e.1 e.2.1)

/-- Paper: as:graph (Lemma E.9), numerical edge phases satisfy the required unit bound. -/
theorem norm_edgePhase_le_one (Q : Finset ℕ) (ξ : D → ℕ → ℂ)
    (hξ : ∀ d q, ‖ξ d q‖ ≤ 1) (e : D × (Q × Bool)) : ‖edgePhase Q ξ e‖ ≤ 1 := by
  unfold edgePhase
  split_ifs <;> simpa only [norm_star] using hξ e.1 e.2.1

/-- Paper: as:graph (Lemma E.9), the increasing-edge matrix before adding its adjoint. -/
def forwardPhaseMatrix (site : V → ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (h : ℕ) (gate : D → ℤ → ℤ → Prop) (weight : SignedStep → ℤ → ℝ)
    (ξ : D → ℕ → ℂ) (d : D) : Matrix V V ℂ :=
  fun i j => ∑ q : Q,
    if site j = site i + (SignedStep.mk true (tuple d) q).displacement h ∧
        gate d (site i) (site j) then
      ξ d q * (weight ⟨true, tuple d, q⟩ (site i) : ℂ) else 0

/-- Paper: as:graph (Lemma E.9), the Hermitian matrix is exactly `U + U*`. -/
def hermitianPhaseMatrix (site : V → ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (h : ℕ) (gate : D → ℤ → ℤ → Prop) (weight : SignedStep → ℤ → ℝ)
    (ξ : D → ℕ → ℂ) (d : D) : Matrix V V ℂ :=
  forwardPhaseMatrix site Q tuple h gate weight ξ d +
    (forwardPhaseMatrix site Q tuple h gate weight ξ d).conjTranspose

/-- Paper: as:graph (Lemma E.9), the literal nonbacktracking block matrix. -/
def blockPhaseMatrix (A : D → Matrix V V ℂ) : Matrix (D × V) (D × V) ℂ :=
  fun x y => if x.1 ≠ y.1 then A y.1 x.2 y.2 else 0

/-- Paper: as:graph (Lemma E.9), positive shifts make the increasing matrix strictly upper triangular. -/
theorem forwardPhaseMatrix_eq_zero_of_le (site : V → ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (weight : SignedStep → ℤ → ℝ) (ξ : D → ℕ → ℂ)
    (hh : 0 < h) (hd : ∀ d, 0 < tuple d) (hq : ∀ q ∈ Q, 0 < q)
    (d : D) (i j : V) (hij : site j ≤ site i) :
    forwardPhaseMatrix site Q tuple h gate weight ξ d i j = 0 := by
  apply sum_eq_zero
  intro q _
  have hpos : 0 < (SignedStep.mk true (tuple d) q).displacement h := by
    change 0 < (1 : ℤ) * (h : ℤ) * (q.val : ℤ) * (tuple d : ℤ)
    exact mul_pos (mul_pos (mul_pos zero_lt_one (by exact_mod_cast hh))
      (by exact_mod_cast hq q.val q.property)) (by exact_mod_cast hd d)
  have hn : ¬(site j = site i + (SignedStep.mk true (tuple d) q).displacement h ∧
      gate d (site i) (site j)) := by omega
  exact if_neg hn

/-- Paper: as:graph (Lemma E.9), the physical complex matrix has the exact signed-step entries. -/
theorem physicalPhaseMatrix_entry (site : V → ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (h : ℕ) (gate : D → ℤ → ℤ → Prop) (weight : SignedStep → ℤ → ℝ)
    (ξ : D → ℕ → ℂ) (x y : D × V) :
    physicalPhaseMatrix (fun x : D × V => (x.1, site x.2)) Q tuple h gate weight
      (edgePhase Q ξ) x y =
      if x.1 ≠ y.1 then ∑ q : Q, ∑ b : Bool,
        if site y.2 = site x.2 + (SignedStep.mk b (tuple y.1) q).displacement h ∧
          gate y.1 (site x.2) (site y.2) then
          edgePhase Q ξ (y.1, q, b) * (weight ⟨b, tuple y.1, q⟩ (site x.2) : ℂ)
        else 0 else 0 := by
  unfold physicalPhaseMatrix shiftMatrix
  rw [Fintype.sum_prod_type, sum_eq_single y.1]
  · rw [Fintype.sum_prod_type]
    by_cases hc : x.1 ≠ y.1
    · rw [if_pos hc]
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro b _
      by_cases he : site y.2 = site x.2 + (SignedStep.mk b (tuple y.1) q).displacement h
      · simp only [integerShiftNext, ← he, ↓reduceIte]
        by_cases hg : gate y.1 (site x.2) (site y.2) <;>
          simp [physicalShiftWeight, integerShiftNext, ← he, hc, hg]
      · simp [integerShiftNext, Ne.symm he, he]
    · rw [if_neg hc]
      apply sum_eq_zero
      intro q _
      apply sum_eq_zero
      intro b _
      simp [physicalShiftWeight, hc]
  · intro d _ hd
    apply sum_eq_zero
    intro e _
    have hn : integerShiftNext Q tuple h (d, e) (x.1, site x.2) ≠ (y.1, site y.2) := by
      intro he
      exact hd (congrArg Prod.fst he)
    simp only [hn, ↓reduceIte]
  · simp

/-- Paper: as:graph (Lemma E.9), forward weights and their adjoints match the two signed steps. -/
theorem hermitianPhaseMatrix_signed_steps (site : V → ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (hgate : ∀ d n m, gate d n m ↔ gate d m n)
    (weight : SignedStep → ℤ → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n)
    (ξ : D → ℕ → ℂ) (d : D) (i j : V) :
    hermitianPhaseMatrix site Q tuple h gate weight ξ d i j =
      ∑ q : Q, ∑ b : Bool,
        if site j = site i + (SignedStep.mk b (tuple d) q).displacement h ∧
          gate d (site i) (site j) then
          edgePhase Q ξ (d, q, b) * (weight ⟨b, tuple d, q⟩ (site i) : ℂ)
        else 0 := by
  change forwardPhaseMatrix site Q tuple h gate weight ξ d i j +
    star (forwardPhaseMatrix site Q tuple h gate weight ξ d j i) = _
  simp only [forwardPhaseMatrix, star_sum]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  have hd : (SignedStep.mk false (tuple d) q).displacement h =
      -(SignedStep.mk true (tuple d) q).displacement h := by
    simp [SignedStep.displacement]
  have hequiv :
      (site i = site j + (SignedStep.mk true (tuple d) q).displacement h ∧ gate d (site j) (site i)) ↔
      (site j = site i + (SignedStep.mk false (tuple d) q).displacement h ∧ gate d (site i) (site j)) := by
    rw [hd, hgate d (site j) (site i)]
    constructor <;> rintro ⟨he, hg⟩ <;> exact ⟨by omega, hg⟩
  have hback :
      star (if site i = site j + (SignedStep.mk true (tuple d) q).displacement h ∧
          gate d (site j) (site i) then
        ξ d q * (weight ⟨true, tuple d, q⟩ (site j) : ℂ) else 0) =
      if site j = site i + (SignedStep.mk false (tuple d) q).displacement h ∧
          gate d (site i) (site j) then
        star (ξ d q) * (weight ⟨false, tuple d, q⟩ (site i) : ℂ) else 0 := by
    by_cases hb : site j = site i + (SignedStep.mk false (tuple d) q).displacement h ∧
        gate d (site i) (site j)
    · have ha := hequiv.mpr hb
      have hw := hflip ⟨true, tuple d, q⟩ (site j)
      change weight ⟨false, tuple d, q⟩
        (site j + (SignedStep.mk true (tuple d) q).displacement h) =
          weight ⟨true, tuple d, q⟩ (site j) at hw
      rw [← ha.1] at hw
      rw [if_pos ha, if_pos hb, star_mul, hw]
      simp only [Complex.star_def, Complex.conj_ofReal]
      ring
    · have ha : ¬(site i = site j + (SignedStep.mk true (tuple d) q).displacement h ∧
        gate d (site j) (site i)) := fun ha => hb (hequiv.mp ha)
      simp only [ha, hb, ite_false, star_zero]
  rw [hback, Fintype.sum_bool]
  simp only [edgePhase, Bool.false_eq_true, ↓reduceIte]

/-- Paper: as:graph (Lemma E.9), exact equality with the literal nonbacktracking matrix `H`. -/
theorem blockPhaseMatrix_eq_physical (site : V → ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (hgate : ∀ d n m, gate d n m ↔ gate d m n)
    (weight : SignedStep → ℤ → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n)
    (ξ : D → ℕ → ℂ) :
    blockPhaseMatrix (hermitianPhaseMatrix site Q tuple h gate weight ξ) =
      physicalPhaseMatrix (fun x : D × V => (x.1, site x.2)) Q tuple h gate weight
        (edgePhase Q ξ) := by
  ext x y
  rw [physicalPhaseMatrix_entry]
  unfold blockPhaseMatrix
  split_ifs
  · exact hermitianPhaseMatrix_signed_steps site Q tuple h gate hgate weight hflip ξ y.1 x.2 y.2
  · rfl

#check @physicalPhaseMatrix_entry
#print axioms physicalPhaseMatrix_entry
#check @hermitianPhaseMatrix_signed_steps
#print axioms hermitianPhaseMatrix_signed_steps
#check @blockPhaseMatrix_eq_physical
#print axioms blockPhaseMatrix_eq_physical

#check @edgePhase
#print axioms edgePhase
#check @norm_edgePhase_le_one
#print axioms norm_edgePhase_le_one
#check @forwardPhaseMatrix
#print axioms forwardPhaseMatrix
#check @hermitianPhaseMatrix
#print axioms hermitianPhaseMatrix
#check @blockPhaseMatrix
#print axioms blockPhaseMatrix
#check @forwardPhaseMatrix_eq_zero_of_le
#print axioms forwardPhaseMatrix_eq_zero_of_le
end LambertDigits.Correlation.Construction.ComplexGraph
