/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualWordBoolean

namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- Paper: as:graph (Lemma E.9), a numerical predicate on the complete padding availability state. -/
noncomputable def paddingMaskExtra (Qp : Finset ℕ) (L : ℝ)
    (mask : ℕ → (Qp → Bool) → Prop) (d : ℕ) (n : ℤ) : Prop :=
  actualPaddingDegreeCut Qp L n ∧ mask d (fun p => decide ((p.val : ℤ) ∣ n))

/-- Paper: as:graph (Lemma E.9), reconstruction of the availability bits from an exact state. -/
noncomputable def paddingBitsOfState {m : ℕ} {Qp : Finset ℕ}
    (e : Fin m ≃ Qp) (S : Finset (Fin m)) : Qp → Bool :=
  fun p => decide (e.symm p ∈ S)

/-- Paper: as:graph (Lemma E.9), the state decoder returns the literal divisibility bits. -/
theorem paddingBitsOfState_active {m : ℕ} (Qp : Finset ℕ) (e : Fin m ≃ Qp) (n : ℤ) :
    paddingBitsOfState e (paddingActiveState Qp e n) =
      fun p => decide ((p.val : ℤ) ∣ n) := by
  funext p
  simp [paddingBitsOfState, paddingActiveState, activeState]

/-- Paper: as:graph (Lemma E.9), extra endpoint tests factor from a directed edge exactly. -/
theorem directedIntegerEdge_extraMask (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra mask : ℤ → Prop) (h d q : ℕ) (n m : ℤ) :
    directedIntegerEdge Q u eligible g center L K (fun z => extra z ∧ mask z) h d q n m =
      if mask n ∧ mask m then directedIntegerEdge Q u eligible g center L K extra h d q n m else 0 := by
  by_cases hn : mask n <;> by_cases hm : mask m <;>
    simp [directedIntegerEdge, integerEdgeKeep, hn, hm, and_assoc]

/-- Paper: as:graph (Lemma E.9), the same endpoint factorization holds in both orientations. -/
theorem signedIntegerWeight_extraMask (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra mask : ℤ → Prop) (h : ℕ) (t : SignedStep) (n : ℤ) :
    signedIntegerWeight Q u eligible g center L K (fun z => extra z ∧ mask z) h t n =
      if mask n ∧ mask (n + t.displacement h) then
        signedIntegerWeight Q u eligible g center L K extra h t n else 0 := by
  unfold signedIntegerWeight
  cases ht : t.forward <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · rw [directedIntegerEdge_extraMask]
    simp only [and_comm]
  · exact directedIntegerEdge_extraMask Q u eligible g center L K extra mask h t.tuple t.padding _ _

/-- Paper: as:graph (Lemma E.9), extra padding tests preserve the signed witness deletion. -/
theorem maskedSignedIntegerWeight_extraMask (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ) (L K : ℝ)
    (extra mask : ℕ → ℤ → Prop) (h : ℕ) (keep : ℤ → Prop) (t : SignedStep) (n : ℤ) :
    maskedSignedIntegerWeight Q u eligible g center L K (fun d z => extra d z ∧ mask d z)
      h keep t n =
      if mask t.tuple n ∧ mask t.tuple (n + t.displacement h) then
        maskedSignedIntegerWeight Q u eligible g center L K extra h keep t n else 0 := by
  unfold maskedSignedIntegerWeight
  rw [signedIntegerWeight_extraMask]
  split_ifs <;> simp

/-- Paper: as:graph (Lemma E.9), exact state predicate on both endpoints of every numerical step. -/
noncomputable def wordPaddingMask {R m : ℕ} {Qp : Finset ℕ}
    (e : Fin m ≃ Qp) (mask : ℕ → (Qp → Bool) → Prop) (step : Fin R → SignedStep)
    (S : Fin (R + 1) → Finset (Fin m)) : Prop :=
  ∀ i : Fin R, mask (step i).tuple (paddingBitsOfState e (S i.castSucc)) ∧
    mask (step i).tuple (paddingBitsOfState e (S i.succ))

/-- Paper: as:graph (Lemma E.9), exact multiplication of all endpoint masks before taking expectations. -/
theorem scalarWalkProduct_extraMask {R : ℕ}
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ) (L K : ℝ)
    (extra mask : ℕ → ℤ → Prop) (h : ℕ) (keep : ℤ → Prop)
    (step : Fin R → SignedStep) (n : ℤ) :
    scalarWalkProduct h
      (maskedSignedIntegerWeight Q u eligible g center L K
        (fun d z => extra d z ∧ mask d z) h keep) n (List.ofFn step) =
      if ∀ i : Fin R, mask (step i).tuple (wordVertexSite h step n i.castSucc) ∧
          mask (step i).tuple (wordVertexSite h step n i.succ) then
        scalarWalkProduct h (maskedSignedIntegerWeight Q u eligible g center L K extra h keep)
          n (List.ofFn step) else 0 := by
  rw [scalarWalkProduct_ofFn, scalarWalkProduct_ofFn]
  change (∏ i : Fin R, maskedSignedIntegerWeight Q u eligible g center L K
      (fun d z => extra d z ∧ mask d z) h keep (step i) (wordVertexSite h step n i.castSucc)) = _
  simp_rw [maskedSignedIntegerWeight_extraMask, ← wordVertexSite_step]
  by_cases hm : ∀ i : Fin R, mask (step i).tuple (wordVertexSite h step n i.castSucc) ∧
      mask (step i).tuple (wordVertexSite h step n i.succ)
  · rw [ite_eq_left hm]
    apply prod_congr rfl
    intro i _
    rw [ite_eq_left (hm i)]
    rfl
  · rw [if_neg hm]
    obtain ⟨i, hi⟩ := not_forall.mp hm
    exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- Paper: as:graph (Lemma E.9), the extra cut is a numerical mask of the original coefficient table. -/
noncomputable def maskedWordCoefficient {R J m : ℕ}
    (Qp Q : Finset ℕ) (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → ℕ)
    (mask : ℕ → (Qp → Bool) → Prop)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J)) : ℝ :=
  if wordPaddingMask e mask step S then actualWordCoefficient Qp Q e eligible L K step p S bits else 0

/-- Paper: as:graph (Lemma E.9), arbitrary full-state padding cuts do not increase the coefficient budget. -/
theorem maskedWordCoefficient_budget {R J m : ℕ}
    (Qp Q : Finset ℕ) (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → ℕ)
    (mask : ℕ → (Qp → Bool) → Prop)
    (hp : ∀ i j, (p i j).Prime) (hL : 4800 ≤ L) (hR : (R : ℝ) ≤ 4 * L)
    (hdeg : ∀ i, ((step i).padding.primeFactors.card : ℝ) ≤ 100 * Real.log L)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J)) :
    |maskedWordCoefficient Qp Q e eligible L K step p mask S bits| ≤ Real.exp (L ^ 4) := by
  unfold maskedWordCoefficient
  split_ifs
  · exact actualWordCoefficient_budget Qp Q e eligible L K step p hp hL hR hdeg S bits
  · simpa only [abs_zero] using (Real.exp_pos (L ^ 4)).le

#print axioms paddingBitsOfState_active
#print axioms directedIntegerEdge_extraMask
#print axioms signedIntegerWeight_extraMask
#print axioms maskedSignedIntegerWeight_extraMask
#print axioms scalarWalkProduct_extraMask
#print axioms maskedWordCoefficient_budget

end LambertDigits.Correlation.Construction
