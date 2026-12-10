/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ComplexGraphMoment
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PhysicalMatrixComparison
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.ColumnMatrixTrace

/-! # Phase-uniform comparison with the actual signed residue words -/
noncomputable section
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical
namespace LambertDigits.Correlation.Construction.ComplexGraph

variable {D V : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]

/-- Paper: as:graph (Lemma E.9), physical complex shift matrix with numerical edge phases. -/
def physicalPhaseMatrix (embed : V → D × ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (h : ℕ) (gate : D → ℤ → ℤ → Prop) (weight : SignedStep → ℤ → ℝ)
    (ζ : D × (Q × Bool) → ℂ) : Matrix V V ℂ :=
  shiftMatrix embed (integerShiftNext Q tuple h)
    (fun e x => ζ e * (physicalShiftWeight Q tuple h gate weight e x : ℂ))

/-- Paper: as:graph (Lemma E.9), the complex moment is bounded by the original signed residue words. -/
theorem physicalResidueMatrix_moment_le {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (embed : V → D × ℤ) (hinj : Function.Injective embed)
    (Q : Finset ℕ) (tuple : D → ℕ) (gate : D → ℤ → ℤ → Prop)
    (weight : SignedStep → ℤ → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n) (k : ℕ)
    (hperiod : ∀ (a b : Fin k → D × (Q × Bool)),
      ∀ t ∈ integerClosedWordCode Q tuple (a, b), ∀ n m : ℤ,
        (∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) →
          weight t n = weight t m)
    (ζ : D × (Q × Bool) → ℂ) (hζ : ∀ e, ‖ζ e‖ ≤ 1) :
    (data.residueLaw B hB).average (fun r =>
      matrixHilbertSchmidtSq (physicalPhaseMatrix embed Q tuple h gate
        (fun t n => weight t (n + data.residueOrigin r)) ζ ^ k)) ≤
      ∑ i : V, ∑ a : Fin k → D × (Q × Bool), ∑ b : Fin k → D × (Q × Bool),
        if shiftWordEnd (integerShiftNext Q tuple h) (embed i) a =
          shiftWordEnd (integerShiftNext Q tuple h) (embed i) b ∧
            integerPathMask embed Q tuple h gate (embed i) a ≠ 0 ∧
            integerPathMask embed Q tuple h gate (embed i) b ≠ 0 then
          |(data.residueLaw B hB).average (fun r => scalarWalkProduct h weight
            (data.residueOrigin r) (integerClosedWordCode Q tuple (a, b)))| else 0 := by
  refine (average_shiftMatrix_moment_le_closed_words embed hinj
    (integerShiftNext Q tuple h)
    (fun r => physicalShiftWeight Q tuple h gate (fun t n => weight t (n + data.residueOrigin r)))
    ζ hζ (data.residueLaw B hB) k).trans ?_
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  by_cases hend : shiftWordEnd (integerShiftNext Q tuple h) (embed i) a =
      shiftWordEnd (integerShiftNext Q tuple h) (embed i) b
  · by_cases ha : integerPathMask embed Q tuple h gate (embed i) a = 0
    · simp only [shiftClosedWeight, hend, ite_true, physicalShiftWord_product, ha,
        zero_mul, ne_eq, not_true_eq_false, false_and, and_false, ite_false,
        FiniteLaw.average_const, abs_zero, le_refl]
    · by_cases hb : integerPathMask embed Q tuple h gate (embed i) b = 0
      · simp only [shiftClosedWeight, hend, ite_true, physicalShiftWord_product, hb,
          zero_mul, mul_zero, ne_eq, not_true_eq_false, and_false, ite_false,
          FiniteLaw.average_const, abs_zero, le_refl]
      · simp only [shiftClosedWeight, hend, ha, hb, ne_eq, not_false_eq_true,
          and_self, ite_true]
        exact physicalClosedPair_average_abs_le data hB embed Q tuple gate weight hflip
            (embed i) a b hend (hperiod a b)
  · simp [shiftClosedWeight, hend]

/-- Paper: as:graph (Lemma E.9), the complex moment uses the unchanged literal column catalog. -/
theorem columnMatrix_residue_trace_le {h J M B k : ℕ} {P : Fin J → Finset ℕ}
    {V : Type*} [Fintype V] [DecidableEq V]
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (hP : ∀ j, P j ⊆ data.P) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (s budget : ℕ) (hk : 0 < 2 * k) (hbudget : 2 * k ≤ budget)
    (embed : V → ((j : Fin J) → P j) × ℤ) (hinj : Function.Injective embed)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop)
    (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ data.Q)
    (hg : ∀ n, g n ≠ 0)
    (hgdep : ∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
      (extra d n ↔ extra d m))
    (hallowed : ∀ d q, eligible d q → (d, q) ∈ data.pairs)
    (ζ : ((j : Fin J) → P j) × (Q × Bool) → ℂ) (hζ : ∀ e, ‖ζ e‖ ≤ 1) :
    let tuple := fun d : (j : Fin J) → P j => ∏ j, (d j).val
    let weight := maskedSignedIntegerWeight Q u eligible g (fun d => centeredTuple d.primeFactors)
      L K extra h (fun n => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n)
    (data.residueLaw B hB).average (fun r => matrixHilbertSchmidtSq
      (physicalPhaseMatrix embed Q tuple h gate
        (fun t n => weight t (n + data.residueOrigin r)) ζ ^ k)) ≤
      ∑ i : V, ∑ forward, ∑ a ∈ closedTraceFiber Q
        (actualClosedPairCatalog embed Q tuple h gate data.pairs k (embed i)) forward,
        |prohibitedCenteredAverage data hB s budget
          (columnTupleWord a.1 forward (fun j => (a.2 j).val)) (actualColumnLabel data hP a.1)
          (data.residueValue (fun n => scalarWalkProduct h
            (retainedEdgeDeparture Q u (fun t => eligible t.tuple) g L K
              (fun t => extra t.tuple) h) n (columnTupleWord a.1 forward (fun j => (a.2 j).val))))| := by
  dsimp only
  let tuple := fun d : (j : Fin J) → P j => ∏ j, (d j).val
  let weight := maskedSignedIntegerWeight Q u eligible g (fun d => centeredTuple d.primeFactors)
    L K extra h (fun n => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n)
  let F (i : V) := actualClosedPairCatalog embed Q tuple h gate data.pairs k (embed i)
  have hbound := physicalResidueMatrix_moment_le data hB embed hinj Q tuple gate weight
    (maskedSignedIntegerWeight_flip Q u eligible g _ L K extra h _) k
    (fun a b t ht n m hnm => primeClosedPair_residue_congr data hB hP hprime hdisjoint
      s Q u eligible g L K extra hsq hpool hgdep hextra a b t ht n m hnm) ζ hζ
  refine hbound.trans_eq ?_
  apply sum_congr rfl
  intro i _
  trans (∑ a : Fin k → ((j : Fin J) → P j) × (Q × Bool),
    ∑ b : Fin k → ((j : Fin J) → P j) × (Q × Bool),
    if closedPairNumericalTest embed Q tuple h gate (embed i) (a, b) then
      |(data.residueLaw B hB).average (fun r => scalarWalkProduct h weight
        (data.residueOrigin r) (integerClosedWordCode Q tuple (a, b)))| else 0)
  · apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    unfold closedPairNumericalTest
    split_ifs <;> rfl
  rw [actualClosedPairCatalog_sum data hB embed Q tuple gate weight
    (maskedSignedIntegerWeight_pairs Q u eligible g _ L K extra h _ data.pairs hallowed)]
  let term (forward : Fin (2 * k) → Bool)
      (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) :=
    |(data.residueLaw B hB).average (fun r => scalarWalkProduct h weight
      (data.residueOrigin r) (columnTupleWord a.1 forward (fun j => (a.2 j).val)))|
  calc
    _ = ∑ p ∈ F i, term (closedTraceEncoding Q p).1 (closedTraceEncoding Q p).2 := by
      apply sum_congr rfl
      intro p _
      simp only [term, closedTraceEncoding_word]
      rfl
    _ = ∑ forward, ∑ a ∈ closedTraceFiber Q (F i) forward, term forward a :=
      sum_closedTraceFiber Q hprime hdisjoint (F i) term
    _ = _ := by
      apply sum_congr rfl
      intro forward _
      apply sum_congr rfl
      intro a ha
      obtain ⟨p, hp, hword⟩ := closedTraceFiber_word Q (F i) forward a ha
      have hc : wordDisplacement h (columnTupleWord a.1 forward (fun j => (a.2 j).val)) = 0 := by
        rw [hword]
        exact actualClosedPairCatalog_closed embed Q tuple gate data.pairs (embed i) p hp
      dsimp only [term]
      apply congrArg abs
      exact maskedClosedWord_residue_average data hB a.1 forward (fun j => (a.2 j).val)
        hprime hdisjoint (actualColumnLabel data hP a.1) (fun _ _ => rfl)
        s budget hk hbudget hc Q u eligible g L K extra hg

#check @columnMatrix_residue_trace_le
#print axioms columnMatrix_residue_trace_le

/-- Paper: as:graph (Lemma E.9), the same fixed phases work for arbitrary integer/product origin laws. -/
theorem physicalMatrix_moment_comparison {D V α β : Type*}
    [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype α] [Fintype β]
    (embed : V → D × ℤ) (hinj : Function.Injective embed)
    (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (weight : SignedStep → ℤ → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n)
    (μ : FiniteLaw α) (ν : FiniteLaw β) (origin : α → ℤ) (origin' : β → ℤ)
    (k : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (ζ : D × (Q × Bool) → ℂ) (hζ : ∀ e, ‖ζ e‖ ≤ 1)
    (hcompare : ∀ (i : V) (a b : Fin k → D × (Q × Bool)),
      shiftWordEnd (integerShiftNext Q tuple h) (embed i) a =
        shiftWordEnd (integerShiftNext Q tuple h) (embed i) b →
      |μ.average (fun x => scalarWalkProduct h weight ((embed i).2 + origin x)
          (integerClosedWordCode Q tuple (a, b))) -
        ν.average (fun x => scalarWalkProduct h weight ((embed i).2 + origin' x)
          (integerClosedWordCode Q tuple (a, b)))| ≤ ε) :
    |μ.average (fun x => matrixHilbertSchmidtSq (physicalPhaseMatrix embed Q tuple h gate
        (fun t n => weight t (n + origin x)) ζ ^ k)) -
      ν.average (fun x => matrixHilbertSchmidtSq (physicalPhaseMatrix embed Q tuple h gate
        (fun t n => weight t (n + origin' x)) ζ ^ k))| ≤
      (Fintype.card V : ℝ) * (Fintype.card (D × (Q × Bool)) : ℝ) ^ (2 * k) * ε := by
  apply shiftMatrix_moment_comparison embed hinj (integerShiftNext Q tuple h)
    (fun x => physicalShiftWeight Q tuple h gate (fun t n => weight t (n + origin x)))
    (fun x => physicalShiftWeight Q tuple h gate (fun t n => weight t (n + origin' x)))
    ζ hζ μ ν k ε
  intro i a b
  by_cases hend : shiftWordEnd (integerShiftNext Q tuple h) (embed i) a =
      shiftWordEnd (integerShiftNext Q tuple h) (embed i) b
  · have ha (x : α) : shiftClosedWeight embed (integerShiftNext Q tuple h)
        (physicalShiftWeight Q tuple h gate (fun t n => weight t (n + origin x))) k i a b =
        (integerPathMask embed Q tuple h gate (embed i) a *
          integerPathMask embed Q tuple h gate (embed i) b) *
          scalarWalkProduct h weight ((embed i).2 + origin x) (integerClosedWordCode Q tuple (a, b)) := by
      rw [shiftClosedWeight, ite_eq_left hend]
      exact physicalShiftWord_closed_pair embed Q tuple h gate weight hflip _ _ a b hend
    have hb (x : β) : shiftClosedWeight embed (integerShiftNext Q tuple h)
        (physicalShiftWeight Q tuple h gate (fun t n => weight t (n + origin' x))) k i a b =
        (integerPathMask embed Q tuple h gate (embed i) a *
          integerPathMask embed Q tuple h gate (embed i) b) *
          scalarWalkProduct h weight ((embed i).2 + origin' x) (integerClosedWordCode Q tuple (a, b)) := by
      rw [shiftClosedWeight, ite_eq_left hend]
      exact physicalShiftWord_closed_pair embed Q tuple h gate weight hflip _ _ a b hend
    simp_rw [ha, hb]
    rcases integerPathMask_zero_or_one embed Q tuple h gate (embed i) a with hma | hma <;>
      rcases integerPathMask_zero_or_one embed Q tuple h gate (embed i) b with hmb | hmb
    all_goals simp only [hma, hmb, zero_mul, mul_zero, one_mul, FiniteLaw.average_const,
      sub_self, abs_zero]
    all_goals first | exact hε | exact hcompare i a b hend
  · simpa only [shiftClosedWeight, hend, ite_false, FiniteLaw.average_const, sub_self, abs_zero] using hε

#check @physicalMatrix_moment_comparison
#print axioms physicalMatrix_moment_comparison

#check @physicalPhaseMatrix
#print axioms physicalPhaseMatrix
#check @physicalResidueMatrix_moment_le
#print axioms physicalResidueMatrix_moment_le

end LambertDigits.Correlation.Construction.ComplexGraph
