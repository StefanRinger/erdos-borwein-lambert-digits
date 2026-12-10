import LambertDigits.Foundations.Analytic.FreeDeletionPrimeCost

/-! # The given free rare circuit with the actual divisor test

The circuit describes the arbitrary deleted set through residue literals.
It is not replaced by a prohibited-word circuit. The cost is compared
before it is enlarged to the unrestricted positive row.
-/
noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:deletion, the original arbitrary depth-six
rare deletion is conjoined with the squarefree padding divisor test.
-/
theorem freeDeletionActualCostSampling :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B ninput : ℕ) (data : ProhibitedPrimeFamily h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (literal₀ : Fin ninput → ↥(data.P ∪ data.Q) × ℤ)
        (c₀ : AC0Circuit ninput), c₀.depth ≤ 6 → (c₀.size : ℝ) ≤ Real.exp (L ^ 3) →
      ∀ (bad : ℤ → Prop),
      (∀ n, c₀.eval (fun i => decide (((literal₀ i).1.val : ℤ) ∣ n + (literal₀ i).2)) =
        true ↔ bad n) →
      ∀ (S : Finset ℕ), S ⊆ data.P ∪ data.Q → (S.card : ℝ) ≤ L ^ 2 →
      ∀ (q : ℕ), q ∈ retainedPrimeDivisors data.Q →
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L →
      ∀ (site a : ℤ) (N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun n : ℤ => actualPaddingCoefficient q * positivePrimeWeight S (n + site) *
        if (q : ℤ) ∣ n + site ∧ bad (n + site) then 1 else 0
      |uniformAverage (fun x : Fin N => F (a + x.val)) -
        (data.residueLaw B hB).average (fun x => F (data.residueOrigin x))| ≤
          Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := freeDeletionPositivePrimeCostSampling
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (4800 : ℝ)] with L hb hL
  intro h J M B ninput data hB hpool hBL literal₀ c₀ hc₀ hsize₀ bad₀ hbad₀
    S hS hSL q hq hqdegree site a N hN
  let U := data.P ∪ data.Q
  let I := Fin ninput ⊕ Fin (Fintype.card U)
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let cindex : Fin ninput → Fin (Fintype.card I) := fun i => e (Sum.inl i)
  let uindex : Fin (Fintype.card U) → Fin (Fintype.card I) := fun i => e (Sum.inr i)
  let literal : Fin (Fintype.card I) → U × ℤ := fun i =>
    Sum.elim (fun j => ((literal₀ j).1, site + (literal₀ j).2))
      (fun j => ((Fintype.equivFin U).symm j, site)) (e.symm i)
  let index : Fin (Fintype.card S) → Fin (Fintype.card I) :=
    fun i => uindex (primeSubsetIndex U S hS i)
  let qindex : Fin (Fintype.card q.primeFactors) → Fin (Fintype.card I) :=
    fun i => uindex (primeSubsetIndex U q.primeFactors
      ((retainedPrimeDivisor_factors data.Q data.primeQ hq).trans subset_union_right) i)
  let c := prohibitedCostCircuit c₀ cindex qindex
  let bad := fun n : ℤ => (q : ℤ) ∣ n + site ∧ bad₀ (n + site)
  have hindex (i : Fin (Fintype.card S)) :
      (literal (index i)).1.val = ((Fintype.equivFin S).symm i).val ∧
        (literal (index i)).2 = site := by
    simp only [literal, index, uindex, Equiv.symm_apply_apply, Sum.elim_inr]
    exact ⟨primeSubsetIndex_value U S hS i, trivial⟩
  have hbad (n0 : ℤ) : c.eval
      (fun i => decide (((literal i).1.val : ℤ) ∣ n0 + (literal i).2)) = true ↔ bad n0 := by
    rw [prohibitedCostCircuit_eval]
    have hqbits : (∀ i, decide (((literal (qindex i)).1.val : ℤ) ∣
        n0 + (literal (qindex i)).2) = true) ↔ (q : ℤ) ∣ n0 + site := by
      simpa only [literal, qindex, uindex, Equiv.symm_apply_apply, Sum.elim_inr,
        primeSiteBits] using
        prime_divisor_all_bits U data.Q subset_union_right data.primeQ q hq (n0 + site)
    have hcbits : (fun i => decide (((literal (cindex i)).1.val : ℤ) ∣
        n0 + (literal (cindex i)).2)) =
        (fun i => decide (((literal₀ i).1.val : ℤ) ∣ (n0 + site) + (literal₀ i).2)) := by
      simp only [literal, cindex, Equiv.symm_apply_apply, Sum.elim_inl, add_assoc]
    rw [hqbits, hcbits, hbad₀]
  have hsize : (c.size : ℝ) ≤ Real.exp (L ^ 4) := by
    apply freeDeletionCostCircuitSize c₀ cindex qindex L hL
    · simpa only [Fintype.card_coe] using hqdegree
    · exact hsize₀
  have hc : c.depth ≤ 19 :=
    (freeDeletionCostCircuitDepth c₀ cindex qindex hc₀).trans (by omega)
  have hh := hb h J M B data hB hpool hBL S hS hSL q.primeFactors.card
    (Fintype.card I) hqdegree literal index site hindex c hc hsize bad hbad a N hN
  simpa [actualPaddingCoefficient, bad] using hh

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.freeDeletionActualCostSampling
