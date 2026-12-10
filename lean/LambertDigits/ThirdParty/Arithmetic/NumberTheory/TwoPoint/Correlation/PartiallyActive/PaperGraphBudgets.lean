/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperPrimeGeometry
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PrimeAlphabetSize

/-! # Exact alphabet budgets for the graph moment
-/
noncomputable section
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical
namespace LambertDigits.Correlation.Construction.ComplexGraph

/-- Paper: as:graph (Lemma E.9), the literal finite alphabet fits the comparison error budget. -/
theorem boundedPaddingDivisor_real_upper (L : ℝ) (hL : 1 ≤ L)
    (q : ℕ) (hq : q ∈ boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100 * Real.log L⌋₊) :
    (q : ℝ) ≤ Real.exp (100 * L ^ 2) := by
  have hr := (mem_filter.mp hq).1
  have hsq := retainedPrimeDivisor_squarefree (truncatedPaddingSupply L)
    (fun _ hp => truncatedPaddingSupply_prime hp) hr
  have hpool := retainedPrimeDivisor_factors (truncatedPaddingSupply L)
    (fun _ hp => truncatedPaddingSupply_prime hp) hr
  have hdeg : (q.primeFactors.card : ℝ) ≤ 100 * Real.log L :=
    (show (q.primeFactors.card : ℝ) ≤ (⌊100 * Real.log L⌋₊ : ℝ) by
      exact_mod_cast (mem_filter.mp hq).2).trans
        (Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg hL)))
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc
    _ = ∏ p ∈ q.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    _ ≤ ∏ _p ∈ q.primeFactors, Real.exp L :=
      prod_le_prod₀ (fun p _ => Nat.cast_nonneg p)
        (fun p hp => truncatedPaddingSupply_upper (hpool hp))
    _ = Real.exp ((q.primeFactors.card : ℝ) * L) := by
      rw [prod_const, Real.exp_nat_mul]
    _ ≤ _ := by apply Real.exp_le_exp.mpr; nlinarith

/-- Paper: as:graph (Lemma E.9), the literal finite alphabet fits the comparison error budget. -/
theorem boundedPaddingDivisors_card (L : ℝ) (hL : 1 ≤ L) :
    ((boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100 * Real.log L⌋₊).card : ℝ) ≤
      Real.exp (100 * L ^ 2) := by
  let Q := boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100 * Real.log L⌋₊
  let N := ⌊Real.exp (100 * L ^ 2)⌋₊
  have hp (q : Q) : 0 < q.val := retainedPrimeDivisor_pos (truncatedPaddingSupply L)
    (fun _ hp => truncatedPaddingSupply_prime hp) (mem_filter.mp q.property).1
  have hq (q : Q) : q.val ≤ N :=
    (Nat.le_floor_iff (Real.exp_pos _).le).mpr (boundedPaddingDivisor_real_upper L hL _ q.property)
  let f : Q → Fin N := fun q => ⟨q.val - 1, by have := hp q; have := hq q; omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have he : a.val - 1 = b.val - 1 := congrArg Fin.val hab
    have ha := hp a
    have hb := hp b
    omega
  have hc : Q.card ≤ N := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
  exact (show (Q.card : ℝ) ≤ N by exact_mod_cast hc).trans (Nat.floor_le (Real.exp_pos _).le)

/-- Paper: as:graph (Lemma E.9), the literal finite alphabet fits the comparison error budget. -/
theorem actual_prime_alphabet_size (W L : ℝ) (hW : 1 ≤ W) (hL : 4800 ≤ L) :
    let J := primeSupplyCount W L
    let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
    let Q := boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100 * Real.log L⌋₊
    (Fintype.card (((j : Fin J) → P j) × (Q × Bool)) : ℝ) ≤ Real.exp (L ^ 4) := by
  dsimp only
  let J := primeSupplyCount W L
  let A := L ^ (199 / 200 : ℝ)
  let P := paperCenteredPrimeBands A W J
  have hA : 0 < A := Real.rpow_pos_of_pos (by linarith) _
  have hend : primeSupplyEndpoint A W J ≤ L := primeSupplyScale_endpoint W L (by linarith) (by linarith)
  have hd : Fintype.card ((j : Fin J) → P j) ≤ ⌊Real.exp (2 * L)⌋₊ := by
    apply primeTuple_card_le P (paperCenteredPrimeBands_prime A W J)
      (paperCenteredPrimeBands_disjoint A W J hA.le (by linarith))
    intro d
    exact paperPrimeTupleUpper hA hW hend d
  have hd' : (Fintype.card ((j : Fin J) → P j) : ℝ) ≤ Real.exp (2 * L) :=
    (show (Fintype.card ((j : Fin J) → P j) : ℝ) ≤ (⌊Real.exp (2 * L)⌋₊ : ℝ) by exact_mod_cast hd).trans
      (Nat.floor_le (Real.exp_pos _).le)
  have hq := boundedPaddingDivisors_card L (by linarith)
  have htwo : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ Real.exp (2 * L) * (Real.exp (100 * L ^ 2) * Real.exp L) := by gcongr
    _ = Real.exp (100 * L ^ 2 + 3 * L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hL2 : 103 ≤ L ^ 2 := by nlinarith
      nlinarith [mul_nonneg (show 0 ≤ L ^ 2 - 103 by linarith) (sq_nonneg L)]

#check @boundedPaddingDivisor_real_upper
#print axioms boundedPaddingDivisor_real_upper
#check @boundedPaddingDivisors_card
#print axioms boundedPaddingDivisors_card
#check @actual_prime_alphabet_size
#print axioms actual_prime_alphabet_size
end LambertDigits.Correlation.Construction.ComplexGraph
