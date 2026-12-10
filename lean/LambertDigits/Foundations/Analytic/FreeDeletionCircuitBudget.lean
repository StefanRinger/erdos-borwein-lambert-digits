import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.WeightedWordBudget
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.ProhibitedCostComparison

/-! # Circuit budgets for an arbitrary residue deletion

The original state expansion is retained. The free deletion circuit may
already have the full printed size exp(L^3); adjoining the divisor tests
therefore uses exp(L^4) before the final exp(L^6) sampling budget.
-/
noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:deletion, adding the actual divisor test
to a free depth-six residue deletion costs one circuit level.
-/
theorem freeDeletionCostCircuitDepth {n m t : ℕ} (c : AC0Circuit n)
    (index : Fin n → Fin m) (qindex : Fin t → Fin m) (hc : c.depth ≤ 6) :
    (prohibitedCostCircuit c index qindex).depth ≤ 7 := by
  apply AC0Circuit.conjunction_depth
  intro b
  cases b
  · exact (AC0Circuit.relabel_depth _ _).trans
      ((degreeSubsetCircuit_depth _).trans (by omega))
  · exact (AC0Circuit.relabel_depth _ _).trans hc

/-- Paper: as:deletion, the free circuit is allowed the
entire printed exp(L^3) size before the divisor conjunction.
-/
theorem freeDeletionCostCircuitSize {n m t : ℕ} (c : AC0Circuit n)
    (index : Fin n → Fin m) (qindex : Fin t → Fin m) (L : ℝ)
    (hL : 4800 ≤ L) (ht : (t : ℝ) ≤ 100 * Real.log L)
    (hc : (c.size : ℝ) ≤ Real.exp (L ^ 3)) :
    ((prohibitedCostCircuit c index qindex).size : ℝ) ≤ Real.exp (L ^ 4) := by
  have hL1 : 1 ≤ L := by linarith
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hraw : ((prohibitedCostCircuit c index qindex).size : ℝ) ≤ 2 + t + c.size := by
    exact_mod_cast prohibitedCostCircuit_size c index qindex
  have hsmall : 2 + (t : ℝ) ≤ Real.exp (L ^ 3) := by
    have he := Real.add_one_le_exp (L ^ 3)
    nlinarith [sq_nonneg (L - 101)]
  calc
    _ ≤ 2 * Real.exp (L ^ 3) := by linarith
    _ ≤ Real.exp (1 + L ^ 3) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have h3 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
      have hmul := mul_nonneg (pow_nonneg (by linarith : 0 ≤ L) 3)
        (show 0 ≤ L - 2 by linarith)
      nlinarith)

/-- Paper: as:deletion, exact-state expansion preserves
the printed sampling size budget even for an exp(L^4) residual circuit.
-/
theorem freeDeletionStateCircuitSize {R n t m : ℕ} (L : ℝ)
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m)
    (hL : 8 ≤ L) (hn : (n : ℝ) ≤ Real.exp L) (hR : (R : ℝ) ≤ 4 * L)
    (ht : (t : ℝ) ≤ L ^ 2) (hc : (c.size : ℝ) ≤ Real.exp (L ^ 4)) :
    ((weightedStateCircuit qindex pindex S bits c).size : ℝ) ≤ Real.exp (L ^ 6) := by
  rw [weightedStateCircuit_size]
  push_cast
  have hLp : 0 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hEL : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hE1 : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp_iff.mpr hLp
  have hE8 : (8 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hR' : (R : ℝ) * (1 + n) ≤ Real.exp (3 * L) := by
    calc
      _ ≤ (4 * L) * (2 * Real.exp L) :=
        mul_le_mul hR (by linarith) (by positivity) (by positivity)
      _ ≤ 8 * (Real.exp L * Real.exp L) := by nlinarith [Real.exp_pos L]
      _ ≤ Real.exp L * (Real.exp L * Real.exp L) :=
        mul_le_mul_of_nonneg_right hE8 (by positivity)
      _ = Real.exp (3 * L) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hL3 : 3 * L ≤ L ^ 3 := by nlinarith
  have hL4 : 3 * L ≤ L ^ 4 := hL3.trans
    (pow_le_pow_right₀ hL1 (by norm_num : (3 : ℕ) ≤ 4))
  have hE4 : Real.exp (3 * L) ≤ Real.exp (L ^ 4) := Real.exp_le_exp.mpr hL4
  have ht' : (t : ℝ) ≤ Real.exp (L ^ 4) := by
    calc
      _ ≤ L ^ 2 := ht
      _ ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
      _ ≤ Real.exp (L ^ 4) := by linarith [Real.add_one_le_exp (L ^ 4)]
  have hfour : (4 : ℝ) ≤ Real.exp (L ^ 4) := by
    have hLle : L ≤ L ^ 4 := by
      simpa only [pow_one] using pow_le_pow_right₀ hL1 (by norm_num : (1 : ℕ) ≤ 4)
    linarith [(Real.exp_le_exp.mpr hLle : Real.exp L ≤ Real.exp (L ^ 4))]
  have h46 : 2 * L ^ 4 ≤ L ^ 6 := by
    calc
      _ ≤ L ^ 2 * L ^ 4 := mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hLp _)
      _ = _ := by ring
  calc
    _ ≤ 4 * Real.exp (L ^ 4) := by linarith [hR'.trans hE4]
    _ ≤ Real.exp (L ^ 4) * Real.exp (L ^ 4) :=
      mul_le_mul_of_nonneg_right hfour (by positivity)
    _ = Real.exp (2 * L ^ 4) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr h46

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.freeDeletionCostCircuitDepth
#print axioms LambertDigits.Foundations.Analytic.freeDeletionCostCircuitSize
#print axioms LambertDigits.Foundations.Analytic.freeDeletionStateCircuitSize
