/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ComplexResidueTrace
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.UniformTrace.ActualMatrixTrace

/-! # The uniform complex product-law graph moment

The universal column estimates are reused without changing their signed
word integrands. The new phase coefficients are removed only outside the
word expectations. Their value set and cardinality never enter a bound.
-/
noncomputable section
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical
namespace LambertDigits.Correlation.Construction.ComplexGraph

/-- Paper: as:graph (Lemma E.9), the complex moment follows from the unchanged real column bounds. -/
theorem matrix_residue_trace_of_column_bounds {h J M B k : ℕ} {P : Fin J → Finset ℕ}
    {V : Type*} [Fintype V] [DecidableEq V]
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (hP : ∀ j, P j ⊆ data.P) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (s budget : ℕ) (hk : 0 < 2 * k) (hbudget : 2 * k ≤ budget)
    (embed : V → ((j : Fin J) → P j) × ℤ) (hinj : Function.Injective embed)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K T : ℝ) (extra : ℕ → ℤ → Prop)
    (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ data.Q)
    (hg : ∀ n, g n ≠ 0)
    (hgdep : ∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
      (extra d n ↔ extra d m))
    (hallowed : ∀ d q, eligible d q → (d, q) ∈ data.pairs)
    (ζ : ((j : Fin J) → P j) × (Q × Bool) → ℂ) (hζ : ∀ e, ‖ζ e‖ ≤ 1)
    (hT : 0 ≤ T)
    (hdim : (Fintype.card V : ℝ) * (2 : ℝ) ^ (2 * k) ≤ Real.exp (108 * L))
    (hcolumn : ∀ (x : ((j : Fin J) → P j) × ℤ) (forward : Fin (2 * k) → Bool),
      Real.exp (108 * L) * (∑ a ∈ closedTraceFiber Q
        (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward,
        |prohibitedCenteredAverage data hB s budget
          (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (actualColumnLabel data hP a.1)
          (actualColumnWeight data u eligible g L K extra forward a)|) ≤ T) :
    let tuple := fun d : (j : Fin J) → P j => ∏ j, (d j).val
    let weight := maskedSignedIntegerWeight Q u eligible g (fun d => centeredTuple d.primeFactors)
      L K extra h (fun n => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n)
    (data.residueLaw B hB).average (fun r => matrixHilbertSchmidtSq
      (physicalPhaseMatrix embed Q tuple h gate
        (fun t n => weight t (n + data.residueOrigin r)) ζ ^ k)) ≤ T := by
  dsimp only
  have hb := columnMatrix_residue_trace_le data hB hP hprime hdisjoint s budget hk hbudget
    embed hinj Q u eligible g L K extra gate hsq hpool hg hgdep hextra hallowed ζ hζ
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (108 * L))).mp
  calc
    _ ≤ Real.exp (108 * L) * (∑ i : V, ∑ forward, ∑ a ∈ closedTraceFiber Q
        (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k (embed i)) forward,
        |prohibitedCenteredAverage data hB s budget
          (columnTupleWord a.1 forward (fun j => (a.2 j).val)) (actualColumnLabel data hP a.1)
          (actualColumnWeight data u eligible g L K extra forward a)|) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ ≤ ∑ _i : V, ∑ _forward : Fin (2 * k) → Bool, T := by
      simp only [mul_sum]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro forward _
      simpa only [mul_sum] using hcolumn (embed i) forward
    _ = ((Fintype.card V : ℝ) * (2 : ℝ) ^ (2 * k)) * T := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ Real.exp (108 * L) * T := mul_le_mul_of_nonneg_right hdim hT

/-- Paper: as:graph (Lemma E.9), an absolute graph base and a threshold uniform in the shift and all numerical phases. -/
theorem eventually_actual_matrix_trace_uniform (C W : ℝ)
    (hC : 0 ≤ C) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (h : ℕ), 0 < h →
      (h : ℝ) ≤ L ^ (1 / 100 : ℝ) → ∀ (J M B H Y Qmax Dmax : ℕ)
      (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (_hP : ∀ j, P j ⊆ data.P),
      1 ≤ J → ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      (∀ j, 1 ≤ primeHarmonicMass (P j)) →
      (∀ j, primeHarmonicMass (P j) ≤ 2 * W) →
      (∀ j, primeHarmonicMass (P j) ≤ L ^ (2 : ℕ)) →
      1 ≤ primeHarmonicMass data.P →
      primeHarmonicMass data.P ≤ L ^ (2 : ℕ) → primeHarmonicMass data.Q ≤ L ^ (2 : ℕ) →
      (M : ℝ) ≤ 100 * Real.log L →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      1 ≤ Y → (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (Dmax : ℝ) ≤ Real.exp (2 * L) →
      (∀ dq ∈ data.pairs, dq.2 ≤ Qmax) →
      (∀ w : (j : Fin J) → P j, ∀ j, (∏ l ∈ univ.erase j, (w l).val) ≤ Dmax) →
      (∀ q ∈ Q, Squarefree q) → (∀ q ∈ Q, q.primeFactors ⊆ data.Q) →
      ∀ (u : ℕ → ℝ) (g : ℤ → ℝ) (K : ℝ)
        (eligible : ℕ → ℕ → Prop) (extra : ℕ → ℤ → Prop),
      (∀ q, 0 ≤ u q) → (∀ q, u q ≤ crudePaddingWeight q) →
      (∀ n, 1 ≤ (g n) ^ 2) → 1 ≤ K →
      (∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m) →
      (∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
        (extra d n ↔ extra d m)) →
      ∀ (V : Type) [Fintype V] [DecidableEq V]
        (embed : V → ((j : Fin J) → P j) × ℤ), Function.Injective embed →
      (Fintype.card V : ℝ) ≤ Real.exp (106 * L) →
      ∀ (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop),
      (∀ d q, eligible d q → (d, q) ∈ data.pairs) →
      ∀ (ζ : ((j : Fin J) → P j) × (Q × Bool) → ℂ), (∀ e, ‖ζ e‖ ≤ 1) →
      let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
      let tuple := fun d : (j : Fin J) → P j => ∏ j, (d j).val
      let weight := maskedSignedIntegerWeight Q u eligible g (fun d => centeredTuple d.primeFactors)
        L K extra h (fun n => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n)
      (data.residueLaw B hB).average (fun r => matrixHilbertSchmidtSq
        (physicalPhaseMatrix embed Q tuple h gate
          (fun t n => weight t (n + data.residueOrigin r)) ζ ^ ⌊L⌋₊)) ≤
        (K * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) := by
  filter_upwards [eventually_actual_column_trace_uniform C W hC hW,
    eventually_ge_atTop (2 : ℝ)] with L hcolumn hL
  intro h hh hshift J M B H Y Qmax Dmax data hB P Q hP hJ hJM hVm hVM hVpoly hmass hPmass hQmass
    hM hprime hdisjoint hlo hhi hY hYexp hH hQmax hDmax hqmax hdmax hsq hpool
    u g K eligible extra hu hub hg hK hgdep hextra V _ _ embed hinj hdim gate hallowed ζ hζ
  dsimp only
  have hkhi : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hk : 0 < ⌊L⌋₊ := by
    have ht := Nat.lt_floor_add_one L
    have hp : (0 : ℝ) < (⌊L⌋₊ : ℝ) := by linarith
    exact_mod_cast hp
  have hgzero (n : ℤ) : g n ≠ 0 := by
    intro he
    have hb := hg n
    rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hb
    linarith
  apply matrix_residue_trace_of_column_bounds data hB hP hprime hdisjoint
    ⌊L ^ (1 / 10 : ℝ)⌋₊
    (2 * ⌊L⌋₊ + ⌊L ^ (1 / 12 : ℝ)⌋₊ * ⌊L ^ (1 / 10 : ℝ)⌋₊)
    (by omega) (by omega) embed hinj Q u eligible g L K _ extra gate hsq hpool
    hgzero hgdep hextra hallowed ζ hζ (by positivity)
    (trace_dimension_allowance L ⌊L⌋₊ (Fintype.card V) (by linarith) hkhi hdim)
  exact hcolumn h hh hshift J M B H Y Qmax Dmax data hB P Q hP hJ hJM hVm hVM hVpoly hmass
    hPmass hQmass hM hprime hdisjoint hlo hhi hY hYexp hH hQmax hDmax hqmax hdmax
    hsq hpool u g K eligible extra hu hub hg hK hgdep hextra V embed gate

#check @matrix_residue_trace_of_column_bounds
#print axioms matrix_residue_trace_of_column_bounds
#check @eventually_actual_matrix_trace_uniform
#print axioms eventually_actual_matrix_trace_uniform
end LambertDigits.Correlation.Construction.ComplexGraph
