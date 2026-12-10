/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperGraphProduct
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.GraphOriginScales
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.GraphIntervalPartition

/-! # The literal graph moment on every integer-origin interval -/
noncomputable section
set_option maxHeartbeats 1000000
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical
namespace LambertDigits.Correlation.Construction.ComplexGraph

/-- Paper: as:graph (Lemma E.9), the uniform mean on `N` consecutive integer origins. -/
def graphIntegerMoment (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W) (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ))
    (ξ : ℕ → ℕ → ℂ) (a : ℤ) (N : ℕ) : ℝ :=
  uniformAverage (fun x : Fin N => matrixHilbertSchmidtSq
    (graphMatrix h l b W L η j hh hL hW hshift ξ
      (a + (x.val : ℤ)) (a + (x.val : ℤ)) ^ ⌊L⌋₊))

/-- Paper: as:graph (Lemma E.9), the full integer-origin moment with no fixed origin congruence class. -/
theorem eventually_graphIntegerMoment (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (h l b : ℕ) (hh : 0 < h) (hl : 0 < l)
        (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)) (hlsmall : (l : ℝ) ≤ L ^ (1 / 100 : ℝ))
        (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (j : ℤ) (ξ : ℕ → ℕ → ℂ), (∀ d q, ‖ξ d q‖ ≤ 1) →
      ∀ (a : ℤ) (N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
        graphIntegerMoment h l b W L η j hh hL hW hshift ξ a N ≤ graphMomentBound W L := by
  obtain ⟨A, hA, ht⟩ := eventually_graphProgressionMoment hBr
  refine ⟨A + 1, by omega, ?_⟩
  intro W hW
  filter_upwards [ht W hW, eventually_paperPrimePoolMasses W hW,
    eventually_ge_atTop (4 : ℝ)] with L ht hm hlarge
  intro h l b hh hl hshift hlsmall hL η hη hηone j ξ hξ a N hN
  let K := (N + l - 1) / l
  have hK : Real.exp (L ^ A / 2) ≤ (K : ℝ) :=
    graphOriginClassLength_lower L hlarge A (by omega) l N hl hlsmall hN
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
    exact_mod_cast this
  have hlN : l ≤ N := by
    have hr : L ^ (1 / 100 : ℝ) ≤ L := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
        (by norm_num : (1 / 100 : ℝ) ≤ 1)
    have he : 1 ≤ Real.exp (L ^ A / 2) := Real.one_le_exp_iff.mpr (by positivity)
    have heL := graphOriginExponentialBudget L hlarge A (by omega)
    have hLN : L ≤ (N : ℝ) := by nlinarith
    exact_mod_cast (hlsmall.trans hr).trans hLN
  let f : ℕ → ℝ := fun n => matrixHilbertSchmidtSq
    (graphMatrix h l b W L η j hh hL hW hshift ξ (a + (n : ℤ)) (a + (n : ℤ)) ^ ⌊L⌋₊)
  have hf (n : ℕ) : 0 ≤ f n := by
    unfold f matrixHilbertSchmidtSq
    exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  let B := (Real.exp (4 * primeSupplyCount W L) *
    (2 * Real.exp 150 * Real.sqrt W) ^ primeSupplyCount W L) ^ (2 * ⌊L⌋₊) + 1
  have hpart : uniformAverage (fun n : Fin N => f n.val) ≤ 2 * B := by
    apply uniformAverage_le_two_of_progressions f hf l N hl hNpos hlN B
    intro r
    have hb := ht h l b hh hl hshift hlsmall hL η hη hηone j ξ hξ (a + (r.val : ℤ)) K hK
    simpa only [f, B, K, Nat.cast_add, Nat.cast_mul, add_assoc] using hb
  exact hpart.trans (graphMoment_absorbs_errors W L (primeSupplyCount W L) ⌊L⌋₊ hW hm.1
    ((Nat.one_le_floor_iff L).mpr hL))

#check @graphIntegerMoment
#print axioms graphIntegerMoment
#check @eventually_graphIntegerMoment
#print axioms eventually_graphIntegerMoment
end LambertDigits.Correlation.Construction.ComplexGraph
