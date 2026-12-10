import LambertDigits.Thin.SparseSingleConnection
import LambertDigits.Thin.SparseSummationsMajorant
import LambertDigits.Thin.Assumptions

/-! # The full conclusion of Lemma

Under the rationality hypothesis, the actual sum of the three conditional
finite event proportions is eventually at least one. All four proved
single-element bounds and their summation give the same concrete majorant,
which tends to zero. No proof obligation remains as a parameter of this lemma.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical

/-- Analytic summation over the exact finite remainder support used. -/
theorem residualRhsSum_le_errorMajorant (B q : ℕ) (c : ℕ → ℤ) (C_S : ℝ)
    (hinf : Set.Infinite {a : ℕ | c a ≠ 0}) (hC_S : 0 ≤ C_S)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (supportCount {a : ℕ | c a ≠ 0} V : ℝ) ≤ C_S * V ^ ((1 : ℝ) / 10))
    (K : ℕ) :
    residualRhsSum B q c K ≤ sparseErrorMajorant B q c C_S K := by
  apply sparseRhsSum_le_errorMajorant B q c C_S hinf hC_S hcount K
  · intro a ha
    exact residualPrefix_residual ha
  · intro a ha
    exact (mem_residualPrefix.mp ha).2.1

/-- The concrete upper half of the contradiction, without a rationality hypothesis. -/
theorem eventually_residualBadProbabilitySum_le_errorMajorant {B : ℕ}
    (hB : 2 ≤ B) (q : ℕ) {c : ℕ → ℤ}
    (hinf : Set.Infinite {a : ℕ | c a ≠ 0})
    (hS : HasSparseSupport {a : ℕ | c a ≠ 0}) (C_S : ℝ) (hC_S : 0 ≤ C_S)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (supportCount {a : ℕ | c a ≠ 0} V : ℝ) ≤ C_S * V ^ ((1 : ℝ) / 10)) :
    ∀ᶠ K : ℕ in atTop,
      residualBadProbabilitySum B q c K ≤ sparseErrorMajorant B q c C_S K := by
  filter_upwards [eventually_residualBadProbabilitySum_le_rhs hB q hinf hS] with K hK
  exact hK.trans (residualRhsSum_le_errorMajorant B q c C_S hinf hC_S hcount K)

/-- Full statement of the lemma with arbitrary signs.
-/
theorem lemma_9_13 : Lemma913 := by
  intro B c hB hc hinf hS
  intro hrat
  obtain ⟨r, hr⟩ := hrat
  have hx : lambertSeries B c = (r.num : ℝ) / (r.den : ℝ) := by
    rw [← hr, Rat.cast_def]
  obtain ⟨C_S, hC_S, hcount⟩ := hS
  have hS : HasSparseSupport {a : ℕ | c a ≠ 0} := ⟨C_S, hC_S, hcount⟩
  have hlower := eventually_one_le_residualBadProbabilitySum hB r.pos hc hinf hS r.num hx
  have hupper := eventually_residualBadProbabilitySum_le_errorMajorant
    hB r.den hinf hS C_S hC_S.le hcount
  have hsmall := eventually_sparseErrorMajorant_lt_one hB r.den hinf hS C_S
  obtain ⟨K, hK⟩ := ((hlower.and hupper).and hsmall).exists
  exact (not_lt_of_ge (hK.1.1.trans hK.1.2)) hK.2

#print axioms residualRhsSum_le_errorMajorant
#print axioms eventually_residualBadProbabilitySum_le_errorMajorant
#print axioms lemma_9_13

end LambertDigits.Thin
