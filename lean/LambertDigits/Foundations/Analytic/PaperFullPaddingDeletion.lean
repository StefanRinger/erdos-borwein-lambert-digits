import LambertDigits.Foundations.Analytic.FullPaddingRowSampling
import LambertDigits.Foundations.Analytic.PaperPaddingDeletionCost

/-! The full rho cut with only the used numerical q-catalog charged to sampling. -/
noncomputable section
open Finset Filter LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:deletion, the density cutoff is computed
over all squarefree padding divisors. Only the numerical row is truncated.
-/
theorem paperFullPaddingDeletion :
    ∃ A : ℕ, 1000 ≤ A ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M),
      data.Q = truncatedPaddingSupply L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (P : Fin J → Finset ℕ), primeTuplePool P = data.P →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j k, k ≠ j → Disjoint (P j) (P k)) → (J : ℝ) ≤ L ^ 2 →
      ∀ (D : Finset ℕ), D ⊆ primeTupleDivisors P →
      ∀ (R : Finset ℕ), R ⊆ retainedPrimeDivisors data.Q →
      (∀ q ∈ R, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (bins : Finset ℤ) (η K : ℝ) (c : ℕ → ℝ), 0 < η → η ≤ 1 → 0 < K →
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ),
      (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, uniformAverage (fun x : Fin (N j) =>
        paddingRejectionAtom data.Q d.primeFactors (retainedPrimeDivisors data.Q)
          (actualPaddingBin η (c d) j) L K q ((a j + x.val : ℤ) + site j d q))) /
        paddingTiltNormalizer data.Q ≤
      (2 : ℝ) ^ J * (∏ j, primeHarmonicMass (P j)) * (C / K + L ^ (-100 : ℝ)) +
        (2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9))) /
          paddingTiltNormalizer data.Q := by
  obtain ⟨A, hA, hs⟩ := fullPaddingRowSampling
  obtain ⟨C, hC, hm⟩ := eventuallyPaperModelTuplePaddingDeletion
  refine ⟨A, hA, C, hC, ?_⟩
  filter_upwards [hs, hm] with L hs hm
  intro h J M B data hQ hB hpool hBL P hP hprime hdisjoint hJ D hD R hR hdegree
    bins η K c hη hηone hK site a N hN
  have hd (d : ℕ) (hd : d ∈ D) := primeTupleDivisors_arithmetic P hprime hdisjoint (hD hd)
  have hc := hs h J M B data hB hpool hBL D
    (fun d hd' => ((hd d hd').2.2.trans_eq hP).trans subset_union_left)
    (fun d hd' => by simpa only [(hd d hd').2.1] using hJ)
    R hR hdegree (retainedPrimeDivisors data.Q) subset_rfl bins η K c site a N hN
  let μ := data.residueLaw B hB
  have hmodel (x : ↥(data.P ∪ data.Q) → Fin B) :
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R,
        paddingRejectionAtom data.Q d.primeFactors (retainedPrimeDivisors data.Q)
          (actualPaddingBin η (c d) j) L K q (data.residueOrigin x)) ≤
      ∑ d ∈ D, positivePrimeWeight d.primeFactors (data.residueOrigin x) *
        paddingRejectedMass data.Q (retainedPrimeDivisors data.Q) bins η (c d) L K
          (data.residueOrigin x) := by
    rw [sum_comm]
    apply sum_le_sum
    intro d hd'
    rw [padding_rejection_bin_identity]
    apply sum_le_sum
    intro j hj
    apply sum_le_sum_of_subset_of_nonneg hR
    intro q hq hnot
    have hw := mul_nonneg (actualPaddingCoefficient_nonneg q)
      (positivePrimeWeight_nonneg d.primeFactors (data.residueOrigin x))
    unfold paddingRejectionAtom
    split_ifs <;> positivity
  have hbound := hm h J M B data hQ hB P hP hprime hdisjoint D hD
    (retainedPrimeDivisors data.Q) subset_rfl bins η K c hη hηone hK 0
  simp only [add_zero] at hbound
  have hS := paddingTiltNormalizer_pos data.Q
  have hc' := (div_le_div_iff_of_pos_right hS).mpr ((abs_le.mp hc).2)
  rw [sub_div] at hc'
  have hm' := div_le_div_of_nonneg_right (μ.average_mono hmodel) hS.le
  linarith

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperFullPaddingDeletion
