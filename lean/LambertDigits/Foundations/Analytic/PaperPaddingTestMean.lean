import LambertDigits.Foundations.Analytic.PaperGraphCompressionData
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.BlockTesting
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Circuits.BravermanDepth22Theorem

noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:directed, the actual square-root padding
test has mean square at most 2MS, with a threshold before every moving datum.
-/
theorem paperPaddingTestMean :
    ∃ A : ℕ, 1000≤A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {V : Type*} [Fintype V] (site : V→ℤ) (f : ℤ→ℂ),
      (∀n,‖f n‖≤1) → ∀ (a : ℤ) (N : ℕ),
      Real.exp (L^A/2)≤(N:ℝ) →
      uniformAverage (fun x : Fin N =>
        ‖paddingTestVector (truncatedPaddingSupply L) L
          (fun i => site i+(a+(x.val:ℤ))) f‖^2) ≤
        2*Fintype.card V*paddingTiltNormalizer (truncatedPaddingSupply L) := by
  obtain ⟨A,hA,hmean⟩ := bravermanDepth22Input.eventually_padding_test_norm
  refine ⟨A,hA,?_⟩
  filter_upwards [hmean] with L hmean
  intro V _ site f hf a N hN
  have hb := hmean (truncatedPaddingSupply L)
    (fun p hp => truncatedPaddingSupply_prime hp)
    (fun p hp => truncatedPaddingSupply_upper hp)
    (fun i => site i+a) f hf 0 N hN
  simpa only [zero_add,add_zero,Nat.cast_zero,add_assoc,add_comm,add_left_comm] using hb

/-- Paper: as:directed, adding the actual selected-prime
degree projection preserves the same 2MS mean-square bound.
-/
theorem paperProjectedPaddingTestMean :
    ∃ A : ℕ, 1000≤A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (W : ℝ) (f : ℤ→ℂ), (∀n,‖f n‖≤1) → ∀ (a : ℤ) (N : ℕ),
      Real.exp (L^A/2)≤(N:ℝ) →
      uniformAverage (fun x : Fin N =>
        ‖coordinateProjection (paperGraphDegreeKeep W L (a+(x.val:ℤ)))
          (paddingTestVector (truncatedPaddingSupply L) L
            (fun i : Fin ⌈Real.exp (103*L)⌉₊ => (i.val:ℤ)+(a+(x.val:ℤ))) f)‖^2) ≤
        2*(⌈Real.exp (103*L)⌉₊:ℝ)*paddingTiltNormalizer (truncatedPaddingSupply L) := by
  obtain ⟨A,hA,hmean⟩ := paperPaddingTestMean
  refine ⟨A,hA,?_⟩
  filter_upwards [hmean] with L hmean
  intro W f hf a N hN
  have hb := hmean (fun i : Fin ⌈Real.exp (103*L)⌉₊ => (i.val:ℤ)) f hf a N hN
  apply le_trans _ (by simpa only [Fintype.card_fin] using hb)
  unfold uniformAverage
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum (fun x _ => projected_paddingTestVector_norm_sq_le _ L _ f _)

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperPaddingTestMean
#print axioms LambertDigits.Foundations.Analytic.paperProjectedPaddingTestMean
