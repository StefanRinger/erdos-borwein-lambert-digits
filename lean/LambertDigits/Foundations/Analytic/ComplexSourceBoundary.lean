import LambertDigits.Foundations.Analytic.PaperGlobalEvent
import LambertDigits.Collision.SourcesMean

/-!
# Complex weighted source boundaries and the literal common bad event

For general bounded complex weights, both endpoint strips are paid.
All averages retain the original real denominator. Comparison on the
literal paper event concerns bounded tests only.
-/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical Topology BigOperators

namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:res-low-weighted (Equation C.12), the two finite endpoint
strips cost their total cardinality for a bounded complex weight. -/
theorem finiteComplexSumBoundary (S T : Finset ℕ) (F : ℕ → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hF : ∀ n, ‖F n‖ ≤ M) {b : ℕ}
    (hST : (S \ T).card ≤ b) (hTS : (T \ S).card ≤ b) :
    ‖(∑ n ∈ S, F n) - ∑ n ∈ T, F n‖ ≤ 2 * (b : ℝ) * M := by
  have hsum (A : Finset ℕ) : ‖∑ n ∈ A, F n‖ ≤ (A.card : ℝ) * M := by
    calc
      _ ≤ ∑ n ∈ A, ‖F n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ A, M := sum_le_sum (fun n _ => hF n)
      _ = _ := by simp
  rw [← sum_sdiff_sub_sum_sdiff]
  calc
    _ ≤ ‖∑ n ∈ S \ T, F n‖ + ‖∑ n ∈ T \ S, F n‖ := norm_sub_le _ _
    _ ≤ ((S \ T).card : ℝ) * M + ((T \ S).card : ℝ) * M :=
      add_le_add (hsum _) (hsum _)
    _ ≤ (b : ℝ) * M + (b : ℝ) * M := by
      gcongr <;> exact_mod_cast ‹_›
    _ = _ := by ring

/-- Paper: eq:res-low-weighted (Equation C.12), translating a bounded
complex source interval by b costs at most 2*b times the uniform bound. -/
theorem naturalIntervalComplexBoundary (F : ℕ → ℂ) (a N b : ℕ)
    {M : ℝ} (hM : 0 ≤ M) (hF : ∀ n, ‖F n‖ ≤ M) :
    ‖(∑ n ∈ Ioc (a+b) (N+b), F n) - ∑ n ∈ Ioc a N, F n‖ ≤
      2 * (b : ℝ) * M := by
  apply finiteComplexSumBoundary _ _ F hM hF
  · have hsub : (Ioc (a+b) (N+b)) \ (Ioc a N) ⊆ Ioc N (N+b) := by
      intro n hn
      obtain ⟨hnS, hnT⟩ := mem_sdiff.mp hn
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hnS
      have hN : N < n := by
        by_contra h
        exact hnT (mem_Ioc.mpr ⟨by omega, by omega⟩)
      exact mem_Ioc.mpr ⟨hN, hhi⟩
    exact (card_le_card hsub).trans (by simp)
  · have hsub : (Ioc a N) \ (Ioc (a+b) (N+b)) ⊆ Ioc a (a+b) := by
      intro n hn
      obtain ⟨hnS, hnT⟩ := mem_sdiff.mp hn
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hnS
      have ha : n ≤ a+b := by
        by_contra h
        exact hnT (mem_Ioc.mpr ⟨by omega, by omega⟩)
      exact mem_Ioc.mpr ⟨hlo, ha⟩
    exact (card_le_card hsub).trans (by simp)

/-- Paper: eq:res-low-weighted (Equation C.12), the exact finite
complex sum transport changes both endpoints by the same natural shift. -/
theorem naturalIntervalComplexSumShift (F : ℕ → ℂ) (a N b : ℕ) :
    (∑ n ∈ Ioc a N, F (n+b)) = ∑ n ∈ Ioc (a+b) (N+b), F n := by
  rw [← map_add_right_Ioc a N b, sum_map]
  rfl

/-- Paper: eq:res-low-weighted (Equation C.12), the complex weighted
source shift costs 2*b*M/u, with the original real u unchanged. -/
theorem sourceComplexShiftBoundary (F : ℕ → ℂ) {u M : ℝ}
    (hu : 0 < u) (hM : 0 ≤ M) (hF : ∀ n, ‖F n‖ ≤ M) (b : ℕ) :
    ‖sourcesMean u (fun n => F (n+b)) - sourcesMean u F‖ ≤
      2 * (b : ℝ) * M / u := by
  unfold sourcesMean LambertDigits.Arithmetic.Model.sample
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu,
    naturalIntervalComplexSumShift]
  exact div_le_div_of_nonneg_right
    (naturalIntervalComplexBoundary F _ _ b hM hF) hu.le

/-- Paper: eq:res-low-weighted (Equation C.12), two bounded complex
tests agreeing on a common good set differ only by its actual arithmetic
bad mass; the source is neither conditioned nor renormalized. -/
theorem sourceMeanAgreementBound (good : ℕ → Prop) (F G : ℕ → ℂ)
    {u M : ℝ} (hu : 0 < u) (hM : 0 ≤ M)
    (hF : ∀ n, ‖F n‖ ≤ M) (hG : ∀ n, ‖G n‖ ≤ M)
    (hagree : ∀ n ∈ LambertDigits.Arithmetic.Model.sample u, good n → F n = G n) :
    ‖sourcesMean u F - sourcesMean u G‖ ≤
      2 * M * ((((LambertDigits.Arithmetic.Model.sample u).filter fun n => ¬ good n).card : ℝ) / u) := by
  have hpoint (n : ℕ) (hn : n ∈ LambertDigits.Arithmetic.Model.sample u) :
      ‖F n-G n‖ ≤ if ¬ good n then 2*M else 0 := by
    by_cases hg : good n
    · simp [hg, hagree n hn hg]
    · simp only [hg, not_false_eq_true, if_true]
      have hh := (norm_sub_le (F n) (G n)).trans (add_le_add (hF n) (hG n))
      linarith
  calc
    _ ≤ (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, ‖F n-G n‖) / u :=
      sources_mean_difference_norm_le hu F G
    _ ≤ (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, if ¬ good n then 2*M else 0) / u :=
      div_le_div_of_nonneg_right (sum_le_sum hpoint) hu.le
    _ = _ := by
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
      ring

/-- Paper: eq:res-low-weighted (Equation C.12), bounded comparison on
the exact simultaneous three-condition good event of Equation.
-/
theorem paperGlobalSourceMeanAgreementBound (X : ℝ) (F G : ℕ → ℂ)
    {u M : ℝ} (hu : 0 < u) (hM : 0 ≤ M)
    (hF : ∀ n, ‖F n‖ ≤ M) (hG : ∀ n, ‖G n‖ ≤ M)
    (hagree : ∀ n ∈ LambertDigits.Arithmetic.Model.sample u,
      paperGlobalGood X u n → F n = G n) :
    ‖sourcesMean u F - sourcesMean u G‖ ≤ 2 * M * paperGlobalBadMass X u :=
  sourceMeanAgreementBound (paperGlobalGood X u) F G hu hM hF hG hagree

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.finiteComplexSumBoundary
#print axioms LambertDigits.Foundations.Analytic.naturalIntervalComplexBoundary
#print axioms LambertDigits.Foundations.Analytic.naturalIntervalComplexSumShift
#print axioms LambertDigits.Foundations.Analytic.sourceComplexShiftBoundary
#print axioms LambertDigits.Foundations.Analytic.sourceMeanAgreementBound
#print axioms LambertDigits.Foundations.Analytic.paperGlobalSourceMeanAgreementBound
