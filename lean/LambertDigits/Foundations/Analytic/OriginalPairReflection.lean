import LambertDigits.Partial.OriginalFourierBoundary

/-! finite reflection on the original real source interval.
-/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Partial
open scoped Classical Topology BigOperators

namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:res-pair-fourier (Equation C.5), translating both endpoints
of a natural interval by b changes any filtered count by at most b. -/
theorem filteredNaturalIntervalShiftBound (P : ℕ → Prop) (a M b : ℕ) :
    |(((Ioc (a - b) (M - b)).filter P).card : ℝ) -
      (((Ioc a M).filter P).card : ℝ)| ≤ (b : ℝ) := by
  have hleft : ((Ioc (a - b) (M - b)).filter P).card ≤
      ((Ioc a M).filter P).card + b := by
    have hsub : (Ioc (a - b) (M - b)).filter P ⊆
        ((Ioc a M).filter P) ∪ Ioc (a - b) a := by
      intro n hn
      obtain ⟨hnI, hnP⟩ := mem_filter.mp hn
      obtain ⟨hnlo, hnhi⟩ := mem_Ioc.mp hnI
      by_cases hna : a < n
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hna, by omega⟩, hnP⟩)
      · exact mem_union_right _ (mem_Ioc.mpr ⟨hnlo, by omega⟩)
    have hbnd : (Ioc (a - b) a).card ≤ b := by rw [Nat.card_Ioc]; omega
    exact ((card_le_card hsub).trans (card_union_le _ _)).trans
      (Nat.add_le_add_left hbnd _)
  have hright : ((Ioc a M).filter P).card ≤
      ((Ioc (a - b) (M - b)).filter P).card + b := by
    have hsub : (Ioc a M).filter P ⊆
        ((Ioc (a - b) (M - b)).filter P) ∪ Ioc (M - b) M := by
      intro n hn
      obtain ⟨hnI, hnP⟩ := mem_filter.mp hn
      obtain ⟨hnlo, hnhi⟩ := mem_Ioc.mp hnI
      by_cases hnM : n ≤ M - b
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hnM⟩, hnP⟩)
      · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega, hnhi⟩)
    have hbnd : (Ioc (M - b) M).card ≤ b := by rw [Nat.card_Ioc]; omega
    exact ((card_le_card hsub).trans (card_union_le _ _)).trans
      (Nat.add_le_add_left hbnd _)
  have hleftR : (((Ioc (a - b) (M - b)).filter P).card : ℝ) ≤
      (((Ioc a M).filter P).card : ℝ) + b := by exact_mod_cast hleft
  have hrightR : (((Ioc a M).filter P).card : ℝ) ≤
      (((Ioc (a - b) (M - b)).filter P).card : ℝ) + b := by exact_mod_cast hright
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-pair-fourier (Equation C.5), the actual negative-gap
source set. The guard b<n asserts that the shifted original source is positive. -/
def originalNegativeShortSources (r R γ : ℕ) (S : Finset ℕ) (b : ℕ) : Finset ℕ :=
  S.filter (fun n => b < n ∧ originalClass d r R γ n ∧
    originalClass d r R γ (n - b) ∧
      (d.exponent (n - b) : ℤ) - d.exponent n = -((r : ℤ) * b))

/-- Paper: eq:res-pair-fourier (Equation C.5), reflection identifies
negative sources exactly with positive sources on the translated interval. -/
theorem originalNegativeSourcesEqShiftedImage (r R γ a M b : ℕ) (hb : b ≤ a) :
    originalNegativeShortSources d r R γ (Ioc a M) b =
      (originalShortSources d r R γ (Ioc (a - b) (M - b)) b).image
        (fun n : ℕ => n + b) := by
  ext n
  constructor
  · intro hn
    obtain ⟨hnI, hbn, hnClass, hmClass, heq⟩ := mem_filter.mp hn
    obtain ⟨hna, hnM⟩ := mem_Ioc.mp hnI
    have hback : n - b + b = n := by omega
    refine mem_image.mpr ⟨n - b, ?_, hback⟩
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hmClass, ?_, ?_⟩
    · simpa only [hback] using hnClass
    · rw [hback]
      omega
  · intro hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    obtain ⟨hmI, hmClass, hnClass, heq⟩ := mem_filter.mp hm
    obtain ⟨hma, hmM⟩ := mem_Ioc.mp hmI
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, by omega, hnClass, ?_, ?_⟩
    · simpa only [Nat.add_sub_cancel] using hmClass
    · simp only [Nat.add_sub_cancel]
      omega

/-- Paper: eq:res-pair-fourier (Equation C.5), one actual negative gap
and the corresponding positive gap differ by at most b source endpoints. -/
theorem originalNegativePositiveSourceBoundary (r R γ a M b : ℕ) (hb : b ≤ a) :
    |((originalNegativeShortSources d r R γ (Ioc a M) b).card : ℝ) -
      ((originalShortSources d r R γ (Ioc a M) b).card : ℝ)| ≤ (b : ℝ) := by
  rw [originalNegativeSourcesEqShiftedImage d r R γ a M b hb]
  rw [card_image_of_injective _
    (show Function.Injective (fun n : ℕ => n + b) from fun _ _ h => Nat.add_right_cancel h)]
  let P : ℕ → Prop := fun n => originalClass d r R γ n ∧
    originalClass d r R γ (n + b) ∧
      (d.exponent (n + b) : ℤ) - d.exponent n = (r : ℤ) * b
  have hfilter (S : Finset ℕ) : originalShortSources d r R γ S b = S.filter P := by
    ext n
    simp only [originalShortSources, mem_filter, P]
  rw [hfilter, hfilter]
  convert filteredNaturalIntervalShiftBound P a M b using 1 <;> congr

/-- Paper: eq:res-pair-fourier (Equation C.5), summing both actual
signs differs from twice the positive original count by at most H squared. -/
theorem originalSignedFiniteReflectionBound (r R γ a M H : ℕ) (hH : H ≤ a) :
    |(∑ b ∈ Icc 1 H,
        (((originalShortSources d r R γ (Ioc a M) b).card : ℝ) +
          ((originalNegativeShortSources d r R γ (Ioc a M) b).card : ℝ))) -
      2 * ∑ b ∈ Icc 1 H, ((originalShortSources d r R γ (Ioc a M) b).card : ℝ)| ≤
      (H : ℝ)^2 := by
  have heq : (∑ b ∈ Icc 1 H,
        (((originalShortSources d r R γ (Ioc a M) b).card : ℝ) +
          ((originalNegativeShortSources d r R γ (Ioc a M) b).card : ℝ))) -
      2 * ∑ b ∈ Icc 1 H, ((originalShortSources d r R γ (Ioc a M) b).card : ℝ) =
      ∑ b ∈ Icc 1 H,
        (((originalNegativeShortSources d r R γ (Ioc a M) b).card : ℝ) -
          ((originalShortSources d r R γ (Ioc a M) b).card : ℝ)) := by
    rw [sum_add_distrib, sum_sub_distrib]
    ring
  rw [heq]
  calc
    _ ≤ ∑ b ∈ Icc 1 H,
        |((originalNegativeShortSources d r R γ (Ioc a M) b).card : ℝ) -
          ((originalShortSources d r R γ (Ioc a M) b).card : ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ Icc 1 H, (b : ℝ) := by
      apply sum_le_sum
      intro b hb
      exact originalNegativePositiveSourceBoundary d r R γ a M b
        ((mem_Icc.mp hb).2.trans hH)
    _ ≤ ∑ _b ∈ Icc 1 H, (H : ℝ) := by
      apply sum_le_sum
      intro b hb
      exact_mod_cast (mem_Icc.mp hb).2
    _ = _ := by simp [pow_two]

/-- Paper: eq:res-pair-fourier (Equation C.5), both genuine source-gap
signs on the literal real source interval, normalized by u rather than its floor. -/
def originalSymmetricCountMean (r R γ H : ℕ) (u : ℝ) : ℝ :=
  (∑ b ∈ Icc 1 H,
    (((originalShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℝ) +
      ((originalNegativeShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℝ))) / u

/-- Paper: eq:res-pair-fourier (Equation C.5), the normalized reflection
error retains the exact H squared / u endpoint term. -/
theorem originalSymmetricCountReflectionBoundary (r R γ : ℕ) {H : ℕ} {u : ℝ}
    (hu : 0 < u) (hH : H ≤ ⌊u⌋₊) :
    |originalSymmetricCountMean d r R γ H u -
      2 * ((∑ b ∈ Icc 1 H,
        ((originalShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℝ)) / u)| ≤
      (H : ℝ)^2 / u := by
  have hfinite := originalSignedFiniteReflectionBound d r R γ ⌊u⌋₊ ⌊2*u⌋₊ H hH
  have heq : originalSymmetricCountMean d r R γ H u -
      2 * ((∑ b ∈ Icc 1 H,
        ((originalShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℝ)) / u) =
      ((∑ b ∈ Icc 1 H,
        (((originalShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℝ) +
          ((originalNegativeShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℝ))) -
        2 * ∑ b ∈ Icc 1 H,
          ((originalShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℝ)) / u := by
    unfold originalSymmetricCountMean
    ring
  rw [heq, abs_div, abs_of_pos hu]
  exact div_le_div_of_nonneg_right hfinite hu.le

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.filteredNaturalIntervalShiftBound
#print axioms LambertDigits.Foundations.Analytic.originalNegativeSourcesEqShiftedImage
#print axioms LambertDigits.Foundations.Analytic.originalNegativePositiveSourceBoundary
#print axioms LambertDigits.Foundations.Analytic.originalSignedFiniteReflectionBound
#print axioms LambertDigits.Foundations.Analytic.originalSymmetricCountReflectionBoundary
