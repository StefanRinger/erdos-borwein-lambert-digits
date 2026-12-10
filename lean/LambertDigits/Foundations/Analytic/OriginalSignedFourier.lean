import LambertDigits.Foundations.Analytic.OriginalPairReflection

/-! original marked Fourier averages for both signed gaps.
-/

noncomputable section
open Filter Finset Real MeasureTheory LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Partial
open scoped Classical Topology BigOperators

namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:res-pair-fourier (Equation C.5), exactly the nonzero signed
integer gaps whose absolute value is at most H. -/
def nonzeroSignedGaps (H : ℕ) : Finset ℤ :=
  ((Icc 1 H).image (fun b : ℕ => (b : ℤ))) ∪
    ((Icc 1 H).image (fun b : ℕ => -(b : ℤ)))

/-- Paper: eq:res-pair-fourier (Equation C.5), the signed gap set has
exactly the paper's two-sided range, with zero excluded. -/
theorem memNonzeroSignedGaps {H : ℕ} {b : ℤ} :
    b ∈ nonzeroSignedGaps H ↔ 0 < b.natAbs ∧ b.natAbs ≤ H := by
  constructor
  · intro hb
    rcases mem_union.mp hb with hb | hb
    · obtain ⟨n, hn, rfl⟩ := mem_image.mp hb
      simpa only [Int.natAbs_natCast] using
        And.intro (by have := (mem_Icc.mp hn).1; omega : 0 < n) (mem_Icc.mp hn).2
    · obtain ⟨n, hn, rfl⟩ := mem_image.mp hb
      simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
        And.intro (by have := (mem_Icc.mp hn).1; omega : 0 < n) (mem_Icc.mp hn).2
  · rintro ⟨hb0, hbH⟩
    have hbI : b.natAbs ∈ Icc 1 H := mem_Icc.mpr ⟨by omega, hbH⟩
    by_cases hb : 0 ≤ b
    · apply mem_union_left
      refine mem_image.mpr ⟨b.natAbs, hbI, ?_⟩
      rw [Int.natCast_natAbs, abs_of_nonneg hb]
    · apply mem_union_right
      refine mem_image.mpr ⟨b.natAbs, hbI, ?_⟩
      rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hb), neg_neg]

/-- Paper: eq:res-pair-fourier (Equation C.5), exact finite signed
summation without a factor-two convention hidden in the definition. -/
theorem sumNonzeroSignedGaps {A : Type*} [AddCommMonoid A] (H : ℕ) (f : ℤ → A) :
    (∑ b ∈ nonzeroSignedGaps H, f b) =
      ∑ b ∈ Icc 1 H, (f (b : ℤ) + f (-(b : ℤ))) := by
  have hdis : Disjoint ((Icc 1 H).image (fun b : ℕ => (b : ℤ)))
      ((Icc 1 H).image (fun b : ℕ => -(b : ℤ))) := by
    apply disjoint_left.mpr
    intro b hb hb'
    obtain ⟨m, hm, he⟩ := mem_image.mp hb
    obtain ⟨n, hn, he'⟩ := mem_image.mp hb'
    have hm0 : 1 ≤ m := (mem_Icc.mp hm).1
    have hn0 : 1 ≤ n := (mem_Icc.mp hn).1
    omega
  rw [nonzeroSignedGaps, sum_union hdis,
    sum_image (fun _ _ _ _ h => by exact_mod_cast h),
    sum_image (fun _ _ _ _ h => by exact_mod_cast neg_injective h),
    ← sum_add_distrib]

variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-pair-fourier (Equation C.5), the genuine negative-gap
original exponential average, including the positivity of its shifted source. -/
def originalNegativePairPhaseMean (r R γ b : ℕ) (u θ : ℝ) : ℂ :=
  sourcesMean u (fun n =>
    (if b < n ∧ originalClass d r R γ n ∧ originalClass d r R γ (n-b)
      then 1 else 0) * ePhase (θ *
        (((d.exponent (n-b) : ℤ) - d.exponent n - (-((r : ℤ)*b)) : ℤ) : ℝ)))

/-- Paper: eq:res-pair-fourier (Equation C.5), Fourier orthogonality
counts exactly the actual negative original source pairs. -/
theorem originalNegativeSourcesFourier (r R γ b : ℕ) (u : ℝ) :
    (∫ θ, originalNegativePairPhaseMean d r R γ b u θ ∂frequencyMass) =
      ((originalNegativeShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℂ) / u := by
  let S := (LambertDigits.Arithmetic.Model.sample u).filter (fun n =>
    b < n ∧ originalClass d r R γ n ∧ originalClass d r R γ (n-b))
  let v : ℕ → ℤ := fun n =>
    (d.exponent (n-b) : ℤ) - d.exponent n - (-((r : ℤ)*b))
  have hsum (θ : ℝ) : (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
      (if b < n ∧ originalClass d r R γ n ∧ originalClass d r R γ (n-b)
        then (1 : ℂ) else 0) * ePhase (θ * (v n : ℝ))) =
      ∑ n ∈ S, ePhase (θ * (v n : ℝ)) := by
    simp only [S, sum_filter]
    apply sum_congr rfl
    intro n hn
    split_ifs <;> simp
  have hset : S.filter (fun n => v n = 0) =
      originalNegativeShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b := by
    ext n
    simp only [S, mem_filter, originalNegativeShortSources, v, sub_eq_zero]
    tauto
  have hcount := finite_count_fourier S v
  rw [hset] at hcount
  unfold originalNegativePairPhaseMean sourcesMean
  change (∫ θ, (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
      (if b < n ∧ originalClass d r R γ n ∧ originalClass d r R γ (n-b)
        then (1 : ℂ) else 0) * ePhase (θ * (v n : ℝ))) / (u : ℂ) ∂frequencyMass) = _
  simp_rw [hsum]
  rw [integral_div]
  congr 1
  rw [frequencyMass, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1/2 : ℝ) ≤ 1/2)]
  exact hcount.symm

/-- Paper: eq:res-pair-fourier (Equation C.5), the raw original
exponential average at an integer source gap, not an already doubled positive sum. -/
def originalSignedPairPhaseMean (r R γ : ℕ) (b : ℤ) (u θ : ℝ) : ℂ :=
  sourcesMean u (fun n =>
    (if 0 < (n : ℤ)+b ∧ originalClass d r R γ n ∧
      originalClass d r R γ (((n : ℤ)+b).toNat) then 1 else 0) *
    ePhase (θ * (((d.exponent (((n : ℤ)+b).toNat) : ℤ) -
      d.exponent n - (r : ℤ)*b : ℤ) : ℝ)))

/-- Paper: eq:res-pair-fourier (Equation C.5), the raw signed average
agrees with the unchanged positive-gap original average. -/
theorem originalSignedPhaseMeanPositive (r R γ : ℕ) {b : ℕ} (hb : 0 < b) (u θ : ℝ) :
    originalSignedPairPhaseMean d r R γ (b : ℤ) u θ =
      originalPairPhaseMean d r R γ b u θ := by
  unfold originalSignedPairPhaseMean originalPairPhaseMean sourcesMean
  congr 1
  apply sum_congr rfl
  intro n hn
  have hpos : 0 < (n : ℤ) + b := by omega
  have hnat : ((n : ℤ) + b).toNat = n+b := by omega
  simp only [hpos, hnat, true_and]

/-- Paper: eq:res-pair-fourier (Equation C.5), the raw signed average
agrees with the actual negative-gap original average. -/
theorem originalSignedPhaseMeanNegative (r R γ b : ℕ) (u θ : ℝ) :
    originalSignedPairPhaseMean d r R γ (-(b : ℤ)) u θ =
      originalNegativePairPhaseMean d r R γ b u θ := by
  unfold originalSignedPairPhaseMean originalNegativePairPhaseMean sourcesMean
  congr 1
  apply sum_congr rfl
  intro n hn
  have hpos : (0 : ℤ) < (n : ℤ) - b ↔ b < n := by omega
  have hnat : ((n : ℤ) - b).toNat = n-b := by omega
  simp only [← sub_eq_add_neg, hpos, hnat, mul_neg]

/-- Paper: eq:res-pair-fourier (Equation C.5), the literal signed
Fourier sum equals the same two-sided original source count. -/
theorem originalSignedFourierEqCount (r R γ H : ℕ) (u : ℝ) :
    (∑ b ∈ nonzeroSignedGaps H,
      ∫ θ, originalSignedPairPhaseMean d r R γ b u θ ∂frequencyMass) =
        (originalSymmetricCountMean d r R γ H u : ℂ) := by
  rw [sumNonzeroSignedGaps]
  calc
    _ = ∑ b ∈ Icc 1 H,
        (((originalShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℂ) / u +
          ((originalNegativeShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℂ) / u) := by
      apply sum_congr rfl
      intro b hb
      have hbpos : 0 < b := by have := (mem_Icc.mp hb).1; omega
      simp_rw [originalSignedPhaseMeanPositive d r R γ hbpos,
        originalSignedPhaseMeanNegative d r R γ b,
        originalShortSourcesFourier, originalNegativeSourcesFourier]
    _ = _ := by
      unfold originalSymmetricCountMean
      push_cast
      simp only [add_div, sum_div]

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.memNonzeroSignedGaps
#print axioms LambertDigits.Foundations.Analytic.sumNonzeroSignedGaps
#print axioms LambertDigits.Foundations.Analytic.originalNegativeSourcesFourier
#print axioms LambertDigits.Foundations.Analytic.originalSignedPhaseMeanPositive
#print axioms LambertDigits.Foundations.Analytic.originalSignedPhaseMeanNegative
#print axioms LambertDigits.Foundations.Analytic.originalSignedFourierEqCount
