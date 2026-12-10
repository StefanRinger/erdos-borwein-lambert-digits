import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ComplexDeletionPrefix

/-! # The sum of complex bin losses for an arbitrary residue deletion

Numerical edge phases are retained, and the triangle inequality is taken
separately in each bin. No prohibited-word event is imposed.
-/
noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic

def freeDeletionUncutRow {J : ℕ} (P : Fin J → Finset ℕ) (R : Finset ℕ)
    (eligible : ℕ → ℕ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (ξ : ℕ → ℕ → ℂ) (F G : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
    ξ d q * (liouvilleUntwist F G n (n + (h * q * d : ℕ)) *
      uncutNumericalEdge R eligible h gate d q n (n + (h * q * d : ℕ)))

def freeDeletionRetainedRow {J : ℕ} (P : Fin J → Finset ℕ) (R Q : Finset ℕ)
    (eligible : ℕ → ℕ → Prop) (L K W : ℝ) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (bad : ℤ → Prop)
    (ξ : ℕ → ℕ → ℂ) (F G : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
    ξ d q * (liouvilleUntwist F G n (n + (h * q * d : ℕ)) *
      retainedNumericalEdge P R Q actualPaddingCoefficient eligible L K W
        (fun _ => actualPaddingDegreeCut Q L) h gate (fun z => ¬bad z)
          d q n (n + (h * q * d : ℕ)))

/-- Paper: as:deletion, the finite pointwise cost retains
arbitrary fixed complex edge phases and an arbitrary deleted event.
-/
theorem freeDeletionComplexRowBound {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i k, k ≠ i → Disjoint (P i) (P k))
    (R Q : Finset ℕ) (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (bad : ℤ → ℤ → Prop) (j : ℤ) (ξ : ℕ → ℕ → ℂ)
    (hξ : ∀ d ∈ primeTupleDivisors P, ∀ q ∈ R, ‖ξ d q‖ ≤ 1)
    (F G : ℤ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hsub : ∀ d ∈ primeTupleDivisors P, ∀ q ∈ R,
      eligible j d q → actualPaddingBin η (c d) j q) (n : ℤ) :
    ‖freeDeletionUncutRow P R (eligible j) h gate ξ F G n -
      freeDeletionRetainedRow P R Q (eligible j) L K W h gate (bad j) ξ F G n‖ ≤
      ∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        (positiveDeletionAtom (primeTuplePool P) Q R η c L K W eligible bad j d q n +
         positiveDeletionAtom (primeTuplePool P) Q R η c L K W eligible bad j d q
           (n + (h * q * d : ℕ))) := by
  unfold freeDeletionUncutRow freeDeletionRetainedRow
  simp only [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro d hd
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro q hq
  rw [← mul_sub, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hξ d hd q hq)).trans
  exact complex_uncut_sub_retained_edge_le P R Q η c L K W eligible h gate bad j d q n
    (hsub d hd) (primeTupleDivisors_arithmetic P hprime hdisjoint hd).2.1 F G hF hG

/-- Paper: as:deletion, the original integer origin is
arbitrary and both endpoint costs are retained before any model enlargement.
-/
theorem freeDeletionComplexPrefixBound {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i k, k ≠ i → Disjoint (P i) (P k))
    (R Q : Finset ℕ) (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (bad : ℤ → ℤ → Prop) (j : ℤ) (a : ℤ) (N : ℕ) (ξ : ℕ → ℕ → ℂ)
    (hξ : ∀ d ∈ primeTupleDivisors P, ∀ q ∈ R, ‖ξ d q‖ ≤ 1)
    (F G : ℤ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hsub : ∀ d ∈ primeTupleDivisors P, ∀ q ∈ R,
      eligible j d q → actualPaddingBin η (c d) j q) :
    ‖positivePrefix (fun n => freeDeletionUncutRow P R (eligible j) h gate ξ F G
        (a + n)) N / (N : ℂ) -
      positivePrefix (fun n => freeDeletionRetainedRow P R Q (eligible j) L K W h gate
        (bad j) ξ F G (a + n)) N / (N : ℂ)‖ ≤
      (∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        uniformAverage (fun x : Fin N => positiveDeletionAtom (primeTuplePool P) Q R
          η c L K W eligible bad j d q (a + ((x.val + 1 : ℕ) : ℤ)))) +
      (∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        uniformAverage (fun x : Fin N => positiveDeletionAtom (primeTuplePool P) Q R
          η c L K W eligible bad j d q
            (a + ((x.val + 1 : ℕ) : ℤ) + (h * q * d : ℕ)))) := by
  have hp := normalized_prefix_difference_le _ _ _ N (fun n =>
    freeDeletionComplexRowBound P hprime hdisjoint R Q η c L K W eligible h gate bad
      j ξ hξ F G hF hG hsub (a + n))
  apply hp.trans_eq
  have hadd (f g : Fin N → ℝ) : uniformAverage (fun x => f x + g x) =
      uniformAverage f + uniformAverage g := by
    simp only [uniformAverage, sum_add_distrib, add_div]
  simp only [uniformAverage_finset_sum, hadd, sum_add_distrib]

/-- Paper: as:deletion, this is the sum of the bin norms,
with independent complex coefficients and prefix lengths in each bin.
-/
theorem freeDeletionComplexBinNormSum {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i k, k ≠ i → Disjoint (P i) (P k))
    (R Q : Finset ℕ) (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (bad : ℤ → ℤ → Prop) (bins : Finset ℤ) (a : ℤ → ℤ) (N : ℤ → ℕ)
    (ξ : ℤ → ℕ → ℕ → ℂ)
    (hξ : ∀ j ∈ bins, ∀ d ∈ primeTupleDivisors P, ∀ q ∈ R, ‖ξ j d q‖ ≤ 1)
    (F G : ℤ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hsub : ∀ j ∈ bins, ∀ d ∈ primeTupleDivisors P, ∀ q ∈ R,
      eligible j d q → actualPaddingBin η (c d) j q) :
    (∑ j ∈ bins, ‖positivePrefix (fun n => freeDeletionUncutRow P R (eligible j) h gate
        (ξ j) F G (a j + n)) (N j) / (N j : ℂ) -
      positivePrefix (fun n => freeDeletionRetainedRow P R Q (eligible j) L K W h gate
        (bad j) (ξ j) F G (a j + n)) (N j) / (N j : ℂ)‖) ≤
      (∑ j ∈ bins, ∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        uniformAverage (fun x : Fin (N j) => positiveDeletionAtom (primeTuplePool P) Q R
          η c L K W eligible bad j d q (a j + ((x.val + 1 : ℕ) : ℤ)))) +
      (∑ j ∈ bins, ∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        uniformAverage (fun x : Fin (N j) => positiveDeletionAtom (primeTuplePool P) Q R
          η c L K W eligible bad j d q
            (a j + ((x.val + 1 : ℕ) : ℤ) + (h * q * d : ℕ)))) := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  exact freeDeletionComplexPrefixBound P hprime hdisjoint R Q η c L K W eligible h gate
    bad j (a j) (N j) (ξ j) (hξ j hj) F G hF hG (hsub j hj)

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.freeDeletionComplexRowBound
#print axioms LambertDigits.Foundations.Analytic.freeDeletionComplexPrefixBound
#print axioms LambertDigits.Foundations.Analytic.freeDeletionComplexBinNormSum
