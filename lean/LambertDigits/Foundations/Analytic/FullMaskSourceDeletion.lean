import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.SourceDeletionTerms

/-! The integer source decomposition with independent row and density catalogs. -/
noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:deletion, the full-rho endpoint cost splits
before any enlargement, regardless of the size of the full density catalog.
-/
theorem fullMaskSourceDeletionSplit (P Q D R mask : Finset ℕ) (bins : Finset ℤ)
    (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (bad : ℤ → ℤ → Prop)
    (he : ∀ j ∈ bins, ∀ d ∈ D, ∀ q ∈ R,
      eligible j d q → actualPaddingBin η (c d) j q)
    (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ) :
    (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, uniformAverage (fun x : Fin (N j) =>
      positiveDeletionAtom P Q mask η c L K W eligible bad j d q ((a j + x.val : ℤ) + site j d q))) ≤
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, uniformAverage (fun x : Fin (N j) =>
        paddingRejectionAtom Q d.primeFactors mask (actualPaddingBin η (c d) j) L K q
          ((a j + x.val : ℤ) + site j d q))) +
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (actualPaddingBin η (c d) j),
        uniformAverage (fun x : Fin (N j) =>
          positiveDegreeCost P d.primeFactors W q ((a j + x.val : ℤ) + site j d q))) +
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (eligible j d),
        uniformAverage (fun x : Fin (N j) =>
          actualPaddingCoefficient q * positivePrimeWeight d.primeFactors ((a j + x.val : ℤ) + site j d q) *
            if (q : ℤ) ∣ ((a j + x.val : ℤ) + site j d q) ∧ bad j ((a j + x.val : ℤ) + site j d q)
              then 1 else 0)) := by
  have hi (j : ℤ) (pred : Prop) (f : Fin (N j) → ℝ) :
      uniformAverage (fun x => if pred then f x else 0) =
        if pred then uniformAverage f else 0 := by
    by_cases hp : pred <;> simp only [hp, ite_true, ite_false]
    simp only [uniformAverage, sum_const_zero, zero_div]
  have hs (j : ℤ) (hj : j ∈ bins) (d : ℕ) (hd : d ∈ D) (q : ℕ) (hq : q ∈ R) :=
    uniformAverage_mono (fun x : Fin (N j) =>
      positiveDeletionAtom_le P Q mask η c L K W eligible bad j d q
        ((a j + x.val : ℤ) + site j d q) (he j hj d hd q hq))
  have hadd (j : ℤ) (f g k : Fin (N j) → ℝ) :
      uniformAverage (fun x => f x + g x + k x) =
        uniformAverage f + uniformAverage g + uniformAverage k := by
    simp only [uniformAverage, sum_add_distrib, add_div]
  simp only [hadd, hi] at hs
  have hs' := sum_le_sum (fun j hj => sum_le_sum (fun d hd =>
    sum_le_sum (fun q hq => hs j hj d hd q hq)))
  simp only [sum_add_distrib] at hs'
  simpa only [sum_filter] using hs'

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.fullMaskSourceDeletionSplit
