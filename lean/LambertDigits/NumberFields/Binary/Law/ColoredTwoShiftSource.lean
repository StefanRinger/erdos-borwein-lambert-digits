import LambertDigits.NumberFields.Binary.Law.ColoredTwoShiftExpectation
import LambertDigits.NumberFields.Binary.Law.PoissonDifference

/-! # The complete two-site class vector and its weighted difference

all class means and all integer prime weights are
retained. The exact source is reindexed, rather than replaced by moments.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses LambertDigits.Collision
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law

variable {ι : Type} [Fintype ι]

/-- The literal weighted count of the primes dividing the integer. -/
def weightedWindowCount (P : Finset ℕ) (color : ℕ → ι) (weight : ι → ℕ)
    (n : ℕ) : ℕ := ∑ p ∈ P, if p ∣ n then weight (color p) else 0

/-- The integer difference of the two literal weighted prime counts. -/
def weightedWindowDifference (P : Finset ℕ) (color : ℕ → ι) (weight : ι → ℕ)
    (n b : ℕ) : ℤ :=
  (weightedWindowCount P color weight (n + b) : ℤ) - weightedWindowCount P color weight n

/-- The actual mean for every class, including classes with zero mean. -/
def coloredMeans (P : Finset ℕ) (color : ℕ → ι) (i : ι) : ℝ :=
  colorMean P (fun p => color p.val) i

theorem colored_means_nonneg (P : Finset ℕ) (color : ℕ → ι) (i : ι) :
    0 ≤ coloredMeans P color i := color_mean_nonneg P _ i

/-- The class vector sums to the genuine weighted prime count. -/
theorem weighted_color_count (T P : Finset ℕ) (color : ℕ → ι) (weight : ι → ℕ)
    (n : ℕ) (t : Offset T) :
    (∑ i, weight i * colorCount T P (fun p => color p.val) n (t, i)) =
      weightedWindowCount P color weight (n + t.val) := by
  unfold colorCount colorSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ p : ↥P, if p.val ∣ n + t.val then weight (color p.val) else 0 := by
      apply sum_congr rfl
      intro p _
      by_cases hp : p.val ∣ n + t.val
      · simp [primePatterns, hp, mul_ite]
      · simp [primePatterns, hp]
    _ = _ := Finset.sum_coe_sort P
      (fun p => if p ∣ n + t.val then weight (color p) else 0)

/-- Reindex the two sites as the actual independent left and right vectors. -/
def coloredTwoSourceEquiv {b : ℕ} (hb : b ≠ 0) :
    (Offset (twoShiftSet b) × ι → ℕ) ≃ WeightedPoisson.Source ι where
  toFun z bi := z (if bi.1 then twoShiftRight b else twoShiftZero b, bi.2)
  invFun z ti := if ti.1.val = 0 then z (false, ti.2) else z (true, ti.2)
  left_inv := by
    intro z
    funext ti
    rcases ti with ⟨t, i⟩
    rcases mem_two_shift_set.mp t.property with ht | ht
    · have he : t = twoShiftZero b := Subtype.ext ht
      subst t
      simp [twoShiftZero]
    · have he : t = twoShiftRight b := Subtype.ext ht
      subst t
      simp [twoShiftRight, hb]
  right_inv := by
    intro z
    funext bi
    rcases bi with ⟨b', i⟩
    cases b' <;> simp [twoShiftZero, twoShiftRight, hb]

/-- The product mass is unchanged by the complete vector reindexing. -/
theorem colored_two_product_mass {b : ℕ} (hb : b ≠ 0)
    (P : Finset ℕ) (color : ℕ → ι) (z : Offset (twoShiftSet b) × ι → ℕ) :
    (∏ ti : Offset (twoShiftSet b) × ι,
      PaperParameter.poissonMass (coloredMeans P color ti.2) (z ti)) =
    (WeightedPoisson.sourceLaw (coloredMeans P color) (colored_means_nonneg P color)).mass
      (coloredTwoSourceEquiv hb z) := by
  change _ = ∏ bi : Bool × ι,
    poissonWeight (coloredMeans P color bi.2) ((coloredTwoSourceEquiv hb z) bi)
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type, two_shift_prod hb]
  simp only [Fintype.prod_bool, coloredTwoSourceEquiv, Equiv.coe_fn_mk,
    Bool.false_eq_true, if_false, if_true]
  exact mul_comm _ _

/-- The weighted observable of the full arithmetic source is exact. -/
theorem colored_two_difference {b : ℕ} (hb : b ≠ 0)
    (P : Finset ℕ) (color : ℕ → ι) (weight : ι → ℕ) (n : ℕ) :
    WeightedPoisson.difference weight (coloredTwoSourceEquiv hb
      (colorCount (twoShiftSet b) P (fun p => color p.val) n)) =
      weightedWindowDifference P color weight n b := by
  unfold WeightedPoisson.difference
  simp only [coloredTwoSourceEquiv, Equiv.coe_fn_mk, Bool.false_eq_true,
    if_false, if_true, mul_sub, sum_sub_distrib]
  have hr := congrArg (fun x : ℕ => (x : ℤ))
    (weighted_color_count (twoShiftSet b) P color weight n (twoShiftRight b))
  have hl := congrArg (fun x : ℕ => (x : ℤ))
    (weighted_color_count (twoShiftSet b) P color weight n (twoShiftZero b))
  push_cast at hr hl
  rw [hr, hl]
  rfl

/-- Every bounded or unbounded observable has the same exact Poisson sum
after the bijective reindexing of its full source. -/
theorem colored_poisson_mean_two {b : ℕ} (hb : b ≠ 0)
    (P : Finset ℕ) (color : ℕ → ι) (weight : ι → ℕ) (F : ℤ → ℂ) :
    coloredPoissonMean (twoShiftSet b) P (fun p => color p.val)
      (fun z => F (WeightedPoisson.difference weight (coloredTwoSourceEquiv hb z))) =
    WeightedPoisson.mean weight (coloredMeans P color) (colored_means_nonneg P color) F := by
  unfold coloredPoissonMean WeightedPoisson.mean complexMean
  change (∑' z, ((∏ ti : Offset (twoShiftSet b) × ι,
    PaperParameter.poissonMass (coloredMeans P color ti.2) (z ti) : ℝ) : ℂ) *
      F (WeightedPoisson.difference weight (coloredTwoSourceEquiv hb z))) = _
  simp_rw [colored_two_product_mass hb P color]
  exact (coloredTwoSourceEquiv (ι := ι) hb).tsum_eq
    (fun z : WeightedPoisson.Source ι =>
      ((WeightedPoisson.sourceLaw (coloredMeans P color)
        (colored_means_nonneg P color)).mass z : ℂ) *
          F (WeightedPoisson.difference weight z))

#print axioms colored_two_difference
#print axioms colored_poisson_mean_two
end LambertDigits.NumberFields.Binary.Law
