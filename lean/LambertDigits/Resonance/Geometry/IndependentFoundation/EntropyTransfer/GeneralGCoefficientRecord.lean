import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Profile
import Mathlib.Data.Real.Basic

/-!
# The actual repeated-exponent record for a general multiplicative profile

The record contains only two multisets of positive integer exponents:
all outside exponents, and inside exponents at least two. It contains no
inside singleton count and no prime identities. Nevertheless its explicit
product reconstructs the original coefficient after the actual number of
positive inside exponents has been extracted as a power of G(1).

Only G(0)=1 and G(1)=a≠0 are used. Higher values of G may vanish or have
either sign; no cancellation by a higher G-value occurs. The finite support
may be fixed before the arithmetic sample, with zero exponents allowed.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset
open scoped Classical
noncomputable section

/-- Prime identities and inside singleton counts are deliberately absent. -/
structure GCoefficientRecord where
  outsidePositive : Multiset ℕ
  insideRepeated : Multiset ℕ
  deriving DecidableEq

variable {ι : Type*} [DecidableEq ι]

/-- The actual count of distinct marked factors that occur positively. -/
def insidePositiveCount (P inside : Finset ι) (v : ι → ℕ) : ℕ :=
  (P.filter fun p => p ∈ inside ∧ 0 < v p).card

/-- The raw record uses actual exponent multisets, retaining multiplicity. -/
def generalGCoefficientRecord (P inside : Finset ι) (v : ι → ℕ) :
    GCoefficientRecord where
  outsidePositive := ((P.filter fun p => p ∉ inside ∧ 0 < v p).val).map v
  insideRepeated := ((P.filter fun p => p ∈ inside ∧ 2 ≤ v p).val).map v

/-- Explicit products of the recorded exponents; this is not defined by
dividing the original coefficient by a power of a. -/
def GCoefficientRecord.correction (w : GCoefficientRecord) (G : ℕ → ℝ) (a : ℝ) : ℝ :=
  (w.outsidePositive.map G).prod * (w.insideRepeated.map fun r => G r / a).prod

theorem generalGCoefficientRecord_correction (P inside : Finset ι)
    (v : ι → ℕ) (G : ℕ → ℝ) (a : ℝ) :
    (generalGCoefficientRecord P inside v).correction G a =
      (∏ p ∈ P.filter (fun p => p ∉ inside ∧ 0 < v p), G (v p)) *
      ∏ p ∈ P.filter (fun p => p ∈ inside ∧ 2 ≤ v p), G (v p) / a := by
  simp only [GCoefficientRecord.correction, generalGCoefficientRecord,
    Multiset.map_map, Function.comp_def, prod_map_val]

theorem generalGCoefficientRecord_outside_positive (P inside : Finset ι)
    (v : ι → ℕ) {r : ℕ}
    (hr : r ∈ (generalGCoefficientRecord P inside v).outsidePositive) : 0 < r := by
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hr
  exact (mem_filter.mp (show p ∈ P.filter (fun p => p ∉ inside ∧ 0 < v p) from hp)).2.2

theorem generalGCoefficientRecord_inside_repeated (P inside : Finset ι)
    (v : ι → ℕ) {r : ℕ}
    (hr : r ∈ (generalGCoefficientRecord P inside v).insideRepeated) : 2 ≤ r := by
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hr
  exact (mem_filter.mp (show p ∈ P.filter (fun p => p ∈ inside ∧ 2 ≤ v p) from hp)).2.2

private theorem generalG_single_factor (inside : Finset ι) (v : ι → ℕ)
    (G : ℕ → ℝ) (a : ℝ) (ha : a ≠ 0) (hG0 : G 0 = 1) (hG1 : G 1 = a) (p : ι) :
    G (v p) =
      (if p ∈ inside ∧ 0 < v p then a else 1) *
      (if p ∉ inside ∧ 0 < v p then G (v p) else 1) *
      (if p ∈ inside ∧ 2 ≤ v p then G (v p) / a else 1) := by
  by_cases hi : p ∈ inside
  · by_cases hv0 : v p = 0
    · simp [hi, hv0, hG0]
    · by_cases hv1 : v p = 1
      · simp [hi, hv1, hG1]
      · have hv2 : 2 ≤ v p := by omega
        simp [hi, hv2, show 0 < v p by omega]
        field_simp
  · by_cases hv0 : v p = 0
    · simp [hi, hv0, hG0]
    · simp [hi, show 0 < v p by omega]

/-- Exact general-G factorization from the actual two-multiset record. -/
theorem generalG_coefficient_factorization (P inside : Finset ι) (v : ι → ℕ)
    (G : ℕ → ℝ) (a : ℝ) (ha : a ≠ 0) (hG0 : G 0 = 1) (hG1 : G 1 = a) :
    (∏ p ∈ P, G (v p)) = a ^ insidePositiveCount P inside v *
      (generalGCoefficientRecord P inside v).correction G a := by
  rw [generalGCoefficientRecord_correction, insidePositiveCount]
  calc
    (∏ p ∈ P, G (v p)) =
        ∏ p ∈ P,
          (if p ∈ inside ∧ 0 < v p then a else 1) *
          (if p ∉ inside ∧ 0 < v p then G (v p) else 1) *
          (if p ∈ inside ∧ 2 ≤ v p then G (v p) / a else 1) :=
      prod_congr rfl fun p _ => generalG_single_factor inside v G a ha hG0 hG1 p
    _ = _ := by
      rw [prod_mul_distrib, prod_mul_distrib, ← prod_filter, ← prod_filter,
        ← prod_filter, prod_const]
      ring

/-- A frozen record determines the residual coefficient even if the
number of inside singleton factors changes. -/
theorem generalG_coefficient_factorization_of_record
    (P inside : Finset ι) (v : ι → ℕ) (w : GCoefficientRecord)
    (hw : generalGCoefficientRecord P inside v = w)
    (G : ℕ → ℝ) (a : ℝ) (ha : a ≠ 0) (hG0 : G 0 = 1) (hG1 : G 1 = a) :
    (∏ p ∈ P, G (v p)) = a ^ insidePositiveCount P inside v * w.correction G a := by
  rw [← hw]
  exact generalG_coefficient_factorization P inside v G a ha hG0 hG1

/-- Two arithmetic configurations with the same actual exponent record
have the same explicit correction; the extracted counts may differ. -/
theorem generalG_coefficient_ratio_eq_of_record
    (P inside : Finset ι) (v v' : ι → ℕ)
    (hw : generalGCoefficientRecord P inside v = generalGCoefficientRecord P inside v')
    (G : ℕ → ℝ) (a : ℝ) (ha : a ≠ 0) (hG0 : G 0 = 1) (hG1 : G 1 = a) :
    (∏ p ∈ P, G (v p)) / a ^ insidePositiveCount P inside v =
      (∏ p ∈ P, G (v' p)) / a ^ insidePositiveCount P inside v' := by
  rw [generalG_coefficient_factorization P inside v G a ha hG0 hG1,
    generalG_coefficient_factorization P inside v' G a ha hG0 hG1, hw]
  simp only [mul_div_cancel_left₀ _ (pow_ne_zero _ ha)]

/-- Enlarging to a fixed finite support adds only factors G(0)=1. -/
theorem profileProduct_eq_fixed_support (G : ℕ → ℕ) (hG0 : G 0 = 1)
    (n : ℕ) (P : Finset ℕ) (hP : n.primeFactors ⊆ P) :
    LambertDigits.Digits.Foundation.Resonant.profileProduct G n = ∏ p ∈ P, G (n.factorization p) := by
  unfold LambertDigits.Digits.Foundation.Resonant.profileProduct
  apply prod_subset hP
  intro p _ hp
  have hz : n.factorization p = 0 := by
    by_contra hn
    have hm : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hn
    exact hp (by simpa only [Nat.support_factorization] using hm)
  rw [hz, hG0]

/-- The literal multiplicative arithmetic coefficient, on a finite prime
support chosen before the sample. No regularity or squarefree premise. -/
theorem profileProduct_generalG_record (G : ℕ → ℕ) (a : ℕ) (ha : 0 < a)
    (hG0 : G 0 = 1) (hG1 : G 1 = a) (n : ℕ) (P inside : Finset ℕ)
    (hP : n.primeFactors ⊆ P) :
    (LambertDigits.Digits.Foundation.Resonant.profileProduct G n : ℝ) =
      (a : ℝ) ^ insidePositiveCount P inside (n.factorization) *
        (generalGCoefficientRecord P inside (n.factorization)).correction
          (fun r => (G r : ℝ)) a := by
  rw [profileProduct_eq_fixed_support G hG0 n P hP, Nat.cast_prod]
  exact generalG_coefficient_factorization P inside n.factorization
    (fun r => (G r : ℝ)) a (by exact_mod_cast ha.ne')
      (by exact_mod_cast hG0) (by exact_mod_cast hG1)

end
end LambertDigits.Digits.Foundation.EntropyTransfer
