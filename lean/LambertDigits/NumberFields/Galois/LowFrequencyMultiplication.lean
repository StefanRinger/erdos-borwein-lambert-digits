import LambertDigits.NumberFields.Galois.LowFrequencyFiniteHeights

/-!
# A multiplication adapter for every rational resonance slope

The new active prime set changes only the finite correction count at
prime divisors of r. The actual source multiplication and finite valuation
decoding remain the same as in the existing development.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Binary.FiniteEncoding

variable {c t : ℕ} (d : PartiallyActiveData c t)

def activeMultiplicationCorrection (r n : ℕ) : ℕ :=
  ((r.primeFactors \ n.primeFactors).filter (fun p => p ∈ d.factors.P₀)).card

theorem active_omega_mul_add_correction {r n : ℕ} (hr : r ≠ 0) (hn : n ≠ 0) :
    d.activeOmega (r * n) = d.activeOmega n + d.activeMultiplicationCorrection r n := by
  unfold activeOmega activeMultiplicationCorrection
  rw [Nat.primeFactors_mul hr hn]
  have he : ((r.primeFactors ∪ n.primeFactors).filter (fun p => p ∈ d.factors.P₀)) =
      (n.primeFactors.filter (fun p => p ∈ d.factors.P₀)) ∪
        ((r.primeFactors \ n.primeFactors).filter (fun p => p ∈ d.factors.P₀)) := by
    ext p
    simp only [mem_filter, mem_union, mem_sdiff]
    tauto
  rw [he, card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro p hp hp'
  exact (mem_sdiff.mp (mem_filter.mp hp').1).2 (mem_filter.mp hp).1

/-- The full physical height becomes the slope-one height at r*n plus a
finite local shift. This is an equality of integers, without floor loss. -/
theorem active_physical_height_multiplied {r n : ℕ}
    (hr : r ≠ 0) (hn : n ≠ 0) :
    (r : ℤ) * n - (t : ℤ) * d.activeOmega n =
      ((r * n : ℕ) : ℤ) - (t : ℤ) * d.activeOmega (r * n) +
        (t : ℤ) * d.activeMultiplicationCorrection r n := by
  rw [d.active_omega_mul_add_correction hr hn]
  push_cast
  ring

/-- The finite record at the multiplied source determines precisely
which active prime factors of r were absent from the original source. -/
theorem active_multiplication_correction_eq_of_multiplied_config
    {F : Finset ℕ} {r n m k : ℕ} (hr : r ≠ 0) (hn : n ≠ 0) (hm : m ≠ 0)
    (hF : r.primeFactors ⊆ F) (hbudget : ∀ p ∈ r.primeFactors, r.factorization p ≤ k)
    (hcfg : finiteValuationConfig F F k (r * n) =
      finiteValuationConfig F F k (r * m)) :
    d.activeMultiplicationCorrection r n = d.activeMultiplicationCorrection r m := by
  apply congrArg Finset.card
  ext p
  by_cases hp : p ∈ r.primeFactors
  · have he := congrArg (fun f : FiniteValuationConfig F F k =>
        (f ⟨p, hF hp⟩).val) hcfg
    simp only [finiteValuationConfig, valuationCategory, if_pos (hF hp),
      Nat.factorization_mul hr hn, Nat.factorization_mul hr hm, Finsupp.add_apply] at he
    have hz : n.factorization p = 0 ↔ m.factorization p = 0 := by
      have hb := hbudget p hp
      omega
    have hpn : p ∈ n.primeFactors ↔ p ∈ m.primeFactors := by
      rw [← Nat.support_factorization, ← Nat.support_factorization,
        Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      exact not_congr hz
    simp only [mem_filter, mem_sdiff, hpn]
  · simp only [mem_filter, mem_sdiff, hp, false_and]

/-- Equal multiplied configurations therefore transport physical active
collisions to the actual slope-one collision relation. -/
theorem active_physical_collision_iff_multiplied
    {r n m : ℕ} (hr : r ≠ 0) (hn : n ≠ 0) (hm : m ≠ 0)
    (hcor : d.activeMultiplicationCorrection r n =
      d.activeMultiplicationCorrection r m) :
    ((r : ℤ) * n - (t : ℤ) * d.activeOmega n =
      (r : ℤ) * m - (t : ℤ) * d.activeOmega m) ↔
      (((r * n : ℕ) : ℤ) - (t : ℤ) * d.activeOmega (r * n) =
        ((r * m : ℕ) : ℤ) - (t : ℤ) * d.activeOmega (r * m)) := by
  rw [d.active_physical_height_multiplied hr hn,
    d.active_physical_height_multiplied hr hm, hcor]
  exact add_right_cancel_iff

end LambertDigits.NumberFields.Galois.PartiallyActiveData

#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.active_omega_mul_add_correction
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.active_multiplication_correction_eq_of_multiplied_config
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.active_physical_collision_iff_multiplied
