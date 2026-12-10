import LambertDigits.Certificates.E2LargePrimeWeights

/-! Additive natural certificates for the two large-prime sums. The upper atom
uses floor+1, so no divisibility hypothesis or equality with a ceiling is needed. -/

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

def e2LargePrimeSquareGridSum (D : ℕ) (ps : List ℕ) : ℕ :=
  (ps.map (fun p => D / p ^ 2 + 1)).sum

def e2LargePrimeThirdGridSum (D : ℕ) (ps : List ℕ) : ℕ :=
  (ps.map (fun p => D * (p - 1) / p ^ 3)).sum

theorem e2LargePrimeSquareGridSum_append (D : ℕ) (xs ys : List ℕ) :
    e2LargePrimeSquareGridSum D (xs ++ ys) =
      e2LargePrimeSquareGridSum D xs + e2LargePrimeSquareGridSum D ys := by
  simp [e2LargePrimeSquareGridSum]

theorem e2LargePrimeThirdGridSum_append (D : ℕ) (xs ys : List ℕ) :
    e2LargePrimeThirdGridSum D (xs ++ ys) =
      e2LargePrimeThirdGridSum D xs + e2LargePrimeThirdGridSum D ys := by
  simp [e2LargePrimeThirdGridSum]

/-- Strict upward rounding of a reciprocal square. -/
theorem e2LargePrimeSquareAtom_le (D p : ℕ) (hD : 0 < D) (hp : 0 < p) :
    (1 : ℚ) / (p : ℚ)^2 ≤ ((D / p^2 + 1 : ℕ) : ℚ) / D := by
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have h : (D : ℚ) ≤ (p : ℚ)^2 * ((D / p^2 + 1 : ℕ) : ℚ) := by
    exact_mod_cast (Nat.le_of_lt (Nat.lt_mul_div_succ D (pow_pos hp 2)))
  apply (div_le_div_iff₀ (pow_pos hp' 2) hD').mpr
  simpa only [one_mul, mul_one, mul_comm] using h

/-- A duplicate-free list certificate gives an upper bound for the actual finite
prime reciprocal-square sum. -/
theorem e2LargePrimeSquareSum_le_grid (D : ℕ) (hD : 0 < D) (ps : List ℕ)
    (hnd : ps.Nodup) (hpos : ∀ p ∈ ps, 0 < p) :
    e2LargePrimeSquareSum ps.toFinset ≤ (e2LargePrimeSquareGridSum D ps : ℚ) / D := by
  unfold e2LargePrimeSquareSum
  calc
    _ ≤ ∑ p ∈ ps.toFinset, ((D / p^2 + 1 : ℕ) : ℚ) / D := by
      apply sum_le_sum
      intro p hp
      exact e2LargePrimeSquareAtom_le D p hD (hpos p (List.mem_toFinset.mp hp))
    _ = _ := by
      rw [← sum_div, ← Nat.cast_sum, List.sum_toFinset _ hnd]
      rfl

/-- The downward-rounded third-power sum is a genuine lower bound. -/
theorem e2LargePrimeThirdGridSum_le (D : ℕ) (hD : 0 < D) (ps : List ℕ)
    (hnd : ps.Nodup) (hpos : ∀ p ∈ ps, 0 < p) :
    (e2LargePrimeThirdGridSum D ps : ℚ) / D ≤ e2LargePrimeThirdSum ps.toFinset := by
  unfold e2LargePrimeThirdSum
  calc
    _ = ∑ p ∈ ps.toFinset, ((D * (p - 1) / p^3 : ℕ) : ℚ) / D := by
      rw [← sum_div, ← Nat.cast_sum, List.sum_toFinset _ hnd]
      rfl
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      simpa using e2RoundedPrimeAtom_le D p 2 hD (hpos p (List.mem_toFinset.mp hp))

#print axioms e2LargePrimeSquareSum_le_grid
#print axioms e2LargePrimeThirdGridSum_le

end LambertDigits.Certificates
