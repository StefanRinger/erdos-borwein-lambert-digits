import LambertDigits.NumberFields.Binary.Law.LowFrequencyActiveArith

/-!
# Exact height correction for a fixed small-prime part

The large component is squarefree at all primes and avoids the exceptional
set. Only the active first exponents then change. The local height
correction remains an integer even when E(1) is nonzero.
-/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

def localHeightCorrection (n : ℕ) : ℤ :=
  (d.exponent n : ℤ) - (t : ℤ) * d.activeOmega n

/-- Every squarefree ordinary quotient leaves the signed correction fixed. -/
theorem local_height_correction_mul_squarefree {A q : ℕ}
    (hcop : A.Coprime q) (hq : Squarefree q)
    (hS : ∀ p ∈ d.factors.S₀, ¬p ∣ q) :
    d.localHeightCorrection (A * q) = d.localHeightCorrection A := by
  unfold localHeightCorrection
  rw [d.exponent_mul_squarefree hcop hq hS, d.activeOmega_add_coprime hcop]
  push_cast
  ring

/-- Two sources in the same small-factor class have the exact active
exponent difference. No equality of the full and active omega counts is used. -/
theorem exponent_difference_equal_small_part {A q q' : ℕ}
    (hcop : A.Coprime q) (hcop' : A.Coprime q')
    (hq : Squarefree q) (hq' : Squarefree q')
    (hS : ∀ p ∈ d.factors.S₀, ¬p ∣ q)
    (hS' : ∀ p ∈ d.factors.S₀, ¬p ∣ q') :
    (d.exponent (A * q') : ℤ) - d.exponent (A * q) =
      (t : ℤ) * ((d.activeOmega (A * q') : ℤ) - d.activeOmega (A * q)) := by
  have h := (d.local_height_correction_mul_squarefree hcop' hq' hS').trans
    (d.local_height_correction_mul_squarefree hcop hq hS).symm
  unfold localHeightCorrection at h
  linear_combination h

/-- On equal local correction classes the actual physical height has
exactly the same collisions as its active proxy, for every slope r. -/
theorem height_collision_iff_active_collision {n m : ℕ}
    (hlocal : d.localHeightCorrection n = d.localHeightCorrection m) (r : ℕ) :
    ((r : ℤ) * n - d.exponent n = (r : ℤ) * m - d.exponent m) ↔
      ((r : ℤ) * n - (t : ℤ) * d.activeOmega n =
        (r : ℤ) * m - (t : ℤ) * d.activeOmega m) := by
  unfold localHeightCorrection at hlocal
  constructor <;> intro h <;> linarith

/-- The mark is constant on the same small-factor class. -/
theorem unit_mark_equal_small_part {A q q' : ℕ}
    (hcop : A.Coprime q) (hcop' : A.Coprime q')
    (hq : Squarefree q) (hq' : Squarefree q')
    (hS : ∀ p ∈ d.factors.S₀, ¬p ∣ q)
    (hS' : ∀ p ∈ d.factors.S₀, ¬p ∣ q') :
    d.unitMark (A * q) = d.unitMark (A * q') :=
  (d.unitMark_mul_squarefree hcop hq hS).trans
    (d.unitMark_mul_squarefree hcop' hq' hS').symm

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData

#print axioms LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.local_height_correction_mul_squarefree
#print axioms LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.exponent_difference_equal_small_part
#print axioms LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.height_collision_iff_active_collision
#print axioms LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.unit_mark_equal_small_part
