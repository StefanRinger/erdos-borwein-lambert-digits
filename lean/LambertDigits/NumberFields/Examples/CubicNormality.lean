import LambertDigits.NumberFields.Examples.CubicValues
import LambertDigits.NumberFields.Binary.Endpoints

/-! # The complete normality criterion for non-Galois cubic fields

`rem:field-examples`, the existing all-base field
classification is applied to the newly computed cubic value set.
-/

noncomputable section
open Finset LambertDigits.NumberFields.Ideals LambertDigits.Resonance.Geometry.Converse
open scoped Classical NumberField

namespace LambertDigits.NumberFields.Examples

/-- The two cubic active values have a common resonance exactly at
the integer powers of two. -/
theorem cubic_values_independent_iff_not_power {B : ℕ} (hB : 2 ≤ B) :
    (∃ v ∈ ({2, 4} : Finset ℕ), MultiplicativelyIndependent v B) ↔
      ¬ ∃ e : ℕ, B = 2^e := by
  constructor
  · rintro ⟨v, hv, hind⟩ ⟨e, he⟩
    have hepos : 0 < e := by
      by_contra hn
      have hezero : e = 0 := by omega
      simp [hezero] at he
      omega
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hind e 1 hepos (by decide) (by simpa only [pow_one] using he.symm)
    · apply hind e 2 hepos (by decide)
      calc
        (4 : ℕ)^e = (2^2)^e := rfl
        _ = 2^(2*e) := (pow_mul _ _ _).symm
        _ = 2^(e*2) := by rw [Nat.mul_comm]
        _ = (2^e)^2 := pow_mul _ _ _
        _ = B^2 := by rw [he]
  · intro hnot
    have hind := (LambertDigits.MultiValue.Model.independent_two_iff_not_power hB).mpr hnot
    refine ⟨2, by simp, ?_⟩
    intro u v hu hv he
    exact hind v u hv hu he.symm

/-- `rem:field-examples`: a non-Galois cubic ideal Lambert
series is normal exactly outside the integer powers of two, including
the exceptional binary base itself.
-/
theorem nonGalois_cubic_normal_iff (K : Type*) [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 3) (hNG : ¬ IsGalois ℚ K)
    (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K B) ↔
      ¬ ∃ e : ℕ, B = 2^e := by
  rw [LambertDigits.NumberFields.Binary.idealLambert_normal_iff_independent_all_bases K B hB,
    nonGalois_cubic_active_values K hdegree hNG]
  exact cubic_values_independent_iff_not_power hB

end LambertDigits.NumberFields.Examples
