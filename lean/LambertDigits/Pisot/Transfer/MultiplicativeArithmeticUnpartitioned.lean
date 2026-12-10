import LambertDigits.Pisot.Transfer.ActiveStructure
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.UnpartitionedPositions

/-!
# A rough positive member is unshared by every signed row

This extends the existing rough-site uniqueness to arbitrary integer
positions in the other row. In particular, none of the nonpositive
contracting read positions can be a selected positive member.
-/

noncomputable section
open Finset LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false

theorem rough_offset_unique_against_signed_row {D e d s j : ℕ}
    (he : e ∈ Ioc (D / 2) D) (hd : d ∈ Ioc (D / 2) D)
    (hR : RoughAt D (ceilIndex e s + j)) (u : ℤ)
    (heq : activeRowsOffset d s u = (ceilingSourceOffset e s j : ℤ)) :
    d = e ∧ u = (j : ℤ) := by
  have he0 : 0 < e := by have := (mem_Ioc.mp he).1; omega
  have hd0 : 0 < d := by have := (mem_Ioc.mp hd).1; omega
  have hsource := active_rows_offset_source_identity hd0 (mem_Ioc.mp hd).2
    (Nat.ModEq.refl s : Nat.ModEq (frameworkModulus D) s s) u
  rw [heq] at hsource
  have headd : (s : ℤ) + (ceilingSourceOffset e s j : ℤ) =
      ((e * (ceilIndex e s + j) : ℕ) : ℤ) := by
    exact_mod_cast (ceilingSourceOffset_self_numerator he0 s j).symm
  rw [headd] at hsource
  have hdiv : d ∣ e * (ceilIndex e s + j) := by
    have hz : (d : ℤ) ∣ ((e * (ceilIndex e s + j) : ℕ) : ℤ) := by
      rw [hsource]
      exact dvd_mul_right _ _
    exact_mod_cast hz
  have hde := rough_unique_dilation he hd hR hdiv
  subst d
  refine ⟨rfl, ?_⟩
  have hez : (e : ℤ) ≠ 0 := by exact_mod_cast he0.ne'
  have heqmul : (e : ℤ) * ((ceilIndex e s : ℤ) + (j : ℤ)) =
      (e : ℤ) * ((ceilIndex e s : ℤ) + u) := by
    simpa only [Nat.cast_mul, Nat.cast_add, activeRowsValue,
      Roughness.ceilIndex, ceilIndex] using hsource
  have hh := mul_left_cancel₀ hez heqmul
  omega

theorem rough_positive_offset_ne_backward_row {D e d s j : ℕ}
    (he : e ∈ Ioc (D / 2) D) (hd : d ∈ Ioc (D / 2) D)
    (hR : RoughAt D (ceilIndex e s + j)) (hj : 0 < j)
    (u : ℤ) (hu : u ≤ 0) :
    activeRowsOffset d s u ≠ (ceilingSourceOffset e s j : ℤ) := by
  intro heq
  have hh := (rough_offset_unique_against_signed_row he hd hR u heq).2
  omega

#print axioms rough_offset_unique_against_signed_row
#print axioms rough_positive_offset_ne_backward_row

end LambertDigits.Pisot.Transfer
