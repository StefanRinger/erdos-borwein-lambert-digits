import LambertDigits.Thin.CRTCounting
import LambertDigits.Thin.EulerWeight

/-! # The actual m₀ distribution of Lemma

The sample is exactly `unitResidueSample`; the factor ψ is identified
with the Euler product. No independence is assumed.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

/-- Exact cardinality of the sample of integer representatives coprime to P. -/
theorem unitResidueSample_card {M P : ℕ} (hM : 0 < M) (hP : 0 < P) :
    (unitResidueSample M P).card = M * Nat.totient P := by
  let : NeZero P := ⟨hP.ne'⟩
  let : NeZero (M * P) := ⟨(Nat.mul_pos hM hP).ne'⟩
  have h := int_unit_residue_card_mul (Q := M * P) (P := P) (dvd_mul_left P M)
  have hcast : ((M * P : ℕ) : ℤ) = (M : ℤ) * P := by push_cast; rfl
  change ((Ico (0 : ℤ) ((M : ℤ) * P)).filter fun m => Int.gcd m P = 1).card = _
  rw [hcast] at h
  nlinarith

theorem unitResidueSample_nonempty {M P : ℕ} (hM : 0 < M) (hP : 0 < P) :
    (unitResidueSample M P).Nonempty := by
  apply card_pos.mp
  rw [unitResidueSample_card hM hP]
  exact Nat.mul_pos hM (Nat.totient_pos.mpr hP)

/-- (K4), in the exact notation and finite integer sample of the paper. -/
theorem unitResidueSample_modEq_proportion_le {M z g : ℕ}
    (hM : 0 < M) (hg : 0 < g) (hgMP : g ∣ M * smallPrimeProduct z) (r : ℤ) :
    (((unitResidueSample M (smallPrimeProduct z)).filter fun m₀ =>
      m₀ ≡ r [ZMOD (g : ℤ)]).card : ℝ) /
      (unitResidueSample M (smallPrimeProduct z)).card ≤ smallPrimeWeight z g / g := by
  let P := smallPrimeProduct z
  have hP : 0 < P := smallPrimeProduct_pos z
  let : NeZero P := ⟨hP.ne'⟩
  let : NeZero g := ⟨hg.ne'⟩
  let : NeZero (M * P) := ⟨(Nat.mul_pos hM hP).ne'⟩
  have h := int_unit_residue_class_proportion_le (Q := M * P) (P := P)
    (dvd_mul_left P M) hgMP r
  have hweight : (Nat.gcd P g : ℝ) / ((g : ℝ) * Nat.totient (Nat.gcd P g)) =
      smallPrimeWeight z g / g := by
    rw [div_mul_eq_div_div, div_right_comm]
    rw [gcd_smallPrimeProduct_div_totient_eq_weight z hg]
  rw [hweight] at h
  simpa only [unitResidueSample, filter_filter, Nat.cast_mul, P] using h

end LambertDigits.Thin

#print axioms LambertDigits.Thin.unitResidueSample_modEq_proportion_le
#print axioms LambertDigits.Thin.unitResidueSample_card
