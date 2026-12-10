import LambertDigits.Digits.Laws.CircleEndpoints
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.SmallTailCode
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CanonicalWords

/-! # A deterministic boundary cylinder for a small positive tail

The existing exact single-cell carry is transferred to the actual
LambertDigits.Digits.Laws word codes. With a tail smaller than 2^(-r), a change in the
first binary digit can end only in one of the two boundary cylinders
of the new value. The boundary cylinders remain half-open.
-/

namespace LambertDigits.Certificates.Constants

noncomputable section

open LambertDigits.Digits.Laws

private theorem circleCode_pow_two_eq (r : ℕ) (x : ℝ) :
    LambertDigits.Digits.Foundation.Pivot.circleCode (2 ^ r) x = wordCode 2 r x := by
  simp only [LambertDigits.Digits.Foundation.Pivot.circleCode, wordCode,
    Nat.cast_pow, Nat.cast_ofNat]

/-- A positive tail shorter than one r-cell changes the leading binary
test only if the new value falls in the boundary cylinder at 0 or 1/2.
The statement uses the original LambertDigits.Digits.Laws codes.
-/
theorem binary_zero_change_small_tail (r : ℕ) (hr : 1 ≤ r) (x t : ℝ)
    (ht0 : 0 ≤ t) (ht : t < 1 / (2 : ℝ) ^ r)
    (hchange : ¬ (wordCode 2 1 x = 0 ↔ wordCode 2 1 (x + t) = 0)) :
    wordCode 2 r (x + t) = 0 ∨
      wordCode 2 r (x + t) = 2 ^ (r - 1) := by
  have hM : 0 < (2 : ℕ) ^ r := pow_pos (by decide) r
  have hH : 0 < (2 : ℕ) ^ (r - 1) := pow_pos (by decide) (r - 1)
  have hr' : r = (r - 1) + 1 := by omega
  have hfirst (y : ℝ) :
      (wordCode 2 1 y = 0) ↔ wordCode 2 r y < 2 ^ (r - 1) := by
    have hdiv : wordCode 2 r y / 2 ^ (r - 1) = wordCode 2 1 y := by
      simpa only [LambertDigits.Digits.Foundation.EntropyTransfer.wordCode, LambertDigits.Digits.Foundation.EntropyTransfer.digit,
        wordCode, pow_one, ← hr'] using
        (LambertDigits.Digits.Foundation.EntropyTransfer.wordCode_succ_div (by decide : 0 < (2 : ℕ))
          (r - 1) y)
    rw [← hdiv, Nat.div_eq_zero_iff]
    simp only [Nat.ne_of_gt hH, false_or]
  obtain ⟨carry, hcarry⟩ :=
    LambertDigits.Digits.Foundation.Pivot.circleCode_add_small_modEq hM x ht0
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using ht)
  have hnat : Nat.ModEq (2 ^ r)
      (wordCode 2 r (x + t)) (wordCode 2 r x + carry.val) := by
    apply Int.natCast_modEq_iff.mp
    simpa only [circleCode_pow_two_eq, Nat.cast_add] using hcarry
  have ha := wordCode_lt (by decide : 0 < (2 : ℕ)) r x
  have hb := wordCode_lt (by decide : 0 < (2 : ℕ)) r (x + t)
  have he : carry.val < 2 := carry.isLt
  have hmod : wordCode 2 r (x + t) =
      (wordCode 2 r x + carry.val) % (2 ^ r) := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb] using hnat
  rw [hfirst x, hfirst (x + t)] at hchange
  by_cases hsmall : wordCode 2 r x + carry.val < 2 ^ r
  · rw [Nat.mod_eq_of_lt hsmall] at hmod
    right
    omega
  · have hwrap : wordCode 2 r x + carry.val = 2 ^ r := by omega
    left
    simpa only [hwrap, Nat.mod_self] using hmod

#check LambertDigits.Certificates.Constants.binary_zero_change_small_tail
#print axioms LambertDigits.Certificates.Constants.binary_zero_change_small_tail

end
end LambertDigits.Certificates.Constants
