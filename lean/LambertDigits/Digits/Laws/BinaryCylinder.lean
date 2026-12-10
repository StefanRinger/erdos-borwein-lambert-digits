import LambertDigits.Digits.Laws.UniformDistribution

/-!
# Binary cylinders and the exact carry from the right

The deterministic recursion separates the parity of the first column
from the word in the remaining series to the right. It holds at cylinder
boundaries with the canonical floor convention already in use.
-/

namespace LambertDigits.Digits.Laws

theorem fract_half_nat_add (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Int.fract (((n : ℝ) + x) / 2) =
      (((n + ⌊x⌋₊) % 2 : ℕ) + Int.fract x) / 2 := by
  have hxsplit : (⌊x⌋₊ : ℝ) + Int.fract x = x := by
    rw [natCast_floor_eq_intCast_floor hx]
    exact Int.floor_add_fract x
  have hmod : ((n + ⌊x⌋₊) % 2 : ℕ) ≤ 1 := by omega
  have hmodR : (((n + ⌊x⌋₊) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hmod
  have hdiv : (((n + ⌊x⌋₊) % 2 : ℕ) : ℝ) +
      2 * (((n + ⌊x⌋₊) / 2 : ℕ) : ℝ) = (n : ℝ) + ⌊x⌋₊ := by
    exact_mod_cast Nat.mod_add_div (n + ⌊x⌋₊) 2
  apply Int.fract_eq_iff.mpr
  refine ⟨by positivity, ?_, ((n + ⌊x⌋₊) / 2 : ℕ), ?_⟩
  · have hf := Int.fract_lt_one x
    linarith
  · simp only [Int.cast_natCast]
    linarith

theorem wordCode_half_nat_add (R n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    wordCode 2 (R + 1) (((n : ℝ) + x) / 2) =
      ((n + ⌊x⌋₊) % 2) * 2 ^ R + wordCode 2 R x := by
  unfold wordCode
  rw [fract_half_nat_add n hx]
  simp only [Nat.cast_ofNat]
  have halg : (2 : ℝ) ^ (R + 1) *
      ((((n + ⌊x⌋₊) % 2 : ℕ) : ℝ) + Int.fract x) / 2 =
      (2 : ℝ) ^ R * Int.fract x +
        ((((n + ⌊x⌋₊) % 2) * 2 ^ R : ℕ) : ℝ) := by
    push_cast
    rw [pow_succ]
    ring
  rw [← mul_div_assoc, halg,
    Nat.floor_add_natCast (mul_nonneg (by positivity) (Int.fract_nonneg x))]
  omega

theorem wordCode_half_nat_add_eq_iff (R n v : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    wordCode 2 (R + 1) (((n : ℝ) + x) / 2) = v ↔
      wordCode 2 R x = v % 2 ^ R ∧
        (n + ⌊x⌋₊) % 2 = v / 2 ^ R := by
  rw [wordCode_half_nat_add R n hx]
  have hword := wordCode_lt (by decide : 0 < (2 : ℕ)) R x
  have hp : 0 < 2 ^ R := by positivity
  constructor
  · intro h
    constructor
    · have hm := congrArg (fun z : ℕ => z % 2 ^ R) h
      simpa [Nat.add_mod, Nat.mod_eq_of_lt hword] using hm
    · have hd := congrArg (fun z : ℕ => z / 2 ^ R) h
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hword,
        Nat.zero_add] at hd
      exact hd
  · rintro ⟨hw, hc⟩
    rw [hw, hc]
    simpa only [Nat.mul_comm] using Nat.div_add_mod v (2 ^ R)

end LambertDigits.Digits.Laws
