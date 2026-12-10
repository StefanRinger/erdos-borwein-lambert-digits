import LambertDigits.NumberFields.Quadratic.Definitions

/-! # Exact parity identities for the character correction -/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.NumberFields.Quadratic

/-- Multiplication by two does not change the set of odd divisors. -/
theorem odd_divisors_two_mul (n : ℕ) :
    (2 * n).divisors.filter Odd = n.divisors.filter Odd := by
  classical
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, hn⟩, hodd⟩
    refine ⟨⟨?_, by omega⟩, hodd⟩
    exact (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hd
  · rintro ⟨⟨hd, hn⟩, hodd⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd 2, by omega⟩, hodd⟩

/-- A divisor sum whose summands vanish at even indices is invariant under
doubling the argument. This finite identity includes the argument zero. -/
theorem sum_divisors_two_mul_of_even_zero (f : ℕ → ℤ)
    (hf : ∀ d : ℕ, Even d → f d = 0) (n : ℕ) :
    (∑ d ∈ (2 * n).divisors, f d) = ∑ d ∈ n.divisors, f d := by
  classical
  have hs (N : ℕ) : (∑ d ∈ N.divisors, f d) =
      ∑ d ∈ N.divisors.filter Odd, f d := by
    rw [sum_filter]
    apply sum_congr rfl
    intro d hd
    by_cases ho : Odd d
    · rw [if_pos ho]
    · rw [if_neg ho, hf d (Nat.not_odd_iff_even.mp ho)]
  rw [hs (2 * n), hs n, odd_divisors_two_mul]

theorem h_two_mul (n : ℕ) : h (2 * n) = h n := by
  simp only [h, ArithmeticFunction.coe_mul_zeta_apply]
  apply sum_divisors_two_mul_of_even_zero chi4AF
  intro d hd
  change ZMod.χ₄ (d : ZMod 4) = 0
  rw [ZMod.χ₄_nat_eq_if_mod_four, if_pos (Nat.even_iff.mp hd)]

theorem hOdd_add_hEven (n : ℕ) : hOdd n + hEven n = h n := by
  by_cases ho : Odd n
  · simp [hOdd, hEven, ho, Nat.not_even_iff_odd.mpr ho]
  · simp [hOdd, hEven, ho, Nat.not_odd_iff_even.mp ho]

theorem hEven_two_mul (n : ℕ) : hEven (2 * n) = h n := by
  rw [hEven, if_pos (even_two_mul n), h_two_mul]

theorem hOdd_two_mul (n : ℕ) : hOdd (2 * n) = 0 := by
  rw [hOdd, if_neg (Nat.not_odd_iff_even.mpr (even_two_mul n))]

/-- The even correction is the exact zero-padded doubling of h. -/
theorem hEven_eq_doubling (n : ℕ) :
    hEven n = if 2 ∣ n then h (n / 2) else 0 := by
  by_cases hn : 2 ∣ n
  · rw [if_pos hn, hEven, if_pos (even_iff_two_dvd.mpr hn)]
    simpa only [Nat.mul_div_cancel' hn] using h_two_mul (n / 2)
  · rw [if_neg hn, hEven, if_neg (fun he => hn he.two_dvd)]

end LambertDigits.NumberFields.Quadratic

#print axioms LambertDigits.NumberFields.Quadratic.h_two_mul
#print axioms LambertDigits.NumberFields.Quadratic.hOdd_add_hEven
#print axioms LambertDigits.NumberFields.Quadratic.hEven_two_mul
#print axioms LambertDigits.NumberFields.Quadratic.hEven_eq_doubling
