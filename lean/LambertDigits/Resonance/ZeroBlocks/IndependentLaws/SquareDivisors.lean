import LambertDigits.Digits.Foundation.BinaryObstruction.Bits
import Mathlib.Data.Nat.Sqrt

/-!
# The pointwise odd-square-divisor majorant

The divisor function factors prime by prime. Binary digit sums are
submultiplicative, and the factor at each odd prime is bounded by the number
of available square-divisor exponents. The prime 2 contributes the separate
cost `h`.
-/

namespace LambertDigits.Digits.Foundation.BinaryObstruction

open Finset

lemma oddSquareRoot_ne_zero {n : ℕ} (hn : n ≠ 0) : oddSquareRoot n ≠ 0 := by
  exact Nat.floorRoot_ne_zero.mpr ⟨by decide, (Nat.ordCompl_pos 2 hn).ne'⟩

/-- The divisors of the auxiliary root are exactly the odd square divisors. -/
theorem mem_oddSquareRoot_divisors_iff {n d : ℕ} (hn : n ≠ 0) :
    d ∈ (oddSquareRoot n).divisors ↔ Odd d ∧ d ^ 2 ∣ n := by
  rw [Nat.mem_divisors, and_iff_left (oddSquareRoot_ne_zero hn)]
  change d ∣ Nat.floorRoot 2 (ordCompl[2] n) ↔ _
  rw [← Nat.pow_dvd_iff_dvd_floorRoot]
  constructor
  · intro hd
    have hdroot : d ∣ ordCompl[2] n := by
      exact (show d ∣ d ^ 2 from ⟨d, by simp [pow_two]⟩).trans hd
    have htwo : ¬2 ∣ d := fun hdiv =>
      Nat.not_dvd_ordCompl Nat.prime_two hn (hdiv.trans hdroot)
    refine ⟨Nat.not_even_iff_odd.mp ?_, hd.trans (Nat.ordCompl_dvd n 2)⟩
    exact fun he => htwo (even_iff_two_dvd.mp he)
  · rintro ⟨hodd, hd⟩
    exact Nat.dvd_ordCompl_of_dvd_not_dvd hd hodd.pow.not_two_dvd_nat

/-- Multiplication by an odd square does not change the contribution of 2. -/
theorem h_odd_square_mul {d : ℕ} (hd : Odd d) (m : ℕ) :
    h (d ^ 2 * m) = h m := by
  by_cases hm : m = 0
  · simp [hm]
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hd
  have hv : (d ^ 2).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hd.pow.not_two_dvd_nat
  unfold h
  rw [Nat.factorization_mul (pow_ne_zero 2 hd0) hm, Finsupp.add_apply, hv, zero_add]

lemma h_div_odd_square {n d : ℕ} (hn : n ≠ 0)
    (hd : d ∈ (oddSquareRoot n).divisors) : h (n / d ^ 2) = h n := by
  obtain ⟨hodd, hdvd⟩ := (mem_oddSquareRoot_divisors_iff hn).mp hd
  calc
    h (n / d ^ 2) = h (d ^ 2 * (n / d ^ 2)) := (h_odd_square_mul hodd _).symm
    _ = h n := congrArg h (Nat.mul_div_cancel' hdvd)

lemma oddSquareDivisor_pos {n d : ℕ}
    (hd : d ∈ (oddSquareRoot n).divisors) : 0 < d :=
  Nat.pos_of_mem_divisors hd

lemma oddSquareDivisor_le_sqrt {n d : ℕ}
    (hd : d ∈ (oddSquareRoot n).divisors) : d ≤ Nat.sqrt n := by
  have hroot : oddSquareRoot n ≠ 0 := Nat.ne_zero_of_mem_divisors hd
  have hn : n ≠ 0 := by
    rintro rfl
    simp [oddSquareRoot] at hroot
  have hdvd : d ^ 2 ∣ n := (mem_oddSquareRoot_divisors_iff hn).mp hd |>.2
  exact Nat.le_sqrt'.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)

lemma tau_eq_factorization_prod {n : ℕ} (hn : n ≠ 0) :
    tau n = n.factorization.prod (fun _ e => e + 1) := by
  simpa only [tau, Finsupp.prod, Nat.support_factorization] using Nat.card_divisors hn

lemma tau_oddSquareRoot_eq {n : ℕ} (hn : n ≠ 0) :
    tau (oddSquareRoot n) = (n.factorization.erase 2).prod (fun _ e => e / 2 + 1) := by
  rw [tau_eq_factorization_prod (oddSquareRoot_ne_zero hn)]
  rw [oddSquareRoot, Nat.factorization_floorRoot, Nat.factorization_ordCompl,
    Finsupp.floorDiv_def]
  rw [Finsupp.prod_mapRange_index (h := fun (_ : ℕ) (e : ℕ) => e + 1)
    (by intro p; rfl)]
  rfl

/-- The pointwise majorant from which the finite mean estimate follows. -/
theorem bitSum_tau_le_h_mul_card_oddSquareRoot (n : ℕ) :
    bitSum (tau n) ≤ h n * (oddSquareRoot n).divisors.card := by
  by_cases hn : n = 0
  · subst n
    simp [tau, bitSum, oddSquareRoot]
  let f := n.factorization.erase 2
  have hcost : bitSum (f.prod (fun _ e => e + 1)) ≤
      f.prod (fun _ e => e / 2 + 1) := by
    simp only [Finsupp.prod]
    calc
      _ ≤ ∏ p ∈ f.support, bitSum (f p + 1) := bitSum_prod_le _ _
      _ ≤ _ := Finset.prod_le_prod' fun p _ => by
        simpa only [Nat.add_comm] using bitSum_succ_le_half (f p)
  have hsplit := Finsupp.mul_prod_erase' n.factorization 2
    (fun (_ : ℕ) (e : ℕ) => e + 1) (by intro p; rfl)
  rw [tau_eq_factorization_prod hn, ← hsplit]
  calc
    bitSum ((n.factorization 2 + 1) * f.prod (fun _ e => e + 1))
        ≤ bitSum (n.factorization 2 + 1) * bitSum (f.prod (fun _ e => e + 1)) :=
      bitSum_mul_le _ _
    _ ≤ h n * f.prod (fun _ e => e / 2 + 1) := Nat.mul_le_mul_left _ hcost
    _ = h n * (oddSquareRoot n).divisors.card := by
      rw [← tau_oddSquareRoot_eq hn]
      rfl

end LambertDigits.Digits.Foundation.BinaryObstruction
